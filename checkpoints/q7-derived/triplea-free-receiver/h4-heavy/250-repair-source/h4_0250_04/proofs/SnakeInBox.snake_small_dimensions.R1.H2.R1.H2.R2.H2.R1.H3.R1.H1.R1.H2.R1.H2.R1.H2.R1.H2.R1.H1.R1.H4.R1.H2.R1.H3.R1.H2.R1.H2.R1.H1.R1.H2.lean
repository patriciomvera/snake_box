import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51e77381479d9e051e10a81479cde051e74081479d22051e75081479d62051e75481479d56051e0a382198f8633da10acef5042b3bcc10acf39042b3cdc10ace67042b39a410ac149042b1f1467b401383d2004e0098f3483d33c9c0f4c1a11e51004e00981e983ca07a600c81e99e4607a679281e99e1a07a678781e983d2085675982159da608560fb82159e0a07fe77981ff9aae3bd20fbcedb1dd507a678781e99e1a07a675481e99a8e3aaa00cc1e50033006475c41e583ca07a60fd8ea283cb07940f4c1eb1d2507960a681e583d23a0a009c10500250536082814d83ca39c2082c105029b081c72e4105820a0536011814d83c60536723814d9c92053671e814d9c7e0536717814d9c36053670a814d9a4a385a009c013029b07940a6c1e9029b00640a6c1fb029b07ac0a6cf0b029b3b6c0a6ceeb029b3c240a6cef5029b3bcc0a6ce71029b3a0c0a6ce93029b3a8c0a6ceb9029b3b4c0a6ceb3029b3ad40a6cea9029b3aac0a6cea1029b3a440a6ce81029b39bc0a6ce67029b39a40a6c14d03ef1f1c67b4019803207de0fd8ea4803300640fbc1eb1d2900660f4801980323a120f4c1e503d307fc73a41e583ca07a61038e5e83cb04140f2c1f71c990416011810583d238c2011ce290047066c71540138026008e7778eda8027008c009c1ff00270064009c1fb002707ac009c207002707a4009ced500273b5c009cebf00273b04009c1e50027397c009ce7500273a14009ce9500273a94009ceb700273ae4009cea900273a8c009ce9300273a0c009ce7100273974009c013020b38c4082ce47020b38f4082c10519e9004e7148013802638aa0f2c1f703cb07a40f2ce4b03cb39340f2ce3f03cb38c40f2c0b91c55008e0f2802383f6008e0f580238032008e0ff8023840e008e0fb802383d2008e0f180239d76008e75e80239d52008e75280239d2a008e74280239ce6008e73a80239cce008e72f80239c96008e72680239c7a008e71980238046085670a8e1a83ff081c0ffc1ff1cc1081e72a8207833a395a0f2c1fb03cb079475341fb9d3207ee0018e9a83cb07ac0f2c1e51d2d07ae74481eb833e3a2a0f2c01903cb07947434019842a00660ff80199cee006673c80199cce006673080199caa006600c8e5683cb07940f5c2151cf507960f581e583ca39920f5c1fb03d707ac72941fb840e07ee0fd8e3a840f0864103c2071c4d08669288219a49e384a10ac1e5042b07fc73141e583d607960f28e5083d707ec0f5c1eb1c7107ee10381fb83f63892103d24f040f493470841ff83ca07fe0fb8e4e83cb07ac0f2c1e51c6d07ae0fd81eb83d6388a0fdd24d03f7492c70741f783ca07de0f48e3483cb07ac0f2c1e51c4107ae92581eba49238320f4c1e503d3078c70f41e5a49207969238e0a83c7491c0f1d2451c11072e0e5920083a347fc0e5cd0b23f5002e00590ac8393002c85541b5801642a20d8c00b214d06be00590a4835b428c005cd0321410026004800b9b3e002a0d5c0090357367400540078012001e6cd800a800b0014003cd97000d06a600281a99b2a001a0d3c005034f364c00341a5801206966af800a80070014001cd41000d000600080039a7a000a0d1c001034734ec00141a18002068669c8002833f00040cfcd3700050676000819d9a66000a0cdc001033734ac00141999a1a06666828d1c832f342c0cbcd031a35065668281959a1a34620c9cd030327342c68b4191974a002a0c7cba1001506365cf800a83172e6c00541819732002a0bfcb97001505f65b5800a82ef2da4005417596ce002a0b9cb65001505c65b0800a82c32d6c005415f96ae002a0a9cb5300150516005814596a200220a1c00b02872d3c0044141801605065a68008827f002c09fcb4b001104f6005813d9692002209dc00b02772d1c004412d95aa001a094cad1000d0496566800682472b2c003411f958e001a08ecac3000d046654d8006822f2a4400341159512001a089ca83000d0436003810d94fe0012080c007020329f400240ff901e002a07ec80d001503ee405800a81f3202400540f7900e002a07ac733000d03ce398800681d71cbc00340e78e56001a071c729000d0366392800681af1c7c00140d58dce000a061c6bb0005030635c8002817f1adc00140bd8d6a000a05dc6b3000502e63578002816f13f400440b589f20022059c4cb001102c62638008815f130c00440ad89760022055c4b7001102a625a8008814f12cc00440a5895e0022051c4ab0011028600480a18952002a04fc009013f129c00540978012025e251800a81270024049c4a10015023e004808f893e002a045c4370009022621a8004810f0ff4002408387f60012040c3f9000901fe1fb800480fb0fd4002407b87e6001203cc3ef000901de1f6800480eb0fac002407387ca0012038c3e3000901be1ef800480db0014036c3d7000d018e002806387aa001a030c00500c30f3c003405f8766000202bc3ad000101561d5800080a30934000404f84920002024c2470001011e0d68008808b0694004404383460022020c1a1001100fe0618004807b0304002403b817e001201cc0bd000900d605d8004805302e40024027816e0012012c0b50009007e03f8000803701ec000401980ea000200ac0730001004e023800080230114000400f80820002006c03b0001) (ReplayFast.packedGroup 6 0xf761ee83d687cb112c1f2c5130c3d0f8e11c83e39ae209021f0c09507c3026c1eb43df984a0c42134ccfb04d309a41efc51304750f7668483dd9b6a295a1edc2a51a1d0f6668883d9996e0f666f48cbc87af294468443d5996e34421e9cdcb13dd0f463678878879f33ec1e7cd2904750f365c683cd970a16021e5c091079706dc11b43c9825e0f2609a8192807b33fc01ec2d9007b00f416e43c194560f0651a8d14877f2b641dfcaf11679058e04d8162822f2cf408bc11716710eee67f83bb85ce0b6a0b2ccf702cb05941ddcd4302cd0ed667983b58d560ed66d986a487470e8c68443b381220ece2258162862b161c18ac34d06290ec61d883b38bd634421d8cc730763179c67f40379a1e00de5c28037985e318a012c025006f348c01b402f98c6343a012ccf3004b0094017c03b005d05b60b68cf6875f316c68743ad91f20eb647f83ab85b633fa1d4c8e3075323a41d4c8f1075333ec1d4ccf9074b06e411b43a194d634221cfcd11073f33241cfcc27073f26cc65d439d8b160e7660a8d0e87372aac1cdcaa103290e6668783999706316a1cbc16319ed0e5667d83958a2e08da1c9c0cd0727031c0c9438f82860e3e09d838f8a660e3e1c58d1086ff0dfc683438d97a60e365e6819887172f841c5cbe303310b4641f82d0871329c41c4ca730af10cfe66c833e870f188c1c3cd910c4106f60de8387905a33e21c2c263070b144c1c2c66b0af107d60d981f583ea0e0e19d858085a70b4c4a4437d85e20df6131837d8a2608da1bdc4231a0d08566878215998e08521bccd0706f327d41bcc6cf06f32e241bcca6714410dbe1b7916086bb0d748e0437786de458a1b9c36f22c90dc61ae91c286df456c1b7c1a922b90d768dd835d835646f218ec31d22f10d6618e917a86af0c748be4355a3160d56236918c86a3478c1a8c53323c90d2e2bc834b8afa0d2e051833a868b177430f433f85d20cfe674833f999e0cfe688833f8a260cfe2ef8622867b001c25c433b8a4e0cee28f819686732ba419cc4531a110cde288861e866b303c19acc150c350cce2ef861e86630e14683432f8fe20cbe670832f95c60cbe5338b38865b341c196c383065b36241c343298706341a193c415064f10240c943259a220c9603a832580f21922190cc0f0643305430e431f841a0c7e2848238863b45cc18ec00522e90c6e40e88828413227c104431589c612e2188cc611a1d0c3657c819484bf097c186c8eb19f10c2e65c8d10843b23e410eccff043b0c0410e430982c60c1e0488cf2860b317c182ce0118b50bfe2c4861a85f3001c17ccbb705f10bf668882fd996a0bf60928cba80bb017417ec6d119e50be64ff8b5e85e70f1c2bc40b5816a0bce05b85808233252408cc943023323f408cc119032903ee47d80fb81f62522177caed03290b9647d82e590aa2522169c29505a3212c0cc42cb8ede251a164cb7505932dfc0cc42c58a260b1612e8578856b115415ac451056b2ce4158ca671a11071667d81c5838a08da157c0cb02c50aae2f082ab98e63442154ccfb055308fc151c205054708340cb429f819e248214dc64b1a210826452820984120a6e0cc829b8356065a14cc6491a210a5641f829591f62522149cd0f05273184149cdfd18bd0a461c48d06851b490c9294289a482494a000c00122690a1e0009132850b00048984283800244ba0f2c1e51fc50a060f28fe084ff07947ef427d83ca3f7213cc1e51fb509ce0f28fd88027004c7b7410382063d6a138c1031eb109b60818f5684d7040c7aa426582063d4a0f4c1e91e6509860f48f3084af07a4797425383d23cb2126c1e91e55006600c8f208497006478f4147828e3c0a124c1471e0104160828eca848f041476440d181a23aba122c0d11d5907ee0fd8e9e848707ec74e41eb83d63a3a11ec1eb1d19027604e8e7e813302647364235813239aa103c2071cb508be1038e588047008c717422b804638b20f1c1e31c3908a60f18e1a8447491470342219a16163a10fcd0306a9045608a821f95b2065201bc03719e5087667f821d8bbe0876102821d84fa0b7210dcb7f18c508566138c5c83ef14940fbc52d032d00068948001800244aa0f2cfd503cb068c7eb4019828e00667838019803207da0a6c0f1029b064c0a6c773029b069c0ca4147820a051e0a681468033053400cc0191da504160688105820a3ac20a6c105029b079475a40d19d52034675580cf819e034667b80d18ea6034667a80d181a233ca067c0cf19e9051e76781479dce3b6a082c105028f07ec7504105820a051e0f58e90820b0274082c14d1d01027604c809d820a39ba04cce67013339a404ac095013333dc04cc70701331c3c04cccf30133026467d4095812a027604e814799e6051e3858cfa8027040c009c0131eb9040e7a78103834a3d42009c01302070064081c1e502073d2c081cf3702073b6c081c14702073bac081ced102073b4c081cebf02073acc081cea90207040c67a414783d2051e0098147820a051e0a6814783d6051e0f2814783f6051e7a581479db6051e7a681479e66051e10c81479e3e051e7828147842a051e73781479d02051e0a3821b9d22086e7508eb484333ce410ccf3704333c3410ccd5b1e1d051e0828147829a051e0f5814783f6051e79c81479e6e051e78281479e0e051e77981479dea)) (q (ReplayFast.packedGroup 6 0x9be25684a884cb0bdc218424d894e093682984aa848b40ac25741e583ca11fa121c281094508f613f84a4846b09f4259422f84f212d2115c26f04573efc13941fb9e760992068cf110499027604e80d083d707ac122409d813a07ea0f5c22b0485027604e81ea845708f4115ce7d045708d4115ce41045d088e115822384463862175cab91a0d0a3691d828d851a0bae91b82eba46a0bae91982eb85120bae91f82eb9b5a48f20fac2eb03eb33fc4c341f183e207d2178c06706350876178821c856b112c15a443d904210f21e5c3cb19f50c560038314863f0c7c67d43e387ea2e3a018c03119e50df61f18cfa83370df467d40c580060312025c19b00950b7e16f8cfe85b30b6467f42d585aa33fa0d1c1a3119d06860d087e2847308e467d43818702341a27fccb51a2113f66598d108403080467c44fb98ba343a27ccc651a1d06760ce86f489ef295468444f5800a2b5a279c1a5102d0536070814c82f306840bc43ff83520ffa278c6471a210b5e16b8cfe89df190c68844eb94ae342226cc00716bd135e3528cf2847f08fc67d4241848233ea11bc23719f5133e4408cf8860b0c1468744cd90f633e2265c88319f1132643c8cf8898f21f467c44c58d5633ca1d3c6a919e5059e0b38cf6824f049c67a416982d233da0b5c16b19ed08461d38d08805b00b4679419f833e1c8a104c2110411029667d80a58476029611b80a5841a029610280a5814a065a261ccf7098711440b2406980d233d2260cd0f09833044260cb79005d0ec65268d0885570ec4155c2ab19fd03b65c080ed96ee066206fc0df01db03b40c944bf834e2a3a25ecbd7097b2f6468a44bb97ce12ee5f28d1488c733e4231c94f08c70b44440440d88c6103225cc1ab099d12de0d584b789aa12de2d484ce849f068c12740238046390a137c26f1fd112d61378fea896709bc7f6443388664112258c433208d12be219904285ef0bdc83644ad85ee41ba255c2f720d510c6218907c895310c483f44a7886241ea217c42f22a910b62169184885710ac8db44298852472a213c42723a90b7616e9208880b10149094425884a489a252c26f1fdd128e1378ff0894310cc824449f8866412a24dc4332099126617b9070892b0bdc839449385ee41d2248c4312101123e2189082891b10bc8ab448b885e4562244c42d230d121e2169188890b10ac8dc448388524732240c42723ad11fe1378ff288fb10c4842447b884a48a200cc0191ed911b616e920a88d7101490a401380263e1a234c89908d3223c0cc44678eaa0652231c59d08c730bc687445f99f6117e105845f810a0f8a22dc5df08b7144c22dc6530c450c6e02d831b80d60c6e18d8cf288b319fc22cc6791a29115e033845780d22882229ccfb08a7026c229c51d046d0b6e1e482da889333dc224c441089304d40b444479052111e410844799e6111e67d844781220712222c82919e5110e41c8443903e066221eccfb087b20b421ec829087b0c1c1be443b99f210ee5c2843991d221e221bcc27005d03fe0be80ff81fe066211dc23b19f510d65c28435971a15e21c2c829070b20841c2c82d070b33cc1c2ccfb070b024411c424b812233ea114c2d11105086647d8920840f3444103c5df19fd07a641782f883c71a9c679413994de04e65358384821304e40c9410385a2252204ccedb1dc5004e00980198206006667a801983c60066082801981a200660fd801983d6006604e80198132006610380198046006672180199c7a006600c81099e8e042679b8109848e04260848ebe83c7078c0f4c14703d33b6c77141e38032078e7a481e384c2078e7a381e384323c6a011c02303c7078c0f4c22303d338140f4ce0303d308a40f4ce1503d3348470b401983d2006600c824b8492092e77a824b9de6092e12584359e1a10d66ab8f0e84df10d4137ccf904df3f94137c26f1fcd10d621a843799f610de7f3843791c23f9221acfe5086b097c7f3443392ce410217bc43305ef33ec17bc2f720d110ce8348433886610d64c88cfe88670bac8344431a0f210c64da9076885f453c217c1a722a110b6216842f99ee10be8bf842f88aa4602216d181085b0ce48bf442ba36210ae00391b28853471c214c3f52389109e8e7842780124742212c425084f33fc213d225084f0aac9114425a44a10961d89222880b4834202d20f080b1014206cc351a211016202840d881a343a211c33b0535100e04d840280671b3c019c82910f100c601980319a4e00c20eecc2f03bb309c14c41d783ba075e0eb8d12883742bc20dc9f7216110668638419a19210665098419941a3452209cc27062110463678cf2881f00140ca440da41a10362ce920e880f48d491c4405a41a1016617920e85bb480c16ec39d2409074e16e8cfe839f074c0e7c1cf1a25100e28e823a88030da468943fd83aa0ff60f0819687f7144c11f43f187e23442056c57d015b02b42bc43f99ee20fe64268f7287ef212468a43cf99f60f3e1e7823e87eb13ac1fac4ef07eb343c1facb8b1a0d0fce3518cf286070c04181c30307e734441f8cc2707d50fbe1b28d1287db081c04c43eb997634421f4d0af07d328048584361a18e0d86864836186c20fa61b68d1287cf27d467942eb85d60f9e67d899c804f33dc013ccff004f0f24013c169004f0b64013c2df004f1794013c0270325) (ReplayFast.packedGroup 6 0x11a47d145a59a0e16961de837e8b4719a42d1c4ed0b470f0c16245a19c7a16860348e3e8b3f3fd42cfc8ff1fed16368f2858d83ee478a200d0fd080343ec200c593080328b468a41db9ee6076e0ed8f70869316341a4c34906790d7e1af840080e7341c039c38100e70dfc039c36300e5162e67d858b8416162a177caf505dd15ae1ce856a8b3b06941c5455b9712156e2ad84348b37343c2cdcc110b372dfc1d745959dea165609b8ef28b2743f42c9ca3921f50dae864836b86d6431a07ccb3f01f337cc59d40f781f203de07b89488b1f03f44a1458b810a08e22bbccf30aef078c2bbcdb5098915c661389468ad7323430d45698dee159e50084d689bb134426ec4dd032d15965d681988ac747942b1c38b23c5158629b824e8abb02542aec09b0abb02442aec3f30abb27d4684455b8786341a272c4e50ab7136c0cb455389ae154e50085528aab47942aacbdb23c50be660882f996f20be22a9c3b50aa713142a9c06906fd1546166823883af0d3419e41cf839e075e0eb81968a9b43f42a6ca3321f5152686d8549a1ae152629985488a97308c0174549a1e615268778549a21615268838549894614e62508539a28214e689f85398a7215262588549a34612a2103c9a9040f26cc103407380e6064a2a1c5df0a8734442a1c38d07d5126e04a83b08193032424dc0d30325062e27b818b83160ec2210c42109372af46874389871212661e38d0684cb0994882446ba1ce4412218d0e721fd10be85a90cc81a30344869424da16a434a0d8c24d036106b612681ac885b404c2354245a0260912115c22b1ff509ae1358fa887db3e3c7d4437784d63eba1b9cf8f1f5d0dc67b28f7683f73d947be409d813a07ea0f5c1eb03f5099624d81af8932034606881af835e0996132822f886208be217822f885a08be11782b787da09ae1bb825386e6094e129837083e306ec0f84253813a09aa082c967056d027608282528047008c04e42478046091a04cc023013114fe011853e8937008c24d449980461262068c02301a106be01181ae84cb008c1324431804610c2217c023085d10b6011842c845f008c11743ed80460fb21bbc02306ed0dce011837286e3008c1b8426b804609aa129c02304a50d660118358820b008c0824541960a1b821adcc7b17950c8e1918594828f15041ad40998132051a29fc0991df9091e123853e86b30d6477c409d813a3be229fc09d1dfd041604e810488f711ec91744ad895a48ba0e5d1ef039514f68f681ca895747bc25544b3a3da12aa18ec31d23c112a625491e085ef0bdc25944a7894e12ca29cc2f7233100068888000894b44442524533a21e1292295d0df21ed148e86e90f6892b437c87c400b8016430a242c495218509f6242827c8907120c13e448d890a1232286c4830919140e80590228857402c81241e59f7207921b7cfb90855004e0098fa084c3004c7cf4249849209820a3c14706dd0d661ac8ede813b027476f4501a46648e2111ce15044512d670b822285bb385416e44af9c2e0b7218dc31b23bd0a0614084ae89670a048cd44b18502465213fc27f232112be13f9196813b02747624099813a02621acc09d06b111ee910847a895b487c23d4425a43610920e5d1f9039512ae8fb81ca83a347d40e8431da3520c72254d1a706390bde8a282f6894f450c17b4001a24e0002252d12500010a1e8918286894744841434285a23e0a12250d11d05090a0e88d8282893f4464141449b893643a224cc499219d126e24c90ca81a3034485b449981a242ca005d09f0015125684e800a8393426c0e44493a13207220dad0970369124684a81b48363424c0d8448fa12206c20d7c48f035d06b684681ae81a303440d6448f81a2423a13ed06704f91236832827c84f3418c13c448ba0c209e2139d05f04e5122682e827284df416c1374487a0b209ba132c48704c9093682a826481a30344126448781a2415a242d03f0935120e81e849a890340ec24f447fa072127a23ed037094111b681a84a088d740cc2584433a06212c2218c43108650916816843281a303441224431a05e03460689010885f4054068c0d11ff110b60688ffc83cb3f440f2442b9fa60792121cfcf048510a67e68242847b3f2c11e44279f9208f211acfc7046910167e28234845f1014117422b9f8208ba068c0d1045510167e180d181a23e9a1f6cfab01a303447c643779f2203460688f7486e73de4068c0d11ec50dc60688f6684e33d0c138426d9e8209b2135c37104d507ee79e826a81a303440fd437181a23cfa130cf1d04c10dbe78d826084af3c6412b435d9e2e095a129c35d04a507ae789825281a307ac068435d9e2a07ae0f58ef6820b07ac77d4099820a0262123c247013107ae76e81eb83d63b0a1acc1eb1d8d008e01183ec851348f41444357a47e0a22111ce0304450b7670282228397072c23541d183a210120e5c1cb08d907460e882dc863b0c74240431b8636109a18ec31d09050c6e18d8428863b0c741b8431b86360d7218ed1af09090c6e8d6842a85ef0bdc24342818502122213fc27f08590bde17b835685030a041ac427f84fe0c7217bc2f722e10a06140916e84ff09fc8b642f785ee0dca140c28106ed09fe13f836e85ef45342454281a296123213fd149085d06b684581ac84fb124c23e4279892a123a139c4990921))) (q (q (ReplayFast.packedGroup 6 0x44fc17bc2f7063b440c18ec49f063b44f418ec1af063b0c741aad1a306ab46941aad19d06ab0d5413f469183a212d68d084af863647a200bccf3002f12d400bc017095d1a0e75f868381c23b02136c26d0d05073619181cc8d1f03b4347c0fd0b711a367d2868d91263e8a342d1410d0b0bdc342c4b10d091a2e31280228d132a8c344caad03290d4e1538cf4868f0d4c1a3c34719e51a1e17b8687835e1a168d184a88cbb3dcc32ec1e71ee113e627c8d0e8c07252c301cde9128917268d185c9895617268d0831a8783210c1e0c84907830f0416845a1a3e216861a884b28abb21347b845498122152667985499052157229cc1f50a73197429cc9850a73266429cc9950a7333fc29cccfb0a73177c1f243c7943e0f1e1e3837e8497265c125c9950497092c67b437780b6049a15bc3f5056f17241d742818b420a063018538838316840e0c6030a9106be301828080d70704035c06b035d08be0e0822f80d608ba129c06b04a7070415b41e58382079603582528027004c0f2436f80260dba011c06b0045091e035824686b301ac1ac427180d609c60e0837683f707040fd409d80d6027204cc09904e114fe035853e84cb0704132c06b04c9129e30184a681a30704068c06b01a10bde30182f6863b168418e437183820dc2254c5a109510c6e2d0831a8963180c258427f8c0609fa135c06b04d70704135468383823da221dc1c11ed5006600c8f8486f32ad41bc406999f201a6414843a80bb0174034c06919f101264b58049984e0a5200ac237002b08fc00ac015009301246894293985a0a4a33fc40d0cff309c14d4679946219e65148d148ceb344433acc2709fd19ce3268d068ce3184c679466f8a4e19be26a8580869f0d3c337c9f71a0d199e87e8667946e43ea0ebc4df03ad18660d986198376065a218c9f1097d0ac624f82b185060986306843084930aac124cc850c3d07fe22882b080270064009c26100273e2c009cf890027004c0ffcf7103ff35947b9409980d6026604c81ff9e1e07fe78681ff83fe0922306d1130c1b186488a4603a2ce180e301860d9a0e183621091688c07459c301cab922d116868ed85a18a2a476200cc019038316840e0ccf30383180c0e0ccf903833d840e0c1c11ebd16862d0860d99f618367b0860d906e3d7a301cf5f0c07180c7b045a19ebe16860de8f6080d738fc035c06b0b43341c2d0c5a10c1b33e4306c6dd1c7901ae71f806b99ea01ae0358e3c80273e0c00942498a7e09221a3c3470c1b183468342098b6e08261048cfe8cc30aac311465fa15e197e1a790b085b70b6c67f45218772148232dc3c905b117362e683ae8ca300e40c94423884634421f9c44f0325038e1d380e381c60fca2bec0ad0afb02dc2be464d8afa19366c4858087130e242bc42f39a0e0bce27382f28c973444325c0f30bb5192601786499be20c42323c0850c8f082c11d46458882191622780de8c8716e4683443587ea10d231ec95b0429058e22881628ab731b41854435886a156e2ad838987122ce2284ccfb0a13142431bc20d04750ed604a83b48c6b0d7c3054633824a18ce6508633994a0462304cb3d0c1337bc59f45b999f216e630484ce85a7253c169427599fe09d613a85b88c630ef4318c5170af118be8f2862fa3c616762ce81f68c5b4324316cd87218d0d4e857835386a642c2315c2ef07b118a67ff901684133e94104c2091f45189e11c8627863e189e1028196845333e4114c829045111d68c58475a31a11be23a846f88de064a312cebf0c4b03bc7604619a1fa18666c690fa83d32dec0f4461785de2cf230ac2dd0c2b1a0c11146139a12184e38485d08c1b42bc306c9f92161182e1c0860b9b0a0ca210fcd09043f33cc10fca01043d08a61148cf886cf43241b3c367218d10fe21f860b8792059a304cdbb099508a64a78228829b1dbc0a6460785ba181e34282228c0706f4301c82719f502de05b81968a4314842c14601899618066ea84c68bf702142fdc13302d9068657f81a0887f10fc2fdc44d0325170641585c1903606622dfc8fd0b7d01be0708192802303a4008c01100df064c037c06f06590a4603285c080bf341c02fc3b900bf15fc02fc52100bf017c148c0ab0521111667c844580ba111602d8445888a13222facab50be917e661389488bef3afc2fbc76f1d81174668485d194ce17422facb89042914e61268539a1e214e68868539894614e62178539a1da14e688485388bab175468745f3835206522f8c0b90dbd17be5b885ed985600ba27cc3af09f3379c27c45b189da16c22f5d18b0bd72c048c645e781e2064a2f0cb7509f5176e177830a8bab0c442eacdd709f1103e3b9840f881e064a0f3c85b0ba9012e0f3804a8bb333e42ecc95b0bb30b4426645d79ee6175e1fe8f708bab21540cc45d193ea0ec2294ca670a532ad459c45218a52148629081968b971ecc2e5c7ab032917060298d128b7f1cfc49045bb853e16ee065844486131cfc18444cd99f2133626784cd9b6213322dcc20503a503ce4a180f381e625221a3d0af068f0d1c85845b79f4a16de1078fa281cf039c2db43f790860fda2dbc0d9128d16d61fa85b5871210d212fc8e504bf097c67d45b399ee16ce1e481688b630ef42bf45af982616be56f85af93fa12fa2d6c2ef01f101de198807780ee0dfa234cfa508d3) (ReplayFast.packedGroup 6 0x1bce4f786f38312058a1cccab507311bc658889ee8abb15747b946efa1d61a32376cedb00451a3636a868c8dd733ec375c09b04750ac623582b088d316dc234c46919f51a6604c86998cbe1a662cf8699868e1a6636a86999efe1a667cb86999f621a662138699a0061a6680d869988da1a66123869986ba1a6613686999ef61a667c986999f5a1a6620286999ffe1a6680b869988661a66139869989221a6685d869999fe1a6682886998b2a1a66243869980461a66247869983d61a6685c869986e21a6686b869987da1a66877869984561a668868699848a1a660008699835a1a661268699a1d61a3688486988c1733fc305c12f0755106e177841b9962039a050c0990143004c050c0190143167c050c34701431b54050cfb5014310a4050d0070143407c050c42b01431234050c48501433e2c050cf8101433e5c050cfb10143109c050d0030143406c050c4810143122c050c493014342fc050c52b014307ec050cf9301433eb4050c40501433ffc050d017014311f4050c48901431244050d0bb0143436c050d0f3014333e4050c1db0143121c050c48f014342e4050d0d7014343bc050d10d01430004050c41b01434344050c60d014343ac05041db8b3e076a21dcd990c9d106e04c841b8032106e009841b8daa106e1a3841b8b3e106e281841b9f6a106e214841ba00e106e80f841b891a106e242841b8a46106e7c5841b9f02106e7cb841b9f62106e213841ba006106e80d841b8902106e245841b8926106e85f841ba1b2106e879841b894a106e67c841b83f6106e7c9841b9f5a106e202841b9ffe106e80b841b88fa106e244841b8922106e85d841ba1aa106e877841ba21a106e251841b8d0a106e89f841b8942106e884841ba1d6106e868841ba172106e247841b890e076e21981db885a076e81381db8456076e0ed841b86e20fb21b7c60b1a0d004e00c801386de004e20d801399fe004e009843b8d1a3ef220dc01908370dbc20dc013083716dc7dd40198132006600c841b9efe106e21d83e987f23e2a1a3c41b068f341c1a3c34707d30fa4684436f9f6a0dba300c1450c0304fc300ccf90c030b4430046558caa0cca2bec2370afb08ec2bec0410af9026604c865f9e72197e0c48f368c531b54314c59f0c53403c314cfad0c5308f4314d0030c53406c314c46d0c531224314c4910c5342ec314c1c10c5342e4314c48f0c53121c314c3ed0c5310cc314c2350c510fa61f4865f8cbe33ca374d22d0dd317ac374c4250dd309fc34846e787ea1b9e5c28630876733dc1d9c0cb0765077e0ef8d128dcb0e74372cc0f0c451b8e003858c8dc3168425646df990219820c7c191031f063c1f5460391f6180a36ed18b0dbb0c348c646db8f7a33fa36cc4270db308f436bcfbb0daf16dc7d6458fa1b6163e879858fa1ea163e870858f8c5a435225ac4b1096b09fc25ad1a30969146e28d82a28143441c050d10301430a1c050c2850b1d024e050809381261b5e28086d7895a1b5e2c684b28dab44e436ac499226d1b4e5338d068da3343c368cb850c7b18f4687430999ee0c2606783088d9b343c366c9570d6d06f60de86cd906633ea365cb830d972e14365cd070d97019c67c46c9a1a21b2625086c9a1e2441a171c5df05c70b8c311437b95720dea362cdd112411b0e0c486c399b61b0e5358b388d7f141c35fc5e30c3d10de66284368d7b331c2d64539932e14e629c8cf68c930ee468945f98c92343a2f6cd0f0bdb2dd42f643fb84be0fee46d83fb87f633ea1f2cb85005d0226289864c80530224014c07f0051096612f825984b227ba070c66907c9037e06f80e181c217e235dc9b30bf11ae60a882388d6f343c35bcc270d6f332418846b5995603e2358c6b107f91ace67d86b39ac21ace0fa82388ce30164338c0670ce319c4683449994e6126227eccfb09fb026c1ca407d867601f6211807d80fa13c222acd1108ab0c2c22acdff09f90ce619c845588aa33da358c00903cd1abe87186af8c5a43820c4c18919e90fc62ef83f08d5b063418545f9832617e606f85f981e215c222bc1e108af07642fc43e780b20f9e1f384568d573444355c4bd0d573454355cafb09fd1aa6432894881c303842b8431b80b20c6e02e84c883970c6c0e544ab863612aa00cc0191f3910ee00c8f9a8133026421d414d9d7e0536760814c83130624354ccf70fe5154e2a98cf280230374008443f887e33da313c62719f51a3e3478cf8878f0fd41e3406992ca01a2222c0670889058e17a81628b5f2ab42d744b78a4e12da15bc39d056d09260fa82488ad707d42b542f990720be2303c60719e51a9e60984be8d4b23fc0e946018c0233e2060ca67018303046834565976e1592060c4e7027102ee05d80c1818215da34ed0eb0d3b43b434ec69d21c50c36578830c88370d1c20dc41b1a111a8e68786a397121a8e4ba83ae8d4326d414c469f9a221a7e14c869f9b4a13ba299c53319ed170e20685c38b860c4234ed0e10d3b18b4217458fa27e1a12098cc270263163c2b841098262042234cc2870d331a1434cd13f0d2b128434ac2850d2b1834881469389da33e2299c16b0a6735541cb40298052064a1aacf9306ab3e541aacf8906ab076c1b8431d99ee0c761cb831d82da0c7622783c885ef14cc17bd10b05ef128c17bd14105ef441c17bc4a105ef)) (q (ReplayFast.packedGroup 6 0x1c667c807180e2077e12e81df932a33ea0afc2a119e901c63368071923e01c64898071923201c60fa807199ea01c667c807180e2057e0c4815f830e057e0c1815f82f6057e4c2815f932a057e67f815f99f6057e329815f8cc6057e6d1815f9a22057e687815f874a057e679815f8e7e057e3aa815f85de057e150815f9a5a057e4d9815f984e057e366815f8cea057e017815f8616057e4a4815f8d12057e1fa815f823e057e59e815f8932057e2bf815f8a4a057e296815f8a6e057e29a815f8c32057e100815f88be077a038cdc100e3247c038c91300e32464038c1f500e333d4038ccf900e3033c038c99900e3194c038c66300e3368c038cd1100e3343c038c98500e32654038ccff00e333ec038c3a500e31124038c16300e333cc038cd0900e31cfc038c75500e30bbc038c2a100e334b4038c9b300e3309c038c6cd00e315c4038c67500e317e4038c02f00e30c2c038c37b00e32a8c038c68900e30634038cd0700e305c4038c2ab00e304a4038c12700e30454038c0df00e303c4038c44f00e30c74038c61d00e301c40afc3c702bf0f840afc15302bf2f240afc35b07c5054e0a9815f82be13aa3a3c5e506411d1639f8cf286b70d6c5c9474383fe1cea3a0cc270bf11cee19c873b88962d0a20bc40b082f105c1e445a59a0e169603385a4881f3afc207cec1081f17dc207c683081d1ce623a873980061b7239bccff0e6f0c4c2d6473582a20b5a399c25f0b011cc604887248e5b1cb40d6472f86e21cb631482448e571284377472983d60dc2393c2a519e9172630e85c99b4e187a2d6ccff0b5b16b416d402d814e00b22d6c27703250db60958d12816f02dc67f42718e0e094e258825384fe1722023c2d9008f011c1d54235999e16b2109c4e304273e5c109c7050427091c109c35d042709b4109cf7b04273e4c109cfb30427090c109c7010427407c109c47f04271b64109c7030427406c109c46d042709e4109c49304271bec109c2710427094c109c23504271c34109d017042710cc109c27304271244109c6ff0427436c109d0f30427121c109c48f04271c2c109d0d7042743bc109d10d0427128c109c6db0427004c109c27d04271214109c52b04271294109c22b04270914109c1ad0427085c109c24d0427140c109d10904271284109c6ef042712c4109d1a3042712ac109d1a1042709fc109c70704270ac4109c42f042701ac109d0c90427431c109c36d04251c9667d8725836e1c96102837c8e47123c391c70b0e47435c346465b8b2e196e2cc865b8546196a390ccfb0e43144c1d2471f8e1a1c7e202871f846a1c7e7dd871f8b6e0fb2092ccff024b0f2409243a599f60e9604883a48d1b0934346d0f10d1b140c2f9d10d0be70004346412585b6049602382d882133bcc084c109024b04942f94691a3461a42349c6931a0d0e9667d83a584ba0e9238ec49f0e0d1b8637084068e3708bc0d642cf88fa0b3e80b82cf87f20b3e38682cf86e20b3e1b984048503124437f41099dea04260848ef2842f0a0410bc24d042f1abc10bd0f1059d084e7d282139f46084e10b82128e3310143864717891e1c5e87587178e16434238ac02303d5093e298824e8e27123c38542138426344a388c49907611c3e151870f8a0a1c3e0db837c8a0b0a8c282c1970a0b141411d46d5825605b21a3d00f068f091c1a3c35d068f09b41a3c099068f3e5c1a3c705068f3dec1a3cf93068f3ecc1a3c243068f1c041a3d01f068f004c1a3c47f068f09f41a3c485068f33fc1a3d051068f16541a3c5b7068f122c1a3c023068f124c1a3c1eb068f1bec1a3c371068f14ac1a3469d86e61a76202869d8e1a1a7680b869d88661a76139869d89221a7637f869d83821a76385869d891e197e243865f84de197e827865f848a197e2db862987da08aa2cfc24d0b3f43c42cfc5030b3f441c2cfc6950b3f440c2cfc6ef0b3f127c2cfc4b10b3f1c1c2cfd1a30b3f09fc2cfd1a10b3f072c2cfc351095d0f5e67d83d784be0f5e47483d784820f5e0dc8cf88247048c1eb4347868e18a2281c3470d3909b632f826c85ef1b5417b4281868e0a0636a828080d7167c035c65f00d70d1c035422f8b3e08be32f822e84a7197c12941e58cbe0792138c65f04e1027632f809c83d7197c0f5400b868e002a132c34704cb167c132c65f04c910be1a3842e894f1b5425340d18b3e034632f80d0849b0d1c126426b8cbe09aa242c347090908ae2cf822a8027004c281c59f0a0510ae2cf842b802610aa386c59f1ffd1c2e1a390b88e0f1b5489e401980323ed204cc0991f011c1600c8fb68e07167c80147018b3e401a37fc34721751bee1a390be8ddf1b5489f46db8daa4502271c0991efd0d36877834da1a20b3e88686ee84f70b3c82741259dea04962ca86da8077161c01dc4e300770d3401dc5190077070c19e402599e6009601d8024816f161c05bc589016f0f2405bc193016f0eac05bc2d9016f09ec05b4117967a045e08b8125824a0652364c5870c451a1602086858086074a30bcccb0c2d06fe67981bf869a06fe0df802c83831b540e0d0db0383435c0e0d0f50383442c0e0c4a3038300040e0c68503830704364d13f0d931abc36446f99a0e1be619386f985220dba351c6a30df32ad468743338ca60cca21cc43919f11bd617e81948de726d44f743d387a6) (ReplayFast.packedGroup 6 0x47c4029cb7f00a7247c029c1bf00a719b4029c6a300a7438c029cd0700a717ac029d08700a72614029d05100a7403c029c01300a70e8c029c5b700a70064029c99500a73ef4029c42900a71c04029d01f00a71234029c48500a7033c029c59500a714fc029cf0f00a70d74029c26d00a70264029c2ed00a725d4029cedb00a733d4029c62500a7057c029c02300a73e24029c1eb00a73e5c029c1fb00a70d54029cfb100a71b64029cfad00a71c0c029c40500a7406c029c70d00a71204029c2cf00a7405c029c48b00a71224029c3a900a7124c029c49100a71bec029c6ff00a714ac029d0db00a743cc029c37b00a704d4029c05d00a70194029c05304d7016c135ccf304d71cfc135c75504d70bbc135c36f04d70fe4135cc2704d719d4135c30b04d731b4135c2ab04d70b24135c22904d7181c135c26b06db12cc1b6c28f06db0a2c1b6d1e306db074c1b6c3bb06db14d41b6c53706db082c1b6437b837e0dee48f837b99ea0dee1bd86b6876306fc1d8c66d076300941d8c975076300bc61343a9837e26ca1d3c99519f50e8e67f898484d7343c135c26b074708ac1d1c42d0747121c1d1c48f07471c2c1d1d0d707471a341d1c1ad074708bc1d1cf890747309c1d1c875005d0dbe687836f832a0dbe34483de82d705a40b5cd3502d50d261bd8349883e0d263698b4284e31a54138c42f04e31bbc138c2b104e10c7e67a831f819e0c7a0ebc1c303ad0c7e1bd831f956a0c7e344831f824e0c7e683831f8e7e0c7e02d8cf2817f342405fc4f7017f0e9c05fc0bf0cf10bde34b82f78d360ec212cc2a304b309640cb425b82f61b5212cc5e903a50946312902683f30f041ee41ed83d61cba0dfc6531a2106e61de83a282c7128c0b1c28702c7183488340d18db6034603580d181a2058e8768163a212058e34a81638562058e37781638e0e1a1a09accf5026b352409341159ee604563588f7080e30d7413640599a1e01664ab874080ab0bdc02ad10300ab168402ac49f00ab12b402ac70700ab0a3402ac40700ab06bc02ad22d00ab17ac02ac27f00ab1a44212402599f2009667a8025856600963348024807f00fc3054025819e009667a802580e20096673802583ea009648c80259b82009648980259a1e009648f802583be00966838025932a00964c2802599fe0096012805599f201560c1805582f6015602c80559a1201565358055822a015667980558496015602a81358ca604d668889b280ab33cc02ac18500ab062402acce700ab27bc02ac055026b17f4074405599f201560338055837e015667d805599e601560dc8055830a01560c4805599ce01564f7805584b201560748055878e015628380558c220156102805585460156272805582ca01561008055857e015622b8054822b33e408accf5022b01c408acce7022b07d408ac919022b370408ac91f022b077c08ac995022b261408accff022b009408ac189022b060c08ac17b022b016408acd09022b343c08ac73f022b1d5408ac115026b194c688411594d6045635e81158c2e0456551811481631c541b8405999f60166683805980ce016622880598136016628e805982ca016609a8059826601660978059864e016602c80b184a202c66b080b18d6602c618f80b1840a02c627280b186de02c61af80b18c4e02c61a180b1869202c61bf80b1879202c61db83ee80b333ec02cc51d00b3026c02ccd0700b31bac02cc45300b31424058402580e200966738025932a009667d8025930a009667f802599ea009667c80259232009648f802583be0096683802580ce00966878025922600966e0802583ea00960678025889200960b1802599e600961258025837200961cb802582da009618e8025804a0166227805980b207b620481ed9a2207b635d812682c7058c0f6c9b303db194c68841638e7e058e67c816380e2058e673816382c607b648c81ed923e07b668781ed8ca607b668881ed8d9a07b661381ed8d1207b601781ed97d60bf20b1cdc102c726540b1ccfb02c7339c0b1c91902c7247c0b1c1df02c7341c0b1c1f502c726140b1ccff02c7057c0b1ccf502c7019c0b1c91302c7194c0b1c0cf02c7058c0f6cd0903db29ac0f6cd0f03db33d40f6cd1103db26cc0f6c6cd03db309c0f6c57103db044c0f6c37b03db2a8c0f6c0e703db049c0f6c11503db06540f6c2ef03db03c40f6c45503db0c740f6c12907c101660fa8059930a016667f8059889201664ca805999f601666798059849601660dc8059872e01660b68059863a016601280598c22016609980598256016611c8059846e0166102805984060166106805983f2016612d805983da01620e7cfad039f1c6480b40e991c603a667d80e981220ea202cccf500b333cc02cc05901d306fc074c32701d3065c074c12701d30d7c074c5a701d303a40e7c4b9039f14ec689411b9d7e046e760811b81e2103a059c65105b502c60d980b1837602c615180b1840602c6272863480ab344402ac17b00ab060c02ac18700ab062402accf900ab019c02accf300ab024402ac1b900ab0f1c02ac1bf00ab0a8c02ac20d00ab082c02ac20300ab046c02ac4db00ab0d7c02ac20100ab02c402ac0b300ab073c02ac4ef00ab11dc02ac05507af2cec1ebcab507010f1e67d83c781220f5a1ccccfb07330bd4201435b85da0c720efc3991a1d)))) (q (q (q (ReplayFast.packedGroup 6 0x90e382824280330064213443b8e0a109a04cc0991f3110a604c8f9683f7138c7cb409d813a07ea0f5c1eb03f50dc604e8370836306c43854287850e1b6a142c2850ddd07260e486fa836b06d437f424384861c02213c4290e0108f611e870284db109c381425784ae09b20c6c18d1a1d096612c8cfe880b1c3c67d407d8a0a33ea008c07d1a2100360068010869310741a4425b84b633da201c73119f50d7621d829a86131cf418442e38cae0b8a070c2f501c1071e0de81c683af143c0eb4117822e33fa0b5c16b19ed08863aa85ae83b3076425b419f873a08820a6d051029b33fc0a6c595029b14fc0a6c35d029b09b40a6cf7b029b3e4c0a6cfad029b10140a6c70d029b405c0a6c433029b121c0a6c48f029b1c2c0a6c4e3029b3e5c0a6c705029b3ec40a6c243029b1c040a6d01f029b11fc0a6c48b029b124c0a6c6fb029b109c0a6c703029b406c0a6c46d029b12240a6c491029b1bfc0a6d0db029b43cc0a6c013029b14340a6c485029b14ac0a641638dfa067a068d05101a30064068c42901a31c04068d01f01a333fc068c59501a314fc068c35d01a309b4068c09901a33dec068cf9901a33ec4068c42701a31c0c068d01b01a31204068c48b01a3124c068c6fb01a33e4c068cfad01a31014068c70d01a3405c068c47d01a31224068c49101a31bfc068d0db01a343cc068c43301a3121c068c48f01a31c2c068d0d701a343bc068d10d01a3058c068c01301a31234068c48501a314ac068c00101a31a64068c0d108070dec36e434d9a0e0d36871834d86ce0d321d1d01707473e4c1d141db81ea15da0dccd090373026c0dcc517037102867c580a189c602867cb80a18e0a028621480a18e02028680f80a19ef602867c980a19f66028621380a18e06028680d80a1890202867d680a1880a028638680a1a02e028623e80a184f2028624980a18df6028667c80a1804602860f580a183b6028613980a18922028637f80a1a1b6028687980a18026028613e80a1890a028629580a1890e02860508403891e100e1b384038e16100e0c98403a1ae100e3468403800a100a212d0f3084b163c87144138312104e0c289ee80df01bc1b7ccf506df10241b74055a20e015625080558dde015688580558946015636d805586a201568f88054881f3444207cc27081f1ab433a4403835a100e0ca840386f608ba1f7cc230bc10b3e2b182cf83320b3e16784b287bf128c36d43d789261bea1e3d0eb0be50dee30a8cf285631a54158c2b106f50ede39483ec86b30d6476d43b192a6104a000c4a5000300041d8c60d22150ea62fb83a9832a0ea675f83a98ee63b021d3c68906210e8e7d68718872b09341cac503072b43c41cad109072b440c1cac695072b127c1bdc6ef06f71c1c25a436f81e2049a0c0c17f030306041cf414d8d3205360e0814d8a9a05321b6cad906db2b7c0ca4355932a33ea176c55905db151c11b427b84f64142167c667038109ae8f884b283ef1b8c2b14025804a07de3318d0e837f01740dfc6cf06fd06360cc818d8592152a08bc2e7022f04cc08bc20b05bd03665c480d9956a319a012c66b004b174c012c0251331014e2438716804b0094029c1bf00a719b4029c05301b3062406cc11701b3265c06c411792ea045e4d98117984e045e4f78117923e045e48981178d5200ba06cc1bf01b319b406cc3a301b3165406cc53f01b33c3c06cc35d01b309b406cc09901b333d406cc05301b3061c06cc5eb01b3009406cc18901b3261406cd05101b3467406cc17b01b3060c06cd22b01b3485c06cc97501b3421c06cc2ed01b30d5c06ccedb01b3189406cc02301b307ac06cc1fb01b30d5406ccf9901b33ecc06cc6d901b31c1406cc24301b31c0c06cc70101b3408406cc42b01b3123406cc48501b3265406cc91f01b3244c06cccfb01b33ef406cc6a301b3403c06cc5b701b3341c06cd0e301b3406c06ccfad01b3120406cc40501b3122c06cc70d01b3124c06cd01701b31bec06cc47d01b314ac06cc48901b3124406cc6ff01b3436c06cd0f301b3194c06ccda301b3140406cc4ad01b309ac06cd1f101b30b3c06cc3f501b30db406cc9ef01b3097c06cc86501b321d406ccf7301b33e2406cc37101b30fb406cc22b01b310b406cc48701b3123c06cc70b01b3435c06cd0ef01b3443406cc16301b31b6c06cc6cd01b3309c06cc94d01b3044c06cc0d9022f0bbc08bc689022f19d408bc30b022f047c08bc2ab022f063408bc129022f045c0fbc2c903ef43f40fbc49903ef06940fbd10703ef15fc0fbc1f706df14dc1b7c36f06f7444c1bdc1c106f712841bdc6ef06f712c41bdd1a306f712ac1bdd1a106f709fc1bdc70706f7127c1bdd10306f743ac1bdd0d106f70d841bdc08506f7082c134436f99f60dbe228836f81360dbe1ca836f815218721b6c1bf13650b3e01282cf837e0b3e33682cf923e0b3e4ba82cf805e309a135c1bf04d719b4135c02504d725d4135c8e904d727bc4d9415f84d2057e0a482de80cb0b341904053932e014e9158053874e014e4898053923e014e0df80538cda014e90b8053804a014e4ba805386ae014e1d8805396fe014e32980538a02014e256805380a60196366806593660196613806582260196073806585a6019617780658ab60dba029c02500a72e14029c66900a74674029c65300a7) (ReplayFast.packedGroup 6 0x138e1fc84e38bae33e21f4c42907d30fa4271451b92d633e2142c247050b01c4142c257050b0a1478743bb83d20e32146c4b3051b12b4146c28d07771ba4203431d88fa0c7680b831d87f20c7628d871881a717741dd40c9863a032606980c98192172e1e485cb8882059a27cc3f509f313e42e5c02f0b972ad42e5c95b0d25159e2c6856786c218c2216c56706790f9657d842c8747343c1d1cc2707c90e560f5839587460eda142c5cb00450986308839484a711ac129c28504a7098412940398072179a22dcce11a1d0ba6174845a86670ba4199450b8a161b22328ccf90ca305d4328c2b309f519261778637881e066222cc38b08b32f9422c4635982618d655683b082a7054c0cc40c39292030e06185708c67343c319c9530c670ec4319caad0c650f9668783e592b60f922e5cef50b97172c7794631878e12ca314c56304d5073e24481cf84e6073e82781cf8866073e2db81ce878f43641e3d0d1078f43cc1e345a59a0e16961a085a48c4f43c4313d0ef0c4f1abc86844af9a2212be27784af8c5e12be25684af895e14f230bcce70c2f333c14446158e6a08ea2adc53f0ab701c42adc4290ab73ec42adc26d0ab73dec2adcf930ab73eb42adc7190ab740742adc46d0ab711f42add0270ab740642adc22b0ab718942ad461199fe184682886118b6e1cb2306c1ad0c1b09bc39145fd8e3a17f613f85fda342072e25581cb839617f68f885fd8aaa12ba057c0af0d4102c676d80b0809f33fc027c203009f013c16c41d583aa17f64268cf8870719641c14425a1b6109216ac3ab05ab35b416a441796360c2a205c4170817102c2fe460b9a22182e144860b8e721a32232c18708cb04ac232c4650bfb0e4c0b445f382ca17ce166823a8b670e4c2d945ef8dee154a2f4c151047517861ce86c48bbb23fc49045a1889616822d7c2ef0b5f0db459e42199036086228fc51f0b5f149c2be45a18672168622885a187422cf22c7cd110b1f23ec2c7c8fd0b1f0e3437a457d99f615f630c82a887e30aac1f840f781ee0e322bdc6650af7161c30d455b81620fb22a4c28f0a930a2c0e9451b9f5a146e3948f94883333fc20cc2770c150bd628982f585ea186a202c7e9080b1ff420c43c5878a1922066c09b01990ff620283fd85ce18da0f3c3fd03cf001c0f3443f8eaa0bba202ccfb080b186421f40b599f602d611b80b5847602d605a8618878333ec1e0c1c308090bde17b83c18782132a208c091082310442a4442d94c62cf2183ccfb060f0b9c183c1bd060f20a4183c30708a50ede21683b784560ede1fc83b689b7421c0f6444d83f6113621d844da03e113623f844d891611361eb844d8026113613e844d890a11367d8844d84da113680d844d88da1136244844d8502113686d844d892a113629f844d86b2113612b844d9ef611367c9844d9f5a113638c844da02e1136219844d890e1136389844da1ae11360e0844da1ea1136346844d8a9a11360d6844d8752136a0f6c01903db407c0f6c47f03db122c0f6c42903db3ec40f6c26d03db406c0f6c46d03db12240f6c1c903db004c0f6c50d03db002c0f6c28103db436c0f6c49503db07ac0f6cf9303db3eb40f6c71903db405c0f6c43303db121c0f6c71303db435c0f6c1c103db43d40f6c68d03db199c0f6c1ad03db19740f6443f99f610fe173850e819b0b9c066c43f019b0334226c44d0a65090667d824185ce090604d82418a12090630c82408a1f33ec287c2370a1f143c229443f887e146e1e4851b818e05b20dbc1b70a37070c0cb424199f60906173824082df0b9c0b7c08502df04cc0b7424181360906120851b8a3608da28cc5ef1a1d0c961928518887310e4683454b85b2151e6bb82d68a7733e429dc9610a7720a429dc6cf0871129e25380b283af20a40ebc1d719e514d6204813485332bc414ccaed05330a6429ac3131a211466253812688af0ef422bccfb08af18c422bc0a308ad145e687851791fa145e1d38517985a145e47e81948a0f1b2c222443999f210e65c384388a0b12b427745038a32186a280c2470a03008c280c2570a033dec280cf930a033eb4280c7190a03405c280c4330a03121c280c7130a034344280d0eb0a03440c280c46b0a031534280c42f0a030654280c1ad0a030dec26d44f78a9a1a7202cccc900b11286256840685131284144405580aa0a22049c0930511101e203828889df1404144424f84aa093e101824e89d7160c275cd710af5136e12284db86e218a21abc4db06af0fcc310428985120d5e336835689cb3ec412144e39ef6026226dc44109b71774310428388d60a0a210c2eb084112de0a584b78c0a0eaa25ac12b096b11cc0bc44a99d7e12a676084a98d06179a253c07f094f021c35044a586ee341a057c0af09e10d162208344894712641a5424d849a140a250c6e11a21058e3638162893f341c24fd0e3093f0d9c24fc42f08d5075e67d81d78122075e0eb8452892f28bc1ee42fb85f61bca249c65b19fd0a0e1428283884e0a0e8d18283835e098638e826184c20a0a210c4990843125c59c42eb88420baa1cac39503a111be237849380060c32248c00d024d123e4da848f865627ba23bcb8908ef1b9c683445f962219d222bccfb08af026c22bc5170af9114e67d845385460df2224cd0f0893255c0ef4427894e12a2141c2830e0d)) (q (ReplayFast.packedGroup 6 0x18d4079c2e701e733e4079c3a501e73ef4079c25f01e73444079c9b301e717ac079d19d01e748ac079d08701e71654079c98501e716bc049d027012716dc049c53f012701c4049c3e901271394049cfb1012709b4049d021012711fc049d01b012711b4049c27901270f5c049d05101271224049c28101271094049cf8b012733e4049c4ef012712b4049cd11012717dc049c0f301270dec049c09d01270794049cf9301270dcc049c3ed01271c7c049c611012708ac049d01701270914049c433012709bc049c7130127435c049c68d012712cc049c0930233479408cd1e3023314b408ccbe10233186408cc1e70401035e00280d7932a035e1aa80d78a26035e31a80d785ce035e67c80d7874a035e4a980d78ca6035e68880d79366035e33180d78a2e035e61380d78cd2035e67a80d7804a035e33680d78762035e10a80d79822035e08f80d79a0e035e03380d793c2035e08e80d79676035e11a80d7922a035e48e80d78232035e2b880d78ca2035e07580d787c6035e2bb80d7972a035e06b81238a8217c208fc9e1023f198c08fc653023f344408fc66d023f0ec408fc995023f097c08fc953023f26cc08fc997023f145c08fc355023f144c08fc669023f33d408fc635023f0b9c08fc025023f0ad408fc235023f245408fc91d023f0c8408fc571023f17cc08fc0eb07690016002811f8ca63442086c091021b032c29940fb9a1203ee53580fb81f60436091810d8d120a4a07dc10d01f7040409140f79a1203de53580f791f603de27c80f78aca03de0cc80f795b2125a074c6cb01d3019c074cd0701d3077c074cab501d329c4074c3e701d33424074c4510cad030e17380c381220322002c653000b254c002c0c3000b0014074cb85023d00164a980058186001600280e997e203a62e98214800b0014074c9b301d3254c074c66d01d303a407bccf501ef104c07bc0c301ef309c07bc0f701f7304407dcc1301f72bd407dc58f01f7251c07dc99701f718d407dc35501f70b9c07dc11f01f72e0c07dc6cb01f7341c07dc0fb025b0244096c0cb025b0dbc06440fb92a603ee06180fb81d203ee00280fb936603ee33680fb823e03ee31a80fb87e203ee4ca80fb81ee03ee60980fb984e03ee57a80fb99f203ee48e80fb99ea03ee20980fb85de03ee60880fb8b1e03ee4a380fb81d603ee16580fb800603ea08fc663042903ee1aa80fb85ce03ee01280fb87ea03ee5c180fb8d9603ee68380fb8a2603ee2b980fb864203ee22880fb888203ee68480fb864e03ee2a980fb824e03ee04a80fb80e60ff2074c0c301d3254c074c5d301d3301c10a40c386aa030e28980c38cd6030e00280c39622030e31a80c386aa030e4a980c39366030e33680c381ee030e60980c3984e030e57a80c393de030e47480c391b2030e57f80c39822030e2c780c3818603a647780e98d5603a667c80e9923a03a617580e985de03a64a380e981d603a617380e9804a03a607480fb99e603ee5fb80fb8ae603ee2b680fb87e203ee19080fb88a217ba002c0f7000b3044002c9b3000b309c002c669000b33d4002c635000b0d54002c2e7000b19b4002c953000b0c2c002c4ff000b103c002c2ab000b2f64002c38d000b1964002c8fb000b0124002c131000b03ec002c949000b030c002ccf9000b03fc002c437000b001408fc11f025b04a4096c12d033b2d0c0cecb3d033b2ad40cec189033b1ff40cec7e9033b144c0cecd07033b1aac0cec321033b019c0cec19d0cb7114432dc5b30cb7342432dc0cb0cb71bdc67944378c6a10de1aa8437936610de613843781ee10de336843785ce10de1858437855610de32c8437886e196e39d865b8a260c8221bc635086f0d5421bc953086f26cc21bcc27086f03dc21bcc11086f19b421bc4ff086f0e3421bc049086f23ec21bc995086f33e421bc2e5086f069421bc30b086f0aac21bccf5086f0b9c21bc2eb086f2ad421bc689086f341c21bc003086f0b2c21bc067086f144c21bcbf7086f097421bc573086f15b421bc321086f104c21bc201086f110421bc127086f06ec21bc15d086f01cc03e40f78ba603de33580f7936603de4a980f78cda03de07b843793de10de603843681ef26cc07bcc2701ef009407bc66d01ef254c07bc5d301ef145c07bc4c101ef1b3407bcaa301ef2c4407bc58f01ef13fc07bc0f7124117be2f78d088cb329ac32cc3a10cb3342432bc51d064118d667f89848c630e7449041239a12048e1b68123832a048e0918b3c823b2ce408ec11d167516ce22785b38e7616ce17585b3956a16ce2d98d0685a73044169ccf905a7118c169cc4305a505d66888175984e05d60be817582ea18c633a8631962213ea0eacf7103ab07547b94627827e189e0a2865c8bf704ec2fdc1410cb9177686b86268baf336c27d45b380de049a1d0c4510741117622e8cf687fb0ff467d45178bba343a232c5d719ed028614280a080df01bc67a445d88ba11921fec25d07f9143e2d98cf689f3377428b40c9819233da25bc4f91a1d11665f3845887830f04287415982b212da20dccad0835179e1508cf48bbb331c31a435b86b633da066c0cd19ed10de21b8d0e8baf0b9c2fd444999ce11221f7c3ef1a1d0ec61d88d0e85ab0b5467f424f862e093a02cc0591a1d172e1ce86de891f259c24740e983ea03a22e1c2eb0b85) (ReplayFast.packedGroup 6 0x18d4049c2e70127040c049ccf901270e94049ccf301270974049d087012719b4049c98501274144049d027012716dc049c595012714fc049c9b30127265c049cf0f012701c4049c3e901271394049cfb101273ef4049c26d01274084049c47f0127122c049c3d7012710ac049c50d01271214049c9ef01273b6c049c5eb0127309c049c6630127485c049d1f1012719a4049d19d012748ac049ccf501270094049d00f0127406c049c46d01271224049c2810127436c049c4950127046c049c6cd01270164049c02f012712dc049cb2901272c44049cb1d0127341c049c30b012713fc049c40f0127019c049c17101270464049c093023f110c08fc5b1023f1a2408fc921023f04a408fc8fb02a5046e335811ba10e046e336811b8142046e4c2811ba0a2046e813811b8c6a046e1aa811b8b6e046e2ca811b8a7e046e4a9811b9332046e002811b8ca6046e688811b9366046e4cb811b9e1e046e038811b87d2046e272811b9f62046e4ca811b9f7a046e136811ba042046e23f811b8916046e1eb811b8856046e286811b890a046e80d811b88da046e244811b8502046e86d811b892a046e212811b8a26046e173811b8206046e67c811b874a046e12e811b9f16046e4f7811b8bd6046e613811ba456046e277811b8cc6046e90b811b895a046e8f8811b8cd2046e8ce811b99ea046e608811b922a046e4a4811b82ea046e08d811f8332047e32e811f8c0e047e7bd811f86b2047e7c9811f8e52047e7d6811f87da047e38f811f8c22047e115811fa02e047e122811f8866047e137811f8e26047e86b811f8d1a047e259811fa3ca047e8f1811f8a9e047e6968118823719ac08dc6530237344408dc9530237028408dc99502370d5408dc513023718d408dc2e70237040c08dccf902370e9408dccf30237097408dc9b3023719b408dc9ef0237265c08dcc27023733d408dc40f0237063c08dc18102372c5408dcb0902370f8408dc3dd023708ec08dc4c30237114403241038cd6040e32981039a22040e4d9810392a6040e33681038142040e4f781039db6040e4ca81039f7a040e4c28103984e040e331810387f2040e0248103823a040e2fa8103a1c6040e06b8103922a040e80781039292040e081811b8236047e207811f9f12047e588811f90d6085206bcd1101af26cc06bc6cd01af063406bcb11081d02864ca80a19f7a028632980a19a2202864d980a1984e028633180a18cda02864a980a1a01e028605080d787f2035e02480d7930a035e06b811f9f12047e08e811f8bea047e871811f82363b6a08ecc110435046e335811ba10e046e813811b8c6a046e1aa811b8b6e046e2ca811b8a7e046e4cc811b800a046e329811b9a22046e4d9811b932e046e787811b80e2046e1f4811b9f62046e136811ba036046e236811ba0a2046e244811b8502046e7bd811b9f26046e7d6811b8e32046e80b811b8866046e243811b8e26046e2ee811b89ca046e810811b88fe046e13c811b87ae046e215811b8906046e242811ba1b6046e24a811b884a046e331811b8a2e046e2f5811b984e046e915811b89de046e90b811b895a046e8f8811b8cd2046e8ce811b8cda046e2b1811b8966046e34c811b878e046e1d4811ba192046e576811b85fa046e0bb863681af194c06bcd1101af26cc06bc66301af309c06bc66d01af254c06bc86701af21d406bc94901af245401740a1a01e028633580a1932a02867de80a184be02864cc80a1800a028632980a19a2202864cb80a19e1e028633180a18a2e02862f580a1a456028627780a1a42e028625680a186aa028628980a1a3e2028633480a1a33a028667a80a1a10e028631a80a18b6e028617380a18b2a028667c80a1874a028606b80a19a12028622880a18136028627e80a18732028612080a18a12028626180a18be602860d980a18376028626a80a184f6028609780a18642028627180a18b1a028636680a180b2028625980a185d6028655180a19a0e028687180a18b4a028676d80a18236028206bc00501af19ac06bc99501af266406bc35501af144c06bc63501af0b9c06bccf901af0e9406bd08701af409c06bc5b701af165406bc53f01af254c06bc65301af344406bc9b301af265c06bcf0f01af01c406bc3e901af139406bcfb101af3ef406bc26d01af408406bc47f01af403c06bd01b01af11b406bc27901af0f5c06bc42b01af120c06bc48501af097c06bc66301af145c06bc5eb01af309c06bd21701af47c406bc66901af467406bd22b01af33d406bc66d01af035c08ec499023b299c08ecd07023b438c08ec067023b13b408ec52b023b15fc08ec985023b046408ec675023b0bbc08ecedb0125046667c81198a5a046629281198afa046630c8119800e0466100811985ca0e2a06bc00501af19ac06bc99501af0d5406bc63501af33e406bd08701af409c06bc5b701af165406bc53f01af254c06bc65301af344406bc99701af3c3c06bc07101af0fa406bc4e501af3ec406bcfbd01af09b406bd02101af11fc06bd00f01af406c06bc46d01af09e406bc3d701af10ac06bc48301af121406bc66301af145c06bcc2701af485c06bd1f101af19a406bccf501af19b406bc0d702332a8c08ccab502333b6c08ccd070233438c08cc067023313b408cc52b02332784079c99501e72664079c51301e7))) (q (q (ReplayFast.packedGroup 6 0x2fe2f280bf8a1e02fe0d480bf8caa02fe68880bf849202fe1f180bf932a02fe67d80bf876602fe67980bf824602fe6f080bf82fe02fe08880bf8d9e02fe07680bf872e02fe26480bf898e02fe12f80bf93aa02fe4f080bf91aa02fe47380bf82fa02fe2f980bf812602fe0cc80bf812a02fe20880bf9a1202fe0b080bf81c602fe0b480bf8eaa02fe53380bf86da02fe09b80bf85de02fe0ca80bf861602fe05f81a1927606821cbc2b31a1d05be0fa816f85ce05be1f1816f872e0446683811187c60446687811199ea044620e8111830e04464c2811199fe04464ca811199f604464cb8111933204460fa811185ea0446289811181c204461e181118a72044627381118b12044612481118bca044624e81119a220446287811188ba0446580811180f60446230811187020446088816f82de0f9e1ec83e785220f9e12a83e78a6e16121f1cccf07c714e4688439793320e5e0fa839785ce0e5e4cb839799ea0e5e0c38397932a0e5e67d839787660e5e679839782460e5e4c2839799fe0e5e6f083979a1e0e5e17a83978a260e5e07083978a720e5e1ce83978b120e5e12483978bca0e5e287839783520e5e1f3839784be0e5e12e83978b720e5e1f18397872e105e2dd8417924a105e4968417882e27ba1f1c1f507c702541f1c09b07c50f9e67a83e7830e0f9e4cc83e783ea0f9e17383e7930a0f9e67f83e7932e0f9e68783e7932a0f9e67d83e785ea0f9e2c483e781c20f9e2f283e78a1e0f9e0d483e78a260f9e1d983e799e60f9e2f983e781260f9e04a83e388220f8e68483e38ba20f8e184836c876b331c1dac96b076b0c041dac40f076b0b242ec43a98a260ea64ca8cfa85cf0b9c1d4c5130753265467d436f85d60dbe193836f80061af20edccf303b71cfc0edc1db0c610d4e259835384a60d4e8f28353a3c60d4e21783538a6e0d82173c99905cf187c173c20705cf2614173ccff05cf177c173c2ab05cf3444173ccc905cf309c173c30b05cf0e7c173c61b05cf0cd4173c96b05cf0364173cd0705cf0b9c1a9c25f06a723a41a9c99506a7111c1a9c45706a719341a9ccfb06a734241a9c52d06a70c041a9ccf3065302441e0430184420c062df82ee85cf2664173c61f05cf081c173c98505cf33fc173c5df05cf3444173ccc905cf33d4173c33505cf25ac173c2e7060327bc180c995060333ec180c29d01e50b9e4cc82e78c3e0b9e4c282e799fe0b9e2ef82e79a220b9e66482e792d60b9e19a82e7984e0b9e10382e785560b9e18582e78c360b9e58882e78b9e0c4207ec0fd099d0b965bf82e587160b96663830285c3377c2dd4169819e05a63a8816885272664149c44f05fd09ee47f82d684df141c137c0670a3509061568cf4847b0c0411ec5df0759086e2ee821b8ac6086e167821b8966086e0b9821ba1920f1a100cc270403331c100cc1104032dfc63341e797fa079e60081e7975a118a0f0c83f0c05077e13681df8dae08f20ebc1bd03af20840eb41b38bea343a0cecd09033b0ca40cec381033b2804388418f9f26063e7ca818f9f16063e1fc87288303098c04441758bbe05d6293864e82e328b41fb415383c2054e4268cf88133006404cc53f013301c404cc023013307ac04cc09902a73ec40a9c26d02a740840a9c1e502a73e540a9cfad02a71c640a9d01d02a712040a9c48b02a70f5c0a9c42b02a712340a9c48502a70fb40a9c22b02a740640a9c47d02a712240a9c28102a7436c0a9c49502a710940a9c39502a71834098c22f07f1047e1ce811e8193092c064c997019104b6155854282530b8c6884123932a048e67d8123930a048e67f812399ea048e4cb81239052048e0868cf2823f0bac2e64103860218d2079c99901e718d4079c2e101e7254c079cd1101e7309c079c04901e70014079c43d01e703cc081c5130207098c081c103023f046c08fccf5023f0ab4017411b9a22046e024811b984e046e4a9811b98b2046e164811b879a046e207811b97c2046e576811b85de046e1f8811b89f2046e073811b8c62188a081cc270207319c081c43502070b24081c3cd02070ce4081cbe102070fc430f40f3955a03ce63380f3955a03ce28980f384c603ce23b80f3886a03ce56f8d0881430284079c2b301e73444079c51701e73444079c04901e7309c079c95301e700bc079c2c901e721ac079c40f01e718cc32540a199f202861a980a1932a028667d80a1a10e028681380a1a01e028600980a18c6a02862ca80a18a7e02864a980a1932e028678780a180e202861f480a18b6e028627280a1a03e028623f80a18906028624280a19f6202860fa80a18206028667c80a19a22028661380a1814203ce2fc80f39a0e03ce03380f3805e03ce1fa80f3876203ce55180f39db603ce87180f38a2e03ce90b80f3800a03ce7de80f3812603ce13680f39a1203ce80d80f388da03ce13c80f387ae03ce29580f3823603ce8f880f3858a03ce2d180f3811203ce28980f3893203ce08c80f38cea03ce58880f381e627ba08dcd110237309c08dc953023700bc08dc3b10237301c08dcbf10237117c4f7410399f2040e4ca810384ba33ea050c2b319f1024e67d80939332024e0fa809388a2024e04d80938a3a024e2f9861e800b0014049c66b01272664049c65301273444049c95301270284049c99501270d54049c5130127) (ReplayFast.packedGroup 6 0x144c0b4c41302d315ac0b4c2ff02d3143c0b4c4a902d33b6c0b4c36702d30d340b4c02302d343440b4c72902d343ac0b4c61102d344240b4c49f02d310bc0b4c72b02d31c740b4c25302d312c40b4c27f02d347c40b4d1a302d346840b4c1e9095d04fe4cc813f83ea04fe173813f930a04fe4ca813f99f604fe67f813f9a1e04fe161813f8a26172209bc999026f07d409bc621026f172409bc631026f08c413d411183ea0446173811199ea04461528d0e81e32654078ccfb01e3144c078c99901e307d4078c2e701e32654078ccfb01e32614078ccff01e3403c078cfbd01e316dc078c99701e33c3c078c59501e314fc078c07101e30fa4078cfb101e309b4078d01b01e30fe4078cf7b01e33b6c078c91f01e303c4088c0bf02234674088ccf502234864088cd0f022348ac088c61f02230bfc088c2490223177c088c5e50223081c088cd11022313bc088c4a90223333c088c4ad0223008c088c72902230c74088c18f022304fc088c111026f100c09bccf3026f1cfc09bc755026f0bbc09bc30b026f30cc09bc13702d3097c0b4c9e102d3024c0b4cd0902d30db40b0c60902c30bcc59e4137933204de0fa813785ce04de4c2813799fe04de4ca81379a1e04de4cb813799f604de0788137923e04de17f8137849204de30f81378bbe04de2f28137840e04de09f8137817e04de8ce8137a45604de90c813789de04de256813787f204de78781378b2a04de76d813799ea04de2548137804604de3948137a01e04de7de81378b6e04de29f813780e204de1f481379f6204de1368137a03604de7bd8137863a04de0c78137822204de201813799e604de3aa81378e7e04de6888137999e04de1778137861604de6198137832a04de1ea8137a3e204de8438137a0a204de00c8137a03e04de2408137891604de1eb8137802604de2468137890a04de2448137850204de86d8137892a04de2f58137923604de06781379bc204de4f78137882604de1e981378fd204de3fe813782d604de39381379a1204de8898137872e04de09b8161a04e05861b681618a9a05867c4816189ea058634e8161946205865148161896605861fb8161a3c6058626581618d8212ea09fcd11027f333c09fc0cf027f378409fccf5027f23a409fc413027f0f4c09fc10d027f342409fccf3027f0eec0b04111933204464ca811199f604460fa8111930a044667f81118d7e04460718111832e04468438111a0a204467de81118b6e044600c8111a01e044680f8111932e044678781118b2a044629f811180e204461f481119f6204461368111a03604462408111891604461eb8111802604462468111890a044624481118502044686d8111892a044630f81118bbe04466888111999e04462f58111840e04462f2811185fe044606781119bc2044667a8111a3e2044626e81118b1a04462598111822204fe12f813f84ba04fe209813f87a604fe7c4813f821a04fe287813f861204fe393813f9a1204fe889813f99e604fe0d4813fa04e04fe3aa813f89ee0652088c985022333fc088c999022307d4088c61f0223177c088cd110223333c088c2490223265c088c995022333d4088c5f302231604088c24b022314b4088ccf302230f64088c73f087d03c66f080f182d203c61ce80f1843203c60788111933204460fa811185ce04464c2811199fe04460b781118c3e04462ef81119a2204466678111849204460d28111827e04466878111932a044667d811181c6044635f8111932e04466f0811199ea044610381118826044612f811191d204462f981118496044626e811199e604462c081118e7e04463aa81118b3a18aa078c99901e307d4078c2e701e32614078ccff01e305bc078c61f01e3177c078cd1101e3333c078c5e501e30924078cd0f01e305a4078c58901e30e74078c99501e333ec078c0e301e3206c078c14501e304fc078c99701e33784078ccf501e30434078c40b01e3143c078ccf301e30444078c0cf01e30584078c72701e31674078416f932a05be2898cfa82d326640b4c99502d30bd467d40e39332038e0fa80e38b0e140a05fc999017f07d405fc2e7017f265405fccfb017f261405fccff017f265c05fcde1017f33d405fcd0f017f061c05fc41d017f0ecc05fc123017f33cc05fc16f017f145405fc61b017f187c05fc56b017f0bfc05fc655017f15ec05fc5e5017f344405fc50f017f02fc071c13f01c70514071c0e302d316740b4c11102d3033c0b4c72701e30784078c0f102d3049c0b4c5c702d30acc0b4c05d02d318040b4c733045104466f08218817f02fc071c99901c707d4071c2e701c733d4071c18701c7048c071c16f01c71454071c61b01c73784071cd0f01c72654071ccfb01c7265c071c3b301c733cc071c3e301c70bfc071c24901c72614071ccff01c71954071c61f01c71794071c16101c718c4071c50f01c706a4071c11101c71b3c071c0e302d310440b4c5f302d309740b4c4cb02d3081c0b4c92d07d50586688816183ea058618481618eaa058617783d881c73444071c98501c733fc071c99501c733ec071c99701c733d4071c1f501c7097c071c9d501c717cc071c3d501c71044071caed01c70c2423340bf99ea02fe0c380bf933202fe0fa80bf85ce02fe4c280bf99fe02fe4cb80bf9a1e02fe0b780bf8a2a02fe17f80bf8c3e)) (q (ReplayFast.packedGroup 6 0x15e688805780ae031647e80c5818a038e05480e38482038e15380e3833e038e0e681c6818b3444062c999018b07d4062c623018b1984062c241018b333c062c207018b343c062c517018b309c2ed4057929e015e31a8057819e015e4cc805783ea015e31880578b76015e3118057854e015e1208057999e015e103805793ca015e68780578366015e1f880578092015e608805785a6015e6838057979a015e1c5864c80a32664028c1f500a30ba4028c23d0c6100760fa801d85ce0076687801d848200764cc801d83ea0076173801d9a1e00764ca801d930a007667d801d99fe007600e80519a2201462ef80518a26172200ec01d00a3421c028c99900a307d4028c2e700a32614028d05100a32654028cfbd00a333ec028ccff00a316dc028c01900a3403c028d01f00a3265c028cf0f00a31654028c53f00a301c4028c3e900a33ec4028c26d00a3406c028c48100a3122c028c3d700a3004c028c48d00a31214028c11100a3409c028c46d00a31224028c28100a3436c028c49500a31094028c00100a30fe4028cf7b00a303c4028cd0f00a302fc028d19d00a33784028ccf500a34864028d22b00a317ac028cccf00a326cc028c51300a3104c028c61f00a315ac028c2ff00a3048c028c10d00a3177c028c5e500a32484028cedb00a333cc028c4ef00a312a4028c50f00a3008c028c4ad00a31ca4028c18f00a33eb4028c71900a3405c028c43300a3121c028c71300a31774028d0d700a34434028c05100af155402bc057018b341c062d0e3018b0d34062c367018b14f4062d0d1018b43ac062d109018b0a1c062c2b1018b10bc062c611018b0acc7c4405799f6015e67a805783ea015e20880578a76015e0b280578be6015e0f9855080a34434028cfbd00a333ec028d1f100a30e5c028cf8900a31844028c68d00a30934028c4b300a34424028d1e500a3478c028c28700a32f84028c05100af1a3c1e840519a0e0146871805186ce09c200ec01d00a3421c028c99900a307d4028c2e700a32614028d05100a32654028cfbd00a333ec028ccff00a316dc028c01900a3403c028d01f00a3265c028cf0f00a31654028c53f00a301c4028c3e900a33ec4028c26d00a3406c028c48100a3122c028c3d700a3004c028c48d00a31214028c11100a3409c028c46d00a31224028c28100a3436c028c49500a31094028c00100a30fe4028cf7b00a303c4028cd0f00a3038c028c0bf00a34674028cde100a333d4028d21900a348ac028c25f00a323a4028c09300a347c4028d11300a30bd4028c51300a30ccc028c39d00a31624028c61f00a3111c028c5f300a33444028c4ef00a32484028c5e500a3092c028c08d00a30214028c41100a317ac028c4ad00a323fc028c4a900a3341c028d0e300a30e5c028cf8900a33e4c028cfad00a31c64028d01700a310cc028c48700a31c4c028c5dd00a3435c028d10d00a30f7c028c05100af0d3402bc16b00af12cc02bc23f00af08142c6405199fe01460fa805187920146287805185be01460bd8051840601461028566803b421c00ec999003b07d400ec2e7003b261400ed051003b265400ecfbd003b33ec00eccff003b16dc00ec019003b403c00ed01f003b265c00ecf0f003b165400ec53f003b01c400ec3e9003b3ec400ec26d003b406c00ec481003b122c00ec3d7003b004c00ec48d003b121400ec111003b409c00ec46d003b122400ec281003b436c00ec495003b109400ec001003b0fe400ecf7b003b03c400ecd0f003b038c00ec0bf003b467400ecde1003b33d400ed219003b48ac00ec2b3003b3e2400ecf93003b3eb400ec719003b405c00ec433003b121c00ec713003b177400ed0d7003b443400ec13f003b059400ec24b003b023400ec085003b026c00ec411003b33cc00ed113003b341c00ed0e3003b20a400ec3df003b04dc00ec5df003b179400ec2c1003b0af400ecd11003b13bc00ec5eb003b12b400ec169003b097c00ec8e9003b022400ed1f1003b014400ec2f5003b144c00ec4e7003b0fec00ec589003b15e400ec4a9003b015c00ec16b003b143c00ec193003b0e4c00ec17b003b042c00ec3c5003b3b6c00ec0c5003b084c00ec01d05b905ae2f5816ba1c605ae683816b8a7e05ae038816b9ef605ae7c9816b9f5a05ae38c816ba02e05ae219816b890e05ae389816ba33a05ae1b3816b869a05ae868816b896605ae875816b8b1a05ae884816b808a05ae129816b844605ae76d806a82d326640b4d22b02d307d40b4c2e702d348640b4c98502d333fc0b4cd0f02d337840b4c99502d333ec0b4c0f102d304fc0b4ccf502d3265c0b4c16502d3092c0b4ccf302d320a40b4c13702d3177c0b4c4ef02d312b40b4cd1102d3333c0b4c5eb02d317940b4d08702d341440b4cfbd02d316dc0b4c01902d3403c0b4d01f02d33c3c0b4c59502d314fc0b4c07102d30fa40b4cfb102d309b40b4d01b02d312040b4c48b02d30f5c0b4c11102d3409c0b4c46d02d312240b4c28102d310940b4c3f902d33dec0b4c2b302d33e240b4cf9302d33eb40b4c71902d3405c0b4c43302d3121c0b4c71302d317740b4d10d02d3026c0b4d11302d30f7c0b4c41102d3438c0b4cd0702d334240b4d0d702d326d40b4c01302d312340b4c48502d3436c0b4c49502d300040b4c0e302d302fc0b4d19d02d3) (ReplayFast.packedGroup 6 0x26d4018ccf5006325ac018c45100633424018c44f00631104018c339006307d4018c2eb00631024018c12100630c9c018c5c300630494018c003006300fc018c6a10063108c018c0a90063029c018c03100a30884028c30d00a3275c59f404383ea129a008c9990023144c008c1f500230044021c5cf0c4500ee021861480230074008cce1002325ac008c6350023177c008cd110023309c008c5130023002c008c0110077036401dcd070077139c01dccf50077107c01dc2ab0077081c01dc30b00772c0401dcaed0077265401dc0490077265c01dc39f0077178c01dc6050077114401dcd090077110401dc1f50077171401dc05100770bbc01dc6890077088401dc2010077319c01dccf300770e2c01dc38d0077024401dc0cb007700ec02bc0c300af100c02bc3cd00af160c02bc25b00af119402bc19700af095402bc3c500af0d8c02bc00d07fd014631a8051889e0146220805183ea0146001805191fa01460738051859601460c98051924201461ff805186c6075a008d087002318d4008c5b7002325ac008c9990023177c008cd1100232654008cfbd00230064008c595002314fc008c01d0023112c008cce10023081c008c99700233c3c008c07100230fa4008cfb1002309b4008d021002310ac008d027002311fc008c27d00231214008c3f900233dec008c2ab0023309c008c5eb00230124008c4ef00230e7c008c44f00231104008ccf5002312a4008c4510023444c008cd0900234674008d22b00233044008cc130023403c008c56300230e34008c64b0023406c008d1f100230b44008cedb002311b4008c6670023008c008c27900231ca4008c18f00230f5c008cfad0023073c008c71900230a04008d01700231094008d0db002310cc008d10b00231254008c3df00230acc008cf8900231a74008c65f002312cc008c71300232614008c47b0023435c130400b80de002e31a800b8b2a002e29f800b8b6e002e1fc800ba04e002e21e800b803a002e670800b8a26002e4b5800b88a2002e684800b889e002e220800b83ea002e120800b99ea002e254800b80a2002e153800b9f12002e807800b83f6002e009800b89ca002e7d8800ba03e002e23f800b84fa002e060800b818a002e688800b8bbe002e372800b8bda002e351800b930a002e871800ba0a2002e245800b801600464f38011932a00464cb80119f7a0046787801184da00460388011a03600467bd801188da00467c98011891200467d680118392004638c80118a56004680b8011886600462438011836a004606780119242004676d801180460046394801187da00461158011848a00460d880118022015e04a80578122015e67980578442015e39f805780ae035e09e80d7828a035e4cc80d78896035e22780d79a22035e39c80d7a42e035e22880d7a226035e68480d7a33a035e91580d78332035e33380d78382035e14480d783ce03ea008c9990023144c008cd1100230b8c008c5df0023098c008c1f5002308ec008c35b0023066c008c205002302a400840cf9332033e28980cf9a22033e17180cf8bbe033e22780cf83ea033e47f80cf847a033e10e80cf85b6033e0a880cf8022033e054819a818b18d4062c263018b2664062c43d018b0074062c44b018b3384062c513018b25ac062c339018b07d4062cc27018b0314067c5df019f0b8c067c6e5019f00bc067c5b5019f033c06bc9e71679033e28b80cf95da033e20d80cf89f218c2062c96b018b06cc062cd07018b26cc062cc27018b0a54062cce1018b0474062c635018b0314067c0d701e503164d980c5984e03160fa80c58b96031637280c5818a0e7a060c63501833384060c513018325ac060c1f5018326d4060c10301833444060cc2701830124060c1b301830474060cd0701830304067c02f019f172c067c6e5019f0c0c062c12d018b0e2c0c040c19332030608180c19a22030628b80c1936a030602480c18c6a030613180c1887a030667080c18a2603060fa80c1879a030617280c18b96030608d83b080df0a7467a40518196014202bc99500af33ec02bccf300af014402bc29d00af015c037c99900df0074037cce100df25ac037c51300df1144037cd0900df18d4037c0c500df0304037c13900df01bc067c63d019f0adc09440c580ae031667080c5854e031600e80c58896031612080c592d6031619c80c580de03162cd80c5967203164f585d880df25ac037c2eb00df2ad4037cd0700df01bc062c127018b2794222406f803a01be55a806f9a0e01be195806f854e01be120806f8c6a01be227806f888201be0fa806f821e01be03780c5818a033e61380cf9a22033e4c280cf8bbe033e05980cf80fe0772062c96b018b0474062c5d9018b0b44062c9dd1285015e02b80c596fe031615380c58452279202bc29d00af017402bc51300af098c02bc5b500af338402bc63500af0b2402bc8fb00af21a402bc87100af21dc02bc01d00af114402bcd0900af088402bc96b00af20a402bc44100af276c02bc04900af0a5402bc2d300af252c02bcd1100af103402bc21900af16cc02bc10300af177c02bc69f00af1cfc1864051932a014614e8051803a01460ae8051833601460fa805199f60146289805184c6014611d8051808201460a78051819e014667980519052014622780518c6a01464a7805180a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30602480c18746030625680c1823a03060178083a3e2086a01fd087007f16dc01fc595007f14fc01fc071007f0fa401fcfb1007f0fe401fcf7b007f266401fc44f007f110401fccf5007f12a401fc023007f063c01fc1df007f406c01fc46d007f073c01fc281007f3eb401fc719007f405c01fc433007f414401fc487007f1c4c01fc5dd007f1ca401fc611007f093401fd109007f114401fd113007f139401fd01f007f11fc01fc279007f0f5c01fc425007f443401fc3df007f112c01fc6a3007f438c01fcd07007f467401fc1f5007f48ac01fc351007f013c01fc083007f10bc01fc06b007f0d8401fc223007f0c6401f40838e56020e2588083a346020e90b808388d6020e15880838e3a020e29e8083851a020e2568083a3e2020e1d1840680df002c037d08700df409c037c99900df07d4037c51300df188c037d00f00df18d4037c5b700df1654037c53f00df0074037c44b00df3384037c96b00df00c4037c99700df3c3c037c07100df0fa4037cfb100df0fe4037cf7b00df113c037c44100df33d4037c4a900df1b94037c01100df1a8c037cd0700df3b6c037c02300df063c037c1df00df406c037c46d00df2654037cfbd00df073c037c28100df3eb4037c71900df405c037c43300df010c037c0c300df33cc037c98500df4144037c48700df1c4c037c5dd00df064c037c00300df1144037cd0900df0884037c6dd00df0e4c037c35b00df0234037c46500df0f24037d0e300df1394037d01f00df10ac037c47f00df09f4037c48500df09e4037c3d700df14ac037d19d00df48ac037c06700df13b4037c0a100df0974037c05700df013c037c06f01070c64041c0db010705e4041c4790107049c041c2eb0107047c041c5b50e75013e027824e80df485c037cd1300df0d84037c0dd00df0f1c037c12700df0bac037c11f00df1b34037cb850511015e297805787721612021d0270087403c021c635008716dc021c3f900871654021c53f00873384021c96b0087265c021cf0f008701c4021cf7b0087113c021c441008733d4021c4a900873b6c021c0230087063c021cfad00872654021cfbd00871c64021d017008710cc021d08700870fa4021cfb10087077c021d01b008711b4021c1cf00870a04021c4e50087407c021c47f008709e4021c3d7008710ac021c27d00871214021c6a30087438c021cd0700871144021d11300873424021c40900870d9c021c52300874364021d0f300874354021d0ef00874434021c3df008701bc021ccf300870884021c9850087010c02bd05100af121c02bc71300af434402bd0eb00af442402bc72b00af015c041c067010713b4041c0a1010707bc041c1270107093c041c0e50019015e82880579332015e22880579a12015e225805799e6015e11080579a0e015e1b3805799ea015e20480578352015e76d8057a1c6015e8078057932a015e7de805792d6015e4cb80579e1e015e90b80578c6a015e2ca805787f2015e8138057889e015e22080578952015e8438057a226015e8ce8057a456015e7c4805781a2015e28080578e3a015e0d78057a346015e02b808380ba020e0348083a3e2020e1448083851a020e61380838092020e08e856280af015c093406f99ea01be683806f881201be289806f83ea01be065806f80b601be1d2806f824e015e08280578106015e15c8057865a015e1918057814e067a021c00100872664021c44b00871a8c021cd0700870d9c021d0e3008717b4021d217008733d4021d08700871144021d11300873424021d19d008748ac021c0cb00870b84021c995008716ec021ccf300874144021cfbd008723f4021c4f900871224021c71900871b74021c54d00870a04021d0170087442c021d0d5008710cc021c3df008743bc021c4870087441c021c71300871cac021c34d00874344021c4b1008743ac021d1a30087440c021c71d008709fc021d1a10087010c02bd1f100af015402bc4ab0a09010e684804383d203da006cd07001b1024006c127001b1194006c00d0087020c021c3c5070100c60088031a42e00c61fc8031a04e00c6005803199ea00c64cc8031803a00c667080318a2600c64b58031889e00c60fa8031936a00c64d48031936600c610380319a2200c637280318c4600c635180319a0e00c687180318062010e0d4804380da010e23a80438086015e192805183ea01460a78051875a16ea021c9990087113c021c441008733d4021c4a90087421c021c96b00871144021d11300873424021c44b00874674021d22b00870174021c1fd0087016c021cf8900873b6c021ccf3008720a4021c2210087265c021c0690087076c021c19500873c3c021c289008715341a34031933200c600e8031889600c66708031801600c6008803183ea00c62898031840e00c637280318c4600c631a80318062010e2208043889e010e4da80439352010e4d980438086014635180519a0e014680780519a2201468288051a42e01462db80518b2a01461fc8051a04e014667a8051a10e01462288051a22601466848051a33a01469158051872601460c98051807e014676d8051824e014602e805183fa014602d80519f120146679805184460146110805180d2014639c8051851201464ca80519f7a1132018c01d0063112c018c6a30063341c018c207006326cc018c9a90063) (ReplayFast.packedGroup 6 0x3784072c99901cb07d4072c51301cb188c072c39d01cb1034072c0e101cb343c072cce101cb17e4072cd0701cb170c072d21701cb33d4072c39301cb3ef4072c61f01cb1144072d11301cb3424072c44f01cb403c072d19d01cb48ac072d02701cb18d4072c98501cb16dc072d05101cb00f4072c0b301cb0a8c072c00701cb038c072ccf901cb3e24072c03701cb00c4072c28901cb061426d40e380ce038e1fe80e382aa049a05bc1f5016f261405b40db873a036e20680db9bc2036e0ca80db8352036e06280d79a1e035e67083a6818b07d406240d183ea034611080d19a1e03462cc80c5930a02da040cde1010333d4040c6530103000c040c73f01030304040ccf901030314040c995010333ec040c5130103033c040c5990103116c04040cf9332033e0fa80cf868a033e1f9861e81030e74040c40d010307d4040c07901031664040c081019f18d4067c5f9019f23f4067cd07019f1784067c067019f33ec067c32d019f144c067c25d019f029c28f40c59332031632980c583ea031631080c5870e031631180c586ae031619c80c59a12031628a80c58a2603162a280c580f2031604080c599f6031633880c58e120316309819c81833784060c9990183194c060c73f018307d4060c829018323f4060c63101830ea43114043803a010e67a80438062010e32280438086030667980c1803a030600580c199ea030601880c183ea030628980c1807e030615080c199c2030637280c1818a030612f80c19052030635180c19a0e030668880c199ea03064b580c188a2030668480c18882030661380c19366030618080c1823a03064f780c1876a030659480c1907e030647d80c181822532062c1f5018b144c062c03f018b1b94062c96b018b20a4062c01d018b112c062ccf5018b3384062c6a3018b341c062cd11018b1144062cd09018b1104062c339018b309c062c9b3018b0c04062c11d018b00bc062c40f018b0634062c5b5018b0b44062c8fb018b2cf4062c94d018b2784060c5bb01830bc42d940438196010a05dc5eb0177177405dd0d70177443405dc3df0177093405dd10901771cac05dc4b10177468c05dc0bb01831a342fe40bb956a02ee87180bba20602ee23580bb8a9a02ee20080bb885e02ee18f80bb81764322037cb8523e1014e1bc8d0680870bac021cab5094900fe4cc803f855600fe915803f89de00fe90b803f895a00fe688803f99c200fe613803f936600fe28b803f861600fe177803f930a00fe00e803f92d600fe0d9803f9a0e00fe220803f889e00fe001803f832600fe1b3803f801600fe4cb803f9e1e00fe871803f932a00fe7de803f87f200fe2f5803f99ea00fe018803f8c8a00fe254803fa10e00fe289803f99fe00fe828803f8b2a00fe2db803f8a7e00fe038803f87d200fe7bd803f9f6200fe136803fa01e00fe80d803f807e010e7d680438e32010e80b804388fa010e24480438502010e86a8043a1de010e02180539db6014e2f380538046014e7c48053872a014e029806f88a201be889806fa1c601be683806f888201be227806f800601be0c9806f86ce01be00c806f8a7e01be038806f87d201be7d8806f84da01be810806fa03601be240806f891601be1eb806fa1b201be879806fa21a01be1ef806f864e01be225806f8bd601be254806fa33a01be884806f8e5601be258806fa34601be0e5806fa34201be13f806f8e3a01be24f806f835a01be76d806f826201be1bd806f81960dda021d0e30087341c021c4410087113c021c0030087064c021c36700870064021c53f008701c4021c3e900873ec4021c26d00874084021d01b00871204021c48b00870f5c021d0d9008743cc021c42b00871234021c4850087148c021c0010087112c021d19d00870d34021c7130087121c021cedb0087179c021c02300873e241ca403f83ea00fe7c9803f831e00fe7c4803f86b200fe1d2837a80632664018c01d0063113c018c4410063002c018ccf5006312a4018d0870063112c018cce1006325ac018c4510063444c018cd0900634674018d22b0063409c018c63500630fe4018c0110063485c018c031007f265c01fcf0f007f00fc021c2ab0087177c021c3f100873444021c4ef008717ac021cc270087145c021c1b300870124021c4ad00870474021c12d0087192c021cd070087438c021c56300870e2c021d1f100870b44021c089008712cc021c66700870974021cedb00872614021cf89068d00fe4cc803f803a00fe225803f99c200fe005803f806200fe4ca803f9f7a00fe31a803f8b6e00fe2ca803f8a7e00fe4b5803f932e00fe787803f80e200fe1f4803f89ca00fe215803f9f6200fe1fc803f9ef600fe008803fa42e00fe813803f889e00fe220803f99ea00fe254803fa10e00fe289803f88a200fe889803f9a1200fe8ce803f83ea00fe915803f8dca00fe311803f8d4600fe807803fa1c600fe80f803f88fe00fe13e803f890a00fe76d803f804600fe0c7803f83be00fe7d6803fa03600fe236803f84f200fe1eb803f8e3200fe0e7803fa02e00fe140803f886600fe021803f8a5600fe1c9803f832600fe1e4803f86b600fe061803f88ca00fe001803f811a00fe679803f844200fe4c2803f8dba00fe828803f890e00fe389803f80de00fe7c4803f81a200fe01f80c19a22030627780c1984e)) (q (ReplayFast.packedGroup 6 0xae1fc802b80a600ae367802b8b7200ae787802b83f600ae90c802b899200ae41f802b908600ae038802b9f6200ae076802b9ef600ae136802b8cce00ae0c5802b9f2600ae80d802b8dee00ae7d6802b88da00ae38c802b891200ae80b802b850200ae219802b884a00ae243802b8e2600ae2ee802b838200ae02a802b8c2e00ae144802ba1d600ae4d9802ba1a200ae20289ee80430224010c653004301e4010cd09004333d4010c07500430974010c2550043099c010ccf900430084015c05307b500864cc80218ca600860fa802180f2008604080218c3e008601b8021889e00861a280218e6e0086025802199ea008667f80218c8a008601580218112008620c8021815e00864ca80218c4600861ce8021864e008606080219a1e008601080d199c21a8a025c52f009711c4327402b82f612d2010c1f50043344c010c29100430d94010c32d0043029c010c19f00431644010c1470043087c010c091004300ac010c0210097012c22940c1854a33d2057ccff015f07d4057c20b015f04cc16c407599ea01d64cb807580ea02be41480af854233e203ac0c100eb266403ac1f500eb194c03ac07900eb342403ac08100eb187c03ac44f00eb0d1403ac73700eb06a403ac08900eb09d403accf500eb191403accff00eb265403ac03700eb188c03ac39d00eb378403ac63100eb0a7c03ac73f00eb1d5403ac19500eb0a6403ac0d100eb034c03ac2d900eb013c03ac20b00eb035c03ac15500eb01d4057c64f015f05e4057c52f015f02bc06dc2a119f102be39380af9a1e02be05780db8812014a03ac47100eb01d406dc47301b702bc06dc2a119f1035e4ca80d79332035e0fa80d78ca6035e03c80d79a12035e04080d78c3e035e22580d7806e035e31180d782da035e11b80d78312035e05480d78676035e21180d78c9e035e66780d7877e035e2d084a281a707d4069c2c70bd103464cc80d183ea034613a80d18ca6034630f80d1889e03461a280d18e6e034667f80d18c46034603c80d19a12034616a80d18c2a034608b80d182b2034609580d182a2034610180d1846e034605480d18676034612c80d18c9e034623880d180f6034603a80d183b203460578cf881830224060c999018307d4060c2750183194c060c07901833424060c0810183187c060c44f01830d14060c737018333fc060c995018300dc060c623018333d4060c8ff01831a94060c2d50183045c060c1590183080c060c12b0183053c060c151018308dc060c0a901830cec060c2590183193c060c471018301ec060c07501830764060ccf9015f1c9c057c135015f343c057c29100a5021e3298087854e021e14e80878482021e0438cf88113265467d40818a2602064ca8cfa806f00dc040c40d01033784040ccf501032664040c653010301e4040cd09010307d4040c3390103112c040c4410103113c040c995010333ec040c5130103188c040c39d01032614040ccff0103034c040cd0f01033384040c22101030c44040c02f010317e4040cd0701030204044c089015f2e14057c3a1015f1b2c057c4c1015f2dc4057ccf9015f0a9c057c0af0183179c060c0f701830304068cb1101a3275c068c94701a316cc068c15d01a30e4c068c5a707f903064f780c1967a03064d980c188de13c2057ccfb015f144c057c44b015f113c057c339015f3784057ccf5015f194c057c189015f0554057c413015f2cf4057c3fd015f32c4057c46f015d02266f08089933202260fa80898ca602262258089932a022667d80898a2602263118089873a02262278089930a02260698089881a0226687808999c20226017808987ea022601b808989d6022624c80898882022619c808980f2022668480898112030612e80c199f2030606080d181ae034606d80d18312034206dc3bf01b72cf406dcaed09e1034e4cc80d38ca6034e0fa80d38a16124a068c99901a307d4068c65301a3144c068c62301a302dc068c5ad01a300c4068c5bd1a1d02de32980b78b5602de2cc80878062343a040c25f0103301c3264037806e02064ca8cfa80f3266403cc1f500f3114419b4037932a00de4cc803783ea00de32980378a2600de30f803788a200de68480378a4e00de04080378c4600de1a2803781c200de068803781b600de2a6803799ea00de2278037895200de8898037873a00de8ce80378c7200de8c580378c7600de20680379bc200de9158037816e00de03c80378b5600de2cc8037810e00de81380378c6a00de6878037a42e00de67080378bf200de76d80379a0e00de8718037818a00de67c80379f1200de4cb8037806e034e1fc80d38016034e4c280d39e1e034e14480d3a10e0d1a062c3fd018b057407140b7933202de0fa80b78ca602de28980b78c3e02de22780b78c4602de1ce80b7868a02de29380b7881a02de6f080b799ea02de1c980b7816e031606280d39a1e034e67080d38bf2034e2e180d39a0e034e31a80d3930a034e1e480d38166034e06980e581c603964148cf8816f266405bc653016f07d405bc513016f0d1405bccf5016f033c05bc61f016f114405bcd09016f149c05bc081016f188c05bc0d1016f036c05bc101016f113c05bc109016f12a405bc639016f462c05bc63b016f1d4405bcedb016f3c3c05bc285016f008c05bc0b701cb0394073c9850e6d002e0c2800a81cb) (ReplayFast.packedGroup 6 0x49a028cccf00a3343c028c02900a333e4028ccfb00a3144c028c1f500a31c94028ccf500a3032c028cde100a30714028c3c100a31344028c38300a326cc028c8e900a3104c028c12700a30174028c05b087100de67a8037855a00de0058d0e805307d43904021930a0086044802199ea00860108029830a021a010c089004302bc010c99500432664010c1f50043194c010c07900433424010c0810043187c010c44b004300dc010c44f0043188c010c39d00433784010ccf500430084014c059005300a4028c49900a30e84028c1ff00a300f4028cd0f00a33384028c22100a30144033c52f00cf14c4033c04700cf025c033c0a700cf028c033c34b00cf0b14033c25f00cf33e4033c03100cf0624033c17b00cf104c033c29100cf26cc033c37f00cf1a7c033c2eb00cf11bc07c40519a1e014627580518cfe12da01ec999007b194c01ec1f5007b142c01ec4e7007b011c2c14029932a00a60448029933200a60fa80298ca600a604080298c3e00a601b802980f600a62858029808e00a614d8029999e00a64cc80298ca600a60fa8029810200a61a280298c3e00a62278029806e00a60448029932a00a603d80298a1600a602380298c9e00a603a802986ba00a667a802980b200a620f802989ce00a6057802999fe00a62258029867200a63118029873a00a659e8029831200a601e8029840600a61518029805201464f080518fe20146033805080eb07d403a40519bc2014667a8051824e0146159805180a233e2033c99900cf07d4033c08100cf188c033c39d00cf187c033cde100cf33d4033c05d00cf019c03fccf900ff20a403fc05100ff132c03fc16d00ff213403fc22700ff12e403fc3750b0900a622780298ca600a60958029829e00a61e48029805201fe093807f80960a4201ec999007b194c01ec1f5007b142c01ec047007b193c01ec41f007b02bc01eccff007b187c01ec44f007b074c01ec03d00ff0b6403fc0cf00ff04ac03fc14f00ff034c03fc02900ff012c03fc12700ff0954148404799fe011e4cc804783ea011e32980478c3e011e29380478676011e15180478d0a011e35c804680f7016403dc02100f733fc03dc99500f7022403dc99900f707d403dc65300f701e403dcd0900f7020403dc61f00f700dc03dc44f00f7188c03dc39d00f7378403dccf500f7343c03dcce100f7088403dc07b00ff26cc03fc3b100ff309c03fc2eb00ff01fc059caed01670bbc059c301016711bc059c4f901670b2c059c829016705d4059c0c519f101fe4cc807f83ea01fe329807f80f201fe040807f8c4601fe1ce807f811201fe687807f99c201fe30f807f889601fe613807f896e01fe1d8807f85d601fe4d9807f867201fe4ca807f889e01fe1a2807f9bc201fe67a807f967a01fe0c4807f806201fe67c807f84ba01fe033807f80fe02ce33780b3816a02ce06280b382a202ce1d680de80ff378403fcd0f00ff309c03fc02f00ff0ec403fc2eb00ff26cc03fcd0900ff088403fccf500ff146403fc2f900ff2ff403fcbf100ff03dc03fc3dd00ff32fc03fc0df00ff064403fc12700ff110c14f407b99fe01ee4cc807b83ea01ee329807b8c3e01ee225807b889e01ee19c807b868a01ee34f807b853601ee237807b8a4e01ee39d807b967a01ee175807b831201ee018807b99f201ee062807580fe02ca02cc99900b307d402cc65300b301e402ccd0900b3020402cc61f00b3112c02cc03700b3113c02cc33900b3188c02cc39d00b3341c02cc1ff00b301d402ccd0f00b3016403dcce100f7088403dcab500f71a7c03dc46f168501d64cc807583ea01d6329807580f201d604080758c3e01d6683807583fe01d60108075a04e01d667f8075932a01d67de8075811201d62258075a33a01d601b8075889e01d619c8075a01e01d61a2807599ea01d6285807580ea01ee0c9807b824a01ee01e807b884601ee106807b8bd601ee26e807b805601ee1c1807b856614ea03ac99900eb07d403ac65300eb142c03ad08700eb414403ac07900eb020403ad00f00eb265403acfbd00eb022403accff00eb16dc03ac01900eb407c03ac02100eb409c03ac47f00eb122c03ac3d700eb004c03ac48d00eb121403ad0e100eb14ac03ac61f00eb341c03ac1ff00eb165403ac53f00eb0d1403accf500eb113c03ac4a900eb112c03ad19d00eb00dc03ac33900eb378403ad22b00eb01b403ac47500eb00ac03ac07500f70cec03dc42300f70d7403dc64f00f7333c03dc74300f72cf403dc07b0183265c060cab501831ff4060c7e90183431c060cf0f01834864060cedb01834364060c07101832784060c023018343cc060c3e9018307ac060c18f01833ec4060cfad0183077c060c7190183406c060d017018311b4060c43301831224060c48701830a04060c71301831774060d0d1018343ac060c0c101a30acc29d40c1a226030668480c18706030602a80c187ea030627480c1a1fa030687d80c18b26030626680c182e233e203accff00eb027c03ac685055100ae843802ba0a200ae67f802b8b6e00ae00c802ba03e00ae23f802b891600ae1eb802b802600ae246802b890a00ae870802b8a5600ae684802b9a0e00ae4fa802b8b2a00ae29f802b9bc200ae889802b933200ae915802b84be00ae12e802b99f200ae7c4802b8a7600ae414802b932e))) (q (q (ReplayFast.packedGroup 6 0x11d401dc36300770ffc01dc2b10077190401dc53d094100e667d80398a2600e6220803999ea00e6329803983ea00e60b68039811a00e61138039845a00e602b8039802a00e61488490805700ac01cc98519fd00ae010802b820600ae843802b802e00ae4cc802b8ca600ae67c802b862600ae018802b932a00ae7de802b83ea00ae289802b8c4600ae807802ba04e00ae7c4802b9bc200ae4da802b932e00ae787802b8b2a00ae29f802b80e200ae1fc802b9ef600ae7c9802b8b6e00ae214802b9f6200ae136802ba03600ae236802b839e00ae140802b930a00ae828802b9f5a00ae38c802ba02e00ae219802b890e00ae389802ba1ae00ae2ee802b89ca00ae80f802b88fe00ae245802b87ae00ae009802b8a1a00ae242802ba1b600ae24a802b884a00ae687802b8a1600ae90c802b863200ae18b802b873a00ae00e802b888200ae67a802b889e00ae254802b889600ae8ce802b867200ae03c802ba22600ae684802ba45600ae6a9802b8b7a00ae2e3802b803600ae12f802b84ce00ae247802b8ffa00ae3f4802b9db600ae011802b8e5200ae308802b849a00ae02a802ba1fa00ae87d802b8b2600ae516802b87ee00ae01b802b8b1600ae01c802b857e00ae113802b840a00ae151802b82da00ae19d802b820e00ae065802b818e00ae1c9802b8b0600ae679802b88ea00ae24c802b805600ee346803b86be00ee144803b8c820ffa01cc44f0073110401cccf9007307d401cc23900730e1401cc15d0073054401cc4cb00730b5c01cc05d007323fc01cc127007300e44a5403784be00de0fa8037837a00de1198037844a00de26580378b7200de02e8037805a00de0b6803785ae00de47f829e805b113c016c441005b0f24016c14f0019006e0fa801b8706006e04f801b840a006e01d82a8802f266400bc653002f33e400bc01d002f008400bcde1002f33d400bc9b5002f01e400bcd09002f07d400bc155002f265400bc985002f33ec00bccff002f144c00bc2e9002f005c00dc4130037097c00dc8e9003709a400dc2370037081400dc0a900370cec00dc02d0037160400dc5c71a1d005e4cc80178ca6005e03c8017a226005e01080178206005e8438017932a005e7de801799f6005e4c2801799fe005e1748017a01e005e1898017a04e005e7c4801799f2005e00e801782b6005e78780178296005e77980178a7e005e038801787f2005e7bd80179f26005e21480178b6e005e7d8801784da005e80d801788da005e0e780178502005e82880179f5a005e38c8017a02e005e2198017890e005e38980178bba005e220801799ea005e22780178952005e76d80178046005e39480178c22005e1268017a212005e39580178032005e80f801788fe005e245801787ae005e2128017a21a005e1ef8017a1ae005e00980178a1a005e2428017a1b6005e24a80178002005e1ce801783ea005e027801782aa005e0bd80178306005e2258017a33a005e19c80179a12005e915801799ce005e667801799c2005e6878017a432005e28580178c2e005e02a80178c16005e10b8017884e005e87e8017a1f6005e8c6801788ea005e8d18017961e005e0d780178e3a005e01b8017802e006e871801b8506006e217801b80d6006e1b5801b86c2006e229801b803600f61c8803d836e088a00bc62d002f10c400bc01704c900de6838037a1c200de2188037850600de03580178eaa005a016c189005b0074016c44b005b0ce4016cde1005b33d4016cce1005b104c016c529005b23a4339402193320086329802183ea008667a8021804200b6679802d819600b64ca802d930a00b667d802d805200b667f802d85d200b667c802d873a00b601e802d99c200b6025802d8d4600b6683802d80b600b60168037819200de0188037881204d2016c985005b33fc016c995005b33ec016c04b005b2664016c2e9005b07d4016c653005b144c016c61f005b113c016c021005b33d4016ccf3005b032c016c24b005b00f4016cce1005b00a4016ccf9005b0e74016c6a3005b341c016c05b005b00b401bc19f006f0c8c01bc2b9006f00dc023c14b008f0b64023c2a3008f011c026c5a9020900b6054802c808f2614023c999008f07d4023c653008f2654023ccfb008f144c023c61f008f052c023c2d9008f0624023c03d008f3384023c021008f33cc023c029008f33e4023c539008f33fc023c2e9008f0e74023c04b008f1a8c023cd07008f0ce4023c047009b0a8c026c35d009b134c026cb3d009b1684026c49909d5012e4ca804b99f6012e4cc804b807a012e4c2804b99fe012e2e782e8807b266401ec1f5007b194c01ec995007b33ec01ec513007b187c01ec44f007b0ce401ec985007b33fc01ec021007b33cc01ec24b007b1c9401ec539007b343c01ec50b007b124c01ec047007b108c01ec35d007b333c01ec04b007b062401ec609007b2cf401ec5a1007b341c01ec4990079012e4ca804b99f6012e010804b99e6012e125804b930a012e67f804b9332012e0fa804b8ca6012e289804b8c3e012e687804b8a16012e392804b889e012e249804b8846012e023804b86ba012e667804b8672012e03c804b9a12012e67a804b8692012e1a2804b8c9e012e03a804b80a2012e133804b84aa012e4cb804b8196012e12d804b815e012e064804b80960136689804d809a) (ReplayFast.packedGroup 6 0xae01b802ba42e00ae144802b805600f631f803d89c2160200ac021002b26d400acde1002b006c00accff002b0c4c00ac653002b002400accf5002b005401ec8e9007b104c01ec031007b0acc6874015804200564ca801599fe00561898015933200560fa80158ca6005628980158c3e0056004801584ba00563378015802e00561fe80159a1e00560aa8030801f0084007c997001f3c3c007c995001f33fc007c319001f1654007c999001f194c007c1f5001f144c007c345001f33d4007c61f001f113c007c4a9001f0ce4007c623001f0e74007c009001f0974007c079001f0e84007cedb001f008c007c1e5001f00f4007c729001f088c007c08f001f161c007c1bb001f1384007cf71001f003c00ac3fd002b112400ac08d002b341c00ac057002900f6679803d9a1200f6011803d83ca00f6394803d8c0e00f67b9803d9ee200f62fd803d83aa00f608a803d8aca00f60a9803d80fa00f64ff849a807314fc01cc0710073467401cc22100730be401cc73900731bb40f6403799fe00de2ca80378a7e00de0108037820600de4cb80379e1e00de0388037932a00de1898037a04e00de2db8037a0a200de4cc80378ca600de0fa80378a2600de1a2803799ea00de30f8037889e00de2548037a01e00de0708037a33a00de004803784ba00de843803780f200de88980379a1200de00b80379a1e00de11080378e7200de0158037800e00de0f686ec805719bc015c1f5005707c41544017932a005e67f80179332005e0fa80178ca6005e28980178c3e005e004801784ba005a00dccff0037266400dc1f50037194c00dc5130037187c00dc0090037097400dcce70037338400dcd0f0037265400bc50b002f13a400d400980420026081800999ea0026843800993320026329800980f200266848009a456002667c80099f12002600e8009867200262258009888200262278009a33a002625480098012005e6738017999e005e6708017a432005e4ca8017932e005e4c280178c2e005e67d80179f7a005e787801799fe005e8288017867e005e2ca80178626005e2db8017873a005e80780178a7e005e81380178032005e009801780e2005e1fc80178a1a005e80f80178852005e7bd8017890a005e23f80179f62005e7c980178916005e13680179f5a005e1eb8017a036005e38c801788da005e80b8017839e005e21980178502005e2438017884a005e86d80178e26005e24a8017a1ae005e00b802b99e600ae01580378c2200de394803780463b6a015c999005748ac015c60b00571a34015c755005727f4015d18d00572c3c25f40178042005e0818017a10e005e0048017930a005e828801799fe005e1898017a04e005e4cc8017932a005e67d8017a01e005e7de80178b6e005e00c8017a03e005e23f80178916005e1eb80179f12005e4cb80179e1e005e2ca80178a7e005e038801799f2005e1fc80179ef6005e7c980178852005e7d8801784da005e80d801788da005e0e780178502005e21280178026005e2868017890a005e86d8017892a005e7d680178e32005e80b80178866005e24380178e26005e86b8017a456005e6708017a432005e30b801783ea005e3298017802e00ae00e802b888200ae67a802b889e00ae254802b889600ae8ce802b819200ae036802b88ea00ae346802b81621842004c01700132664004c653001333e4004c01d00131104004c0210013040c004ccf50013113c004c4a90013112c004d19d00130ce4004cf8900133784004d087001326d4004c0790013444c004cd09001307d4004d22b0013265c004cf0f00132654004ccfb00133ef4004c513001300ac004c62300130e84004c8e900130e74004d00f001327bc004c01300131ff4004c7e900132614004cedb001333fc004d0510013091c004c59500130c4c004c31700130c64004c5b7001301c4004c0230013409c004c03100130064004c1eb00130e54004c3f900131434004cd0f00134864004d01f00133e4c004c4870013156c004c72900131214004c50b001311fc004c713001309e4004c1cf00131844004c3d700130a04004c24d00131094004d0db00131774004d0d700134424004c49500134434004c28700130004004c03900130e14004c03d00130aec004c151001304bc004c3c900131854004c239001311d4004c0b7001315bc004c55f001300dc004c68d001320fc004c84300132124004c84b00132134004c56500131004004c59f001312b4004c4070013011c004ccf300131c94004c04b00130b44004c38d00130024026cc0d009b065c026cb87009b12e4026c3631a0d012e5bd804b89b2012e18d804b93e600b2023cd09008f212c023c83f008f1594023c1e903f100f667c803d8a2600f60fa803d870a00f61ce803d9a1200f616b803d807600f647f803d99e600f62dd803d8c6200f60f4803d82da00f60f3803d85ee0f8201cc653007333e401cccfb00730c4c01cc0310073486401ccd0f00730c6401cc3170073007401cccf500730afc01cc20d0073081401cc20b00730a8c01cc4dd0073165c01cc03b007333cc01cc53b0073341c01cc41f00730dac01cc42f007100ee0fa803b819600ee048816c8073266401cc44b0073467401cc44f0073110401cccf500730d4401cd22b0073438c01cc283007300e401dc1070077031c01dc3930077)) (q (ReplayFast.packedGroup 6 0xe68ce80398bd600e667a8039a10e00e67c4803989de00e691580398cc600e600e8039812600e619c8039888200e66848039a22600e6254803987ca00e61108039804600e690c8039872a00e62568039890e00e625980398e2600e604c8039838200e6111803985ba00e62c980398cf600e668a803995fe058201bccf9006f006c01bd00f006f265c01bcf0f006f275401bc1ab006f097c01bc995006f00ac01bcfbd006f23a401bc5b7006f144c01bc021006f165401bc143006f002401bcd11006f04ec01bc563006f3b6c01bc037007347c401cc0090073344401cc00b0073261401cd051007333e401cc03d0073467401cc5eb007333d401cd08700733e2401cc4ef0073266401cc1f5007348ac01ccd0f0073486401cc66300730a4c01cc4ad0073007401cc4b300730ce401cc441007312a401cc09900730dec01cc2ef02c100de01080379bc200de67c8037801200de6888037806e00e655a803987de00e615a80398cc6007201bc1ab006f006c01bc02b006f33cc01bc513006f341c01bc039006f001401b40399a0e00e667c8039801600e600d8039835600e6015803999e600e62898039801200e668880399bc200e601e8039a33a00e601c804787de011e3318036807b19a401ec44b017d00e60058039a10e00e600480399a2200e64c28039a0a200e67c480398bf600e60fd803999f200e600d80398b6e00e67d880399f7a00e61368039a01e00e680d80398b2a00e629f80399e1e00e603880399ef600e67c980399f5a00e638c8039a02e00e623e8039891200e614080399db600e667a80398c4a00e60118039872a00e624380398e2600e62ee8039a1c600e66838039984600e62728039a04200e62408039891600e61eb8039885600e62468039890a00e686d8039892a00e60d58039805600e66798039a3e200e64cc80398a2600e60a18039827600e62b180398bd600e62778039a45600e601b80398cc600e690b8039895a00e62598039813200e61e3803986f600e686480398d1200e60bb82fc806f002401bcd11006f308c01bcde1006f33d401bc1f5006f024c01bc64d006f342401bc38f006f13fc01bc3eb006f172c180402b83ea0ca2010ccf900430024010cd1100433784010c0210057198c015cd0f00570fbc015cb750057308c015cb1100572784015cde100570024015c4cf005705f4015c9d709fd00867c480218bf600860fd802199f200860058021803600862ca80218a7e00863f880219e1e008603880219ef600867c980219f6600861218021885600860ef8021a042008676d80218286008600480219a22008609d80218bd6008667a8021a10e00862778021933200869158021803a0086225802188a200862208021889e00868ce80219a12008688980218952008601180218e5200861b980218e3e008680e80218902008613e8021890a00864ca8021930a00864f0802199f600867de8021a0a200862db8021891600862ad8021a01e00861eb8021891200861ca8021850200862438021a1b600863898021892a0086010802ba43200ae256802b805600de5bb803796e600de8718082805704ec015c14108c500864ca802199f600864f0802193ae008667c8021831200866f0802199ea008600480219a2200865ba8021984600860188021899e00860be802189fe00865888021854a0fba00dc98519fd002e0058cf4802f07d400bc09b002f147400bc399002f01940b3400b8cd6002e00580178482343a005ccf90017002c00bccfb1329005637283ae801f33e4007c81b01f900360fa800d81220aba004c009001b177c006ccff13090026004800d932a003667d800d805200364c2800d8012003667a800d856600364cc800d8ca6003603c800da2260036010800d82060036843800da0a2003667f800d86260036813800d83ea0036289800d8c460036807800d8b6e00366f0800d803600364ca800d9f7a003600c800da03e003623f800d891600361eb800d8b2a003629f800d932e0036787800d80e200361f4800d9f620036136800da0360036236800d89120036140800d884a00361a2800d99ea003630f800d889e0036254800d80120036070800d99e6003600b800d9db60036011800d83d600360c7800d9f5a003638c800da02e0036219800d890e0036389800d8bba0036886800d87be003600a800d9f160036007800d8c220036126800da212003618c800d862e003619c800d873a003612e800d9a120036687800d8892003628c800d81d20036110800d85f2003601c800d9a0e003607b800d8e720036276800d801a00ae1fe802b846e00ae11d802b811e00ae293802b837a00ae15f802b841600ae0cf802b8b0a00ae14f802b878a00ae2c8802b82da00ae1b4802b828e00ae0c4802b843e00ae210832c801b2664006c653001b144c006c009001b341c006c4ed001b0974006c057001b438c006d217001b0084006c319001b0c5c006c1f5001b188c006c39d001b0384006d19d001b187c006c345001b33d4006c351001b48ac006c08d001b0214006c155001b0574006cd13001b0d84006c00d005710bc015c0cf00570ac4015c0dd005714f4015c127005712b4015c2eb00571b342034017802a005e7c580178042005e4ca80179f7a005e67f80179332005e32980178a26005e004801784ba005e9158017802e) (ReplayFast.packedGroup 6 0xc14026c903009b2e14314404b99e6012e0fa804b873a012e190804b859a012e0b2804b812a012e116842c808f2664023d22b008f0024023c4ef008f198c023d217008f12b4023c205008f144c023c1f5008f0a8c023c58d008f134c023c4b3008f47c4023c573008f2e14023c073008f1d1c1d74039801600e66f08039801200e6688803993de26ca00fd0e3003f002c00fc985003f33fc00fccf9003f008400fc595003f414400fc997003f3c3c00fc03d003f33d400fc009003f344400fc01f0073001c01cc99500733ef401cc0391db5010600480419a220106679804186f6010611082ee8073002c01cd0870073261401cd0510073378401cc99700733c3c01cccff0073165401cc5b7007333e401cc03d0073467401cc0090073344401cc5eb007333d401cc001007300dc01cc413136500068718001802600067c480018a7e00060388001885200062728001a03e00062468001890a00067d8800184da000680d800189020006245800187ae0006295800199f20006030800180c600061b380018952000686c800180460006879800183d600061ca8001863a0006000803984e600e62438039850200e63898039a1aa0d3201bc00b006f261401bccff006f16dc01bc595006f414401bc997006f3c3c01bc017006f33e401bc03d006f467401bc01b006f002401bcd11006f17ac01bccf5006f421c01bcf89006f07d401bc0c9006f033401bccf3006f444c01bc221006f0fe401bc9b3006f00bc01bc44d006f094404c402f9a2200be1bd802f8c0e192200fc01f005f26547de4021932a33ea00fd087003f004c00fcf89003f14fc00fc071003f10a400fc43b003f407c00fc48d003f121400fd19d003f17ac00fccf9003f16dc00fc2a3003f3ec400fc36b003f09b400fc523003f406c00fc481003f122c00fc3d7003f0fe400fcf7b003f3e4c00fcfad003f3b6c00fc719003f156c00fd017003f122400fc281003f435400fd0ef003f0f1c00fc713003f121c00fc433003f0edc00fc68b204d005e67c80179a12005e2288017803a005e33180179a1e005e1aa80178136005e28880179bc2005e67a80178012005e688801783ea005e4ca8017984e005e2fa8017932e005e08e80179a0e005e2618017877a005e0dc80178422005e1a080178686005e00f80178116005e10480178c5e005e4c2801799fe005e82880178256005e09780178792005e193801786ce005e00b802184be0086474802184d2008627e802184060086020802185460086269802186c6008602f86f8802f002c00bd087002f3e2400bccf9002f0fe400bc1fb002f002400bcd11002f266400bc451002f007400bc663002f343c00bcde1002f265400bcfbd002f10ec00bcfb1002f09b400bd021002f26cc00bc997002f3c3c00bc595002f14fc00bc071002f3dec00bcf93002f3eb400bc719002f407400bc481002f122c00bc3d7002f17d400bd0e3002f10ac00bc48d002f121400bc523002f33d400bc005002f189400bd22b002f13bc00bd217002f12b400bc355002f00f400bd19d002f17ac00bc413002f403c00bcedb002f156c00bc023002f122400bc395002f0a0400bc487002f435400bc713002f43bc00bc3c7002f12cc00bd1f1002f15d400bc0170745006e0d5801b99f2006e004801b9a22006e00d8021804200be5ba802f984600be010802f904200be67d802f8a2600be414802f99e600be0de802f9bc200be4c2802f99fe00be48e802f860e00be017803781b200de18a8d0680432664010c1f500432084010ccfb0043144c010c4470043097c010c385004320a4010ccf300433784010ccf500430024010cd110043343c010c66300432614010c997004333fc010c3070043142c010c2cd004300ec010c4131365006e67c801b8016006e01e801ba33a006e7c4801b8bf6006e0fd801b8276006e0a1801b8012006e688801b8bd6006e67a801ba10e006e277801b9332006e915801b803600862ca80218a7e00864c28021a0a200864ca802199f600867de80218b6e00860108037887600de7d8803796ea00de5bb803796e600de0b98037885600de13680379a1e00de90c8037a1c600de8f88037a19200de81080378cc600de2568037932e00de2468037803a00de7878037a01e00de242803788a200de0388037a03600de29180379a1200de88980379ef600de24080379f2600de24580379f5a00de1eb80378e3200de80b803788fa00de2448037850200de10d80378e2600de2438037886600de1529026804304ec010c1410043118c010cf89004317ec010c1fb004333e4010c00b0043006c010c5b700431394010c42b00433ec4010c00900433444010cde10043008401bc985006f414401bc595006f14fc01bc143006f04ec01bc563006f06ac01bd087006f097c01bc8e9006f265401bc8e7006f235401bcfbd006f09b401bd021006f123401bc485006f00ac01bc997006f3c3c01bd00f006f01c401bd01b006f3dec01bc481006f3e4c01bc48b006f3eb401bc3d7006f1c6401bd017006f11f401bc489006f0a0401bd0db006f125401bc03700733b6c01cc039008f343c023caad07dd00e60d380398b2a00e629f80399e1e00e6038803999e600e67de8039a3e200e62db8039933200e62898039801200e66888039801600e64c28039a0a200e667c8039807a)))) (q (q (q (ReplayFast.packedGroup 6 0xb3402bc05700b3003c02cc6e500b31c9c35140579bc2015e67c80579a0e015e00480579a22015e33181b2804300f4010cde100430024010c0571a21000e0058003930a000e67f80039bc2000e4cb8003802e000e67c8003807a000e00480039a22000e0108003800601665c48059956a0166019805999e6016601c8057856a015e00f8057803a015e33184fa8073062401cc04f006300140184033806633e200fc6b513dd000e0058003930a000e67f800399f2000e00b80038042000e10580038406000e10280039bc2000e4cb8003807a000e67a80038012000e27780039a22000e4cc800383ea000e9158003803e000e0018039819600e6048803980b600e612d80398072015e3318057800a015e90b8057895a015e0278057932a015e4f7805780aa015e1758057826a015e0c1805780ae01668f88059896601668f180598b1a01660e182ec80af15b402bc57500af15cc02bc38100af0d7c015405581f201566578055995601568f2805589f6015603784b2809f33d4027c05b009f032c027c189009f14d40614039800600e600f8039801600e667c8039802e00e60108039807a00e600e8039867200e600780398072013e02a804f8312013e02780f880ab33d402ac05b00ab032c02ac98500ab33fc02ac99700ab030c02ac4090269013e6f0804f99ea013e004804f89de013e688804f9332013e915804f8826013e361804f995e013e8f8804fa3ca013e259804f895a013e1529216807333e401cccf50073003c01ccde10073032c01cc05b0073002401ccd1100730bac01cc1350073104c4d9400f9bc2003e67a800f8012003e688800f8062003e4d984128007007c001c985000733fc001ccf900070084001c205000733d4001c0090007000c007c039001f003c027c04d009f0624027c043009f0a94018404d801601366f0804d80120136688804d93de26ca007c00b001f33cc007cde1001f005c007c009001f3444007c4ef001f2664007d22b001f198c007d217001f12b4007c007001f003c026c9ef1365011e5368162800f001c023c2f9008f1634135400f9652003e3fe800f8fd2003e4cc800fa456003e004800f89de003e331800fa42e003e256800f804a003e175800f99f2003e679800f9052003e00b800f8036003e6f0800f99ea003e688800f8096003e259800fa3e2003e2b6800f8ae6003e5c2800f84de003e034800f899e003e1bf800f8d82003e500800f808e003e606800f8aca003e007804d93ae0136490804d988a13fa023ccf3008f2f34023c4bd008f03fc023404b99e6012e8f2804ba3c6012e2ab804b8a9e012e22c804b8aee012e360804b837e012e2b484ba808f1bdc26b4039800600e667c8039803e00e60058039802e00e60108039930a00e667f80399bc200e64cb8039807a00e667a8039801200e627780399a2200e64cc8039a45600e607c8039831200e63f480398ffa00e601c8047804a011e3318047a42e011e2cd8047895a011e023804b809a012e8f8804b8966012e025804f89be18ba026ccf9009b198c026c009009b3444368404b930a012e6f0804b932e012e67f804b9332012e915804b8012012e277804ba42e012e256804b99f2012e2cd804b99e6012e414804b8a26012e00b804b9a22012e67a804b8966012e8f2804ba3c6012e317804b88b2012e02583b0808f2664023d22b008f0024023c4ef008f198c023d217008f12b4023c025008f33cc023c829008f144c023cd11008f1104023c73b008f0e84023c60f008f1264023d1f1008f12cc023d1e5008f478c023c62f008f153c023c459008f15dc023c05d008f1b04023c4bb008f1bdc023c4d7008f2804023c077008f0cf4023c393008f08b41ad4039801600e600b803999f200e601e803981f200e60c48039804200e62898039801200e6688803983ea00e601c8047807e011e37283b08073062401cc03100730a9467a4003802e000e67980038442000e67c80039052000e00f80039bc2000e4c2800399fe000e00d80038042000e10780038012000e688800395fe000e57d800385de000e39f80038072000e0c480038ffa000e58880038006011e34080478cee011e33e804781ea011e68a804793ae011e49080479822011e0cc804797be011e0d1884280073784001ccf3000720a4001c22100070024001cd1100070bbc001c73f0007000c023c513008f2614023ccff008f33d4023c1f5008f013c023c663008f011c026c59b009b0c9c026c441009b1794026c3210099013e289804f9bc2013e67a804f8012013e0fa804f8062013e152804f8b36013e01f804f8dca0132023ccf5008f33cc023c829008f0884023c009008f3444023c2ef008f1cfc023c577008f0174023cde1008f000c023c985008f33fc023c20f008f2664023c513008f265c023c4ef008f48ac023c663008f0014023d217008f166c023c135008f12b4023c04d008f011c027c441009f0574027c051009f12cc027d1f1009f15b4027c573009f013c02ac073054501462cd8051801201466888051a3ca01462b18051994e0146481805189f6014643484f2809f07d4027c575009f15cc027c37f009f02ac027c995046d011e67980479052011e2bb804780ba011e2898047808e013e26f804a809b2664026d22b009b0024026c4ef009b485c026c4ad009b3444026c921009b) (ReplayFast.packedGroup 6 0x1752001d00f0007000c007c99519f5000e02b80038042000e001800f9f46003e005800f9bc2003e4cb800f9e1e003e4c2800f99fe003e2ca800fa0a2003e67c800f807a003e8ce800f8012003e688800f8bd6003e67a800fa10e003e0fa800f801e00460098011803a00462208011889e004600a80118022007e0c4801f8296007e4ca801f85f6007e7de801f85be007e13b801f8326007e0008eda802333e4008c00f002333d4008c01300230074008c4410023015c008c00300232614008ccff002300cc008c14f002304bc008c3270023004400fc05b0269004667c8011802e004600180118022007e009801f8066007e5bf801f83ea007e289801f870a007e004801f9a22007e679801f805a007e372801f803e009e0d2802793660ed200accf9002b003c00accf5002b266400ac013002b004400acb85002b47c400acb7f002b000c00ac009002b13bc00acd11002b48ac00ac015004f00cc013c027006f069401bc563006f12cc01bc4ad006f0a9490b4033801e00ce0fa8033930a00ce67f80338a9600b6007802d99ea00b6004802d854a00fa013ccf9004f003c013c013004f0054013ccf5004f0024013c01f004f0a9401f401f80ae007e67c801f8026007e00e801f930a007e67f801f801e007e008801f970a007e1fa801f8006007e0fa801f8042007e4cb801f803e009e0e9828a803f266400fc1f5003f144c00fc623003f04cc00fc12b003f054400fccf5003f0c3c00fc995003f00b400fc37d003f0a4400fc0a90a4100560c4804c80273784009c00900273444009ccf50027004c00ac4131365004e4cc8013a456004e004801389de004e3318013a42e004e2568013804a004e67c80138022004e5c28013a3e2004e5bf80138016004e67a8013801e004e001801383ea004e2898013870a004e02b80138042004e8438013930a004e8288013932e004e787801399fe004e2ca80139f46004e00b8013807a004e8ce80139a22004e2f580138026005600680159db6005600f80158fd200563fe8015802a009e02580278966009e0138033800200ce4ca8fbc804f3b6c013ccf9004f0044013cb7f004f2654013cfbd006d005667f801583ea00562048015882a005600a80278792009e01380338bca151a00fc009003f344400fccf9003f002c00fcde1003f00f400fc017003f000c00fc999003f07d400fc513003f0e1400fc025003f33d400fc997003f004c00fc00d003f33cc00fcedb003f48ac00fc4ef003f198c00fd217003f12b400fc011003f2e1400fd1f1003f2dfc00fc9ef003f011c00fc9b9003f007c019c055006712cc019c2eb0095007e67c801f8016007e4ca801f9f7a007e008801f96fe007e02b801f8042007e001801f9f46007e4c2801f99fe007e2ca801fa0a2007e4cb801f9e1e007e01e801fa33a007e004801f9a22007e2f5801f99ea007e843801f800200da009c99900271144009d113002717fc009c441002748ac009c009002713bc009c6630027485c009c4ad00270094009ccf900270044009cb85002747c4009cb7f0027002c009ccf50027003c009c6250027000c009c1f50027144c009c3850027015c009c0210027438c009d08700272614009d0510027004c00fcf89003f378400fc997003f3c3c00fccff003f165400fc53f003f01c400fc429003f3e8c00fc4e5003f407c00fc48d003f121400fcfb1003f005c00fc03d003f467400fc01b003f344400fc5eb003f3b6c00fc023003f07ac00fcf93003f077c00fd01b003f120400fc48b003f0f5c00fc52b003f007c019c995006727bc019cfbd00671fa4019c7fd0067013c019c39500670c74019c2730067121c019c28100671c4c019c2cf0067181c019c099006712cc019d1e30067012c019c55900670c9c019c2770c29007e4cc801f8bfe007e227801f8882007e915801f8012007e277801f8cc6007e90b801f895a007e012801f8022007e67c801f8016007e007801f8006007e0fa801f8a26007e1c2801f80ae007e010801f9f46007e4c2801f99fe007e2ca801fa0a2007e6f0801f932e007e787801f802e007e01e801fa33a007e688801f8bd6007e67a801fa10e007e4da801f8b5a007e352801f93ae007e490801f932a007e628801f9f7a007e0008054802333e4008c00b0023003c008c01700233784008c00900233444008c0330023004400fc663042900562048015882a143a008c00f002333d4008c513002300f4008cde1002307d4008c01f002300e4008c0110029007e6f0801f99ea007e004801f9a22007e0c4801f803e00ee15284fa8073002401cc2a5007d003e002800e80670024019cd11006700cc01cc2ab007326cc01cc0090073002c01ccd110073378401cc9ef00732c4401cc30b184d00ce0018033930a00ce0fa85488043002c010c985004333fc010cde10043265c010c017004333e4010cb8900432ad4010c03b004300cc010c021007300e467940578016015e6f08057802e015e67c80578012015e688805799ea015e68380579712015e55a80578042015e0c480578076015e0d980118cc6004615280108077265467d4003800600ee4ca8cfa8007002c001ccf90007005c001c0030077341c01dcb8900772ad401dc0210077062401dccf50077014c01dccf30077261401dccff0077265c01dc1f50077144c01dc03b00af)) (q (ReplayFast.packedGroup 6 0x47c400ac8e7002b13bc00ad22b002b485c00ac59b002b12b400ac015003f137c00fc013003f007c010c4b30043083c010c59b004333cc010c73f00430024010cd1100434794010d1e300431164010c0510aed007e004801f9a22007e67c801f8016007e01e801f802e007e000801f8312007e67a801f8006007e12f801f91d2007e4ca801f8306007e0bd801f930a007e67f801f801a007e11a801f99e6007e39f801f81f2007e020801f95fe007e67d801f8b6e007e2ca801fa0a2007e4cc801f83ea007e289801f888e007e7de801fa3e2007e473801fa33a007e2f5801fa10e007e7c4801f84d2007e1fd801f82aa007e0ab801f8152007e787801f8c3a007e04c801f8bca007e259801f86de012a00ac00b002b000c00ac995002b33ec00ac009002b344400ac001002b261400accff002b16dc00ac595002b414400acfbd002b33e400ac8e9002b47c400ac03d002b467400ac5eb002b421c00acf89002b07d400ac2a3002b18bc00ac269002b12cc00ac157002b3c3c04c400f8016003e004800f8002003e0c4800f930a003e001800f932a003e7de800f99f6003e67f800f8b6e003e7c4800f8b2a003e29f800f99ea003e312800f8046003e12b800f813a003e7c9800f9f5a003e38c800f9a0e003e4cc800f8a26003e67c800f91d2003e8f8800f84be003e01e800f89de003e915800f811e003e04f800f89a6003e2c6800f8aba003e1b8800f87da003e115800fa032003e009800f8cc6003e90b800f895a003e259800fa01e003a009c01d00270ce41c44011801200464c2801199fe00462ca80118a7e004676d801199ea004631280118046004612b8011800600464ca801199f600462db80119332004628980119f7a004667c801191d200468f8801184be00467c4801189de00460fa8011a45600461e58011805600468078011811e00462ae80118b1a00467bd80119f2600467d680118e32004680b8011801e00462598011895a00461529216801f438c007cd07001f0dac007c00b001f421c007c009001f3444007c985001f4144007c995001f3ef4007ccfb001f33fc007c5b7001f3e24007c595001f14fc007c257001f10a4007cfb1001f09b4007d01b001f11f4007c489001f0a04007d0d5001f43bc007c019001f4084007c481001f122c007c3d7001f10ac007c48d001f1214007c523001f33e4007c03d001f4674007c5eb001f0f1c007c713001f265c007c487001f3c3c1db400d99f60036289800d83ea0036110800d95be0036679800d8a52003659c800d879e0036015800d9a0e003624c800d84160036101800d89a6003602d800d815a00361af800d804a0036198800d869e1a9a000c00b0003000c000c995000333ec000c017000333e4000c03d000333d4000c001001b341c006c053001b2ad4006c32f001b33cc006c00d001f278415a400199f200064ca800199f60006018800199f2000600480019a22000600580019bc200064cc8001801e00063318001836600068718001a10e00060018001932a00067de80019f1200061fc800183f6000621d80019db6000667a80018c4a00061238001936600064cb80019e1e000603880019ef600067c980019f6600061368001a0420006215800183ea000612f800199f600062898001888e00060128001930a00068288001891a000624280018036000667f8001984e000608e800188d200062ca80018ab600067d680018e32000680e80018902000613c800187ae0006295800189120006140800180460006915800189de000690b8001895a000628b800191d200068f88001802e000601e8001a33a00062f5800193c200068078001872a000624380018e2600060088001922a0006009800195fe000657d800185de000600a8001828a00062b18001859e00062598001a226000600080cc802b002c00ad087002b33e400ac999002b07d400ac003002b097c00ac995002b33ec00ac513002b111c00ac985002b414400accf5002b189400ac247002b002400acd11002b26cc00ac997002b3c3c00ac071002b006c00accff002b309c00acde1002b047400ac469002b165400ac023002b3ef400acf89002b0e5400ac487002b1c4c00ac1b3002b438c00ac3f9002b07ec00ac43b002b3dec00acf93002b3ecc00ac26d002b408400ac42b002b123400ac485002b156c00acfad002b1c6400ad01d002b120400ac279002b0f5c00ac52b002b122400ac281002b109400ad22b002b13bc00ad217002b12b400ac517002b235400ac8e7002b005c00ac03d002b467400ac199002b0b4400ac94d002b1db400ac0ef002b03ac00acd15002b13cc00ac20f002b035400ac399002b0f3c00ac4c5002b444c00ac02f002b21c400ac22f002b18f400ac1ad0175004e00480139a22004e61380138016004e4d9801399f2004e0fa80138006004e12f8013932a004e67d80138a26004e2238013802e004e01e80139bc2004e67a801381f2004e20780138616004e175801398a2004e16880138556004e26380138642004e02e8013826a004e0a78013851e004e14583aa80230024008cd110023145c008cc2700230474008c92100230864008c4f900230664008caed081d003e004800f9a22003e613800f99f2003e4ca800f99f6003e67a800f854a003e289800f8012003e0fa800f807e003e021800f8dca) (ReplayFast.packedGroup 6 0x1e24a8007884a001e86b80078d1a001e915800789de001e90c8007895a001e886800787be001e2588007a346001e0e58007a342001e13f80078e3a001e88180078cce001e2e08007a1f6001e87e8007945a001e2c980079bc2001e0fa80078312001e3f480078ffa001e4f0800787ee001e2dc80078996001e8718007893e001e02e800788d6001e1c980078326001e064800780d6001e0938007806a088a001d0fb000743f4001ca2d0007164c001c00900073444001c9b3000733ec001c51300070074001c339000700f4001cde1000727bc001c25f000723a4001c8e700072354001c389000715e4001c581000747c4001c499000712cc001cb3d00074794001caff0007329c001cca3000714b4001c40100070fdc001c02b0007192c001c943000733cc001c9fd0007044c001c0bd000702e40f140018006000612f8001801600064ca80019332000667d80018a26000600480019a2200060008007930a001e67f8007802a001e7de80078b6e001e00c80078856001e2ca8007a0a2001e67a800782f6001e0c1800799f2001e4748007a3e2001e00b8007807a001e8ce80078bd6001e84380079f12001e277800783ea001e91580079db6001e00680079546001e55a8007955a001e6838007a1c6001e00780078c4a001e00880078046001e14280078852001e7d8800784da001e8108007891a001e24280078026001e3318007a42e001e2568007a01e001e80d80078902001e245800787ae001e2958007932e001e787800783d6001e18e8007872a001e2448007890e001e14080078e26001e21280078bba001e8868007803e001e003802186c2008604b8021813e00860ea8021840a00868688021878e00861548021873200868758021808a00868898021a2120086111802187be008638d8352803f000c00fc9d5003f33e400fc001003f003400fc00f003f002400fc013003f009400fcde1003f261400fccff003f07d400fc25f003f265400fccfb003f144c00fc447003f0c3c00fc203003f09a400fc15f003f052400fc8ff003f0b6400fc921003f0aac00fcc45003f0fac00fc2970ac1005667d801583ea191a003ccf3000f0024003cd11000f0d84003d0d1000f0f1c003d0eb000f12cc003c007002b442400ac563002b0a1c00ac353002b189c00ac6070e35004e67c8013803a004e80780139332004e91580138012004e27780138016004e67a80138006004e12f801399f2004e4748013932a004e67d80138a26004e000801382f6004e0068013956a004e007801383ea004e0aa80139a22004e4c2801399fe004e11d8013840a004e10580138406004e1528013a42e004e2568013a1c6004e68380138306004e1b08013a10e004e82880139f7a004e2db80138032004e7c480139db6004e5518013955a004e3128013850a004e21480139f62004e1368013a042004e2ca80138046004e0ad80139e1e004e0f580139f26004e7d680138e32004e80e80138902004e245801387ae004e86c8013a1e6004e2158013891a004e24280138a46004e2288013a226004e008801399e6004e8f88013802e004e01e8013a33a004e2f58013863a004e1ca80138912004e24380138502004e38980138bba004e1e38013a1a2004e8868013a1d6004e1ef8013a212004e2598013800e004e1a980138ac6004e0d680138c0e04c2007c00b001f0034007cab5001f438c007cd07001f3b6c007c003001f2654007cfbd001f33ec007c009001f3444007c001001f2614007ccff001f16dc007c019001f1654007c53f001f4144007ccf5001f05ec007c183001f2664007c513001f33e4007c8e9001f47c4007c25f001f005c007c03d001f4674007c5eb001f421c007cf89001f13bc007c1f5001f48ac007d027001f0014007c3f9001f26cc007c01d001f265c007c049001f1144007c441001f113c007c155001f3c3c007d00f001f444c007c14d001f12a4007c23b001f01c4007c55b001f407c007c023001f0814007c20b001f080c007c489001f11fc007c729001f0e54007c361001f0a04007c48b001f1844007c487001f4354007c42f001f0f5c007c713001f43bc007c425001f0934007d10d001f4424007c3df001f0d4c007c47b001f0744007c1f705610036005800d800200360c4800d930a003667f800d800600364ca800d99f60036289800d99f20036474800d84be003600b800d807a00360fa800d801e0036683800d801a004e0028013803a004e009801582aa005626980a4801f33ec007c513001f33d4007c1f5001f0cbc007c2b5001f0074007c025001f198c007c411001f1a8c007c5f306410036005800d99ea0036312800d80120036688800d99f2003601e800d802e0036000800d83120036001800d84be0036474800d932a00364c2800d99fe003607c800d9db6003667d800d8b6e00362ca800da0a20036289800d9f7a00368ce800d8bd60036843800d9f120036683800d80220036020800d801e0036807800d932e0036787800d8132003600680158cc600562738012801b002c006c017001b0004006c189001b33e4006c03d001b03e4006c041001b0024006cd11001b33d4006c003001b097c006c8e9001b2654006c183001b05ec006cde1001b2614006ccff001b003400ac235002b2bfc00ac999002b07d400accfb002b144c00ac447002b))) (q (q (ReplayFast.packedGroup 5 0x36683800d801a003e001800f8016003e004800f9a22003e4d9800f99ea003e663800f984e003e4a9800f8c6a003e4ca800f99f6003e000800f83ea003e289800f8dca003e2e5800f87e2003e22a800f97e2003e5fb800f8566003e153800f8de2175a006c007001b0024006cd11001b331c006c003001b309c006c953001b18d4006c995001b33ec006c001001b07d4006c029001b144c006c25d001b13b4006ccf3001b1934006c221001b0034007cc11001f172c007c9b3001f0e7c007c64b001f0464007cbe105a10036001800b8012002e688800b998e002e000800b99ea002e4d980a0800f0004003cd2d19e9000e67a80038542000600480019a220006667800199ea000600080039a1e000e15280039332000e67c80038002000e68780038cc6000e00e800388a2000e88980038016000e8438003930a000e8288003932a000e7de800399f6000e67f80038b6e000e00c8003a01e000e80f80039f12000e4cb80039e1e000e2ca80038a7e000e03880038852000e7d8800384da000e80d80038902000e245800387ae000e220800399ea000e22780038952000e76d80038046000e0f58003863a000e1ca800384e6000e1408003884a000e24380038e26000e2ee8003a21a000e1ef80038856000e2468003890a000e86d8003892a000e86b8003a456000e004800389de000e90c8003895a000e00b8003807a000e8ce80038036000e68880038bd6000e6f08003a04e000e1fc80038e52000e30880038d1a000e1268003a212000e39580038962000e8d180038396000e8d0800384fe000e38e8003a206000e87e8003a1f6000e33380038b26000e51680038b82000e00180078fd2001e3fe800793c2001e003800d87ee003620f864280071534001c00900073444001c9b3000733ec001c5130007198c001c01d00073784001c1f5000727bc001c003001b097c006c4e7001b1344006c0a5001b341c006c02b001b0ad4006c411001b1d141cd400799f2001e00d8007802e001e0058007a10e001e0008007930a001e8288007932e001e7878007932a001e67d800799fe001e2db8007a01e001e2ca80078a7e001e03880079f7a001e7c480079332001e68780078cc6001e00e80078882001e67a8007889e001e25480079db6001e0118007872a001e24380078e26001e813800787f2001e39480078c22001e126800788a2001e88980078012001e68880078bd6001e21480079f62001e1368007a036001e0f58007863a001e13980078502001e2ee8007a212001e3958007807a001e8ce80078032001e80f80078902001e245800787ae001e2158007891a001e2428007a1b6) (ReplayFast.packedGroup 2 0x2619a800a800f2654003ccfb000f0004003c25d000f33d4003c001000f0acc003c003000f002c003c009000f3444003c9b3000f0034003cab5000f001c007ccc7001f309c007c953001f18d4007c995001f33ec007c1f5001f17d4007c4fb001f0fd4007cb83001f144c007c6e5001f1604007c11907e1)) (q (ReplayFast.packedGroup 1 0x16687800585420012003c6630007000c003cd0f000f0004003c2b319e9000e0018007932a001e67d800783ea001e00380099a12002622880098a3a) (ReplayFast.packedGroup 0 0x4cb800199ee000667a80018002000e0018005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20000000220a000000100000020020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000220a000000100000020020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x20000000220a000000100000020020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 125, 152, 181, 183, 189, 193, 225] 0x20000000220a000000100000020020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
