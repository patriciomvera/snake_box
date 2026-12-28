import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x102145) (leaf 0x11b806)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023c460881)) (.fork (leaf 0x14e29451883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f637c6d89b)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb2362)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf5de4258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcf597242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe45c1380)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcb58f240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x105603262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea39452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb956b236)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe35bf37c)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2844e895) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12689c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd159b244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5382f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x103e00260)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1308b0)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d81b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8569236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc8589310)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b3364)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12d8aa)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122894)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1035ff260)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12c828)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c678cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x121812)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10ea1b)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xba56d236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x1e62d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe3dc037e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xca58d240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1478de))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x131832)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x72064)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf4de2258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0xce595242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb6565234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62744d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5588f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb7d68236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf23e2)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b324a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x79072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12d82a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x102dfe3fa)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x104139) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf25dd256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c668cb)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcbd9031e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdfdb836e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11a804)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x20230440841)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb9d6c236)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x10313d) (leaf 0x1be35c678c7)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe3dc024e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc9d8c240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfedf63ea)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x140850))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x151872))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x103e003fe)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe0dba372)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239471865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x107607262)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da394668c5)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xfe5f525e)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12681c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf75e725a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe7dc838e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c8a8)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x130830)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe05b9370)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152874))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x101147) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf15db256)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe45c124e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822c457831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd259d338)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c45782f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744d81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c71867)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf55e3258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xced96242)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8166118205184910a60a083cf035510963b88a510edd108e4c686bf07e90fce47188eb07e626721b6c36d133509fe4cf83a504fd10763d9884b1061105636b86a888031efc0f14089811226521fdc40113450fd64c6883d0a610fce19083b087df07bc1d0870f0eed0fae04084c913350f9e4c884770c4617721f2c7f1031a1fda1f0c2030c92163c2c343df82820da21eec5a70c250ede3fc8a4f0fed0ea633883a0874f1dcc5268776874b21cc43a81e287431e0c3be81ee873b14d44c6439586660e4e21083fc871f211c42689ae86ef108c4ca436390020d8a1bac99f129e1c4c46288aa86db0c743eb8363900a07ba1a8c53913190d364ca8421010e07d21a5c61d146e185a1a4c0f701f207b21a2c949126e10121a1c79d0f42078a18ec99b0fa6064c3eb431b85b20b5c0ed431986320bbe3cd882c85d738a471c426184c23212173c26119050b961308c8085c7098463f42df84c231f2111c22317410b161118b9e8583088c5ce42bf84462e6a15ec223173108be1178b92857708bc5c842b3845e2e3a157c22f17190a8e1178b8a846708cc5ba42a184662dca14fc23316e10a761198b6e853708cc5b6429980162d92125c24b16190a5e1258b0a852b092c584429384962c1a118c23115d508f611e8ada852308f456c424184822b32116c241159508a655e8229045a2aba147c22915550a364c584d8850b261c265428190522954416427f933e255438e88a884e71ecc425882684e3187450d861a84df169430d426d8c3e16542ed426b8ad215ac4d74269933a1bfc45d889084cf1bfc45d873484cb080425e87a90965098e076898e84c331e40008c7a84af2ddc2ce8b78849f01ec03b424395c62b9411bc4c7132508ce5b4820316d508be5c38b89028716a44ca8143133d08ae5bb89df16f1088e5ca820b172d087e5aa8b53164e2764594400b9626002c124824b169e087c57e8b0d163e002c1258231169e087c5a88b35166e2c9c5948b1b1616093c57d421f967e2cf457989cd15e9002e12b826104962c3c1248b0104862bc411e8ae1046e088c115822f0466087c0058e371c6a29c2005c00b14fd087e10f8a8c846708cc54b422f845e2a92115c22b1569088e1118ac4846f08dc569426196462c4a12bc24b049208c459c8b3b164e2ca45898b1f161a2bfc127caeb15c62724572422984522a640f88a9a845308a454e424b9606081c58242498462090c57742318492092c118822d04522afc5608ab9155a2abc5548a9d01be2a6a125c241159d092611e8adc8487090c120823715a1090e11e8ade84832b1c0018ac8847b2b541008ad6846f088c1188ac2844708ac1118ab2845708bc1158aa2845f08cc1178a94846708cc11b8e351c6629ba11bc00b14f908ce10f8a8a8463088c1168ab0844708ac1118aa0845708bc1158a92845f08bc1188e331c6229b2118c00b14f508be10f8a88845b088c1148a9e844708ac1118a90845708ac1168e311c5e29aa116c00b14f108ae10f8a868453088c5478229045638b47158a668457002c53a4229843e2a0a111c223045238bc7168a688453002c53b4223950a087e4c48a8080172614539400980122844005421b8012283c00542158012283400542138012282c0054211801227fc0054007801227cc0054005800a26fc003420b800a26f40034207800a26ec0034003800a26e40034001800226dc0014203800226d40014201800226cc00141f1800226c400141ef9316261c4d541ed931226144d441e3930e262c4d341db930a26244d241d98016260c00441d78016260400441cd801625fc00441cb801625f400441b992f2002a0dbc95d001506a6480800a834f1ccc003419f8e62001a0cac72f000d064e395800683231ca4003418d8e4a001a0c4c723000d060e376800283031b9c001417d8b76001a0bdc5b9000d05e62db800682ef16d400341718b66001a0b2c5b1000d05762d6800682a716ac003415189de001a0a7c4ed000d05362758006829713a4003414989ce001a0a3c4e5000d0516271800682671384003412d89be001a095c4dd000d049e2588002824312bc001411f8956000a08ec4a70005046e2518006822712840034111893e001a085c49d000d042624d8006820f12640034101892e001a072c495000d038e249800681c3119400140df88ba000a065c00708b60012062c00708b2001205fc00708ae001205ec00708aa001205cc00708a60012058c00708a20012055c003089a0002052c0030896000204dc0030892000204cc003088e000204bc003088a000204ac2a10009024e14f800481230a64002408f852e0012046c2910009022e1388000810709ac000407d84d2000203cc153000901d60a7800480e70534002407182920012036c121000101ae04a800480d3024c0024067811e0012032c08d0009018e045800480c301cc000405f80e2000202ec06d000901360338004808f0194002404580c6001201ac035000100ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x19ac4c943919b620e446d945018f1207ba1c1cdb1070636ca27fc4f90ce6113a27ec7d1133507260e489ac89f7184c0ae861689f319dc33d83a089ef308c612867f132507fe0ff89948827104c253899c8807100c4d144f5931e13ce36b854a895f175c4c844a7928e264a24ec98f0a9e1004249c55b03dd11ee38e87fa88c714dc4c64461933a0efc195835286f30de41bd81ec88bf029c05481da88b30d0419f81da88ab0eec1e189ac889b1e4c3cc81ee886f266c3eb8a490fb110064c7854f025a152a1f9c7d313350f06446899c855336c445f8db2841f0f044d040f3825e0d62076c2a90761039e4d083b313f20eb2023c84910a626ba01ec96d0f82209a01dcc23041e309201cc57d0afe26ba013c7c10801009601c803d01da00944d18999086e2682012c0ed134600f401d89910072263401283f3134100964c78047004a009c13180e701e510de4c68437107a215439c882a87e710dc21a86bf0b821b6c35441938e7a078a076c9a10072263401d899101da064c01e847b133106064cc81810e7a20a20c9c6bf07e503c66fb8df9093a24e44cd40ed804e0094023819301e2263c07689cb1329064e01e8999007226344d0844d10b6064c01c803b132211344c686bf07e511364d0803d0072113421d8999131a20f422f444d804e00940238039131a00ec4c880e7131e03cc35f85c10db6118a222c817102207ba1f9c5c10dae118a0c9c83d092500f601d8991133200e44c6803d000600a401581f10326268c229845508b22634257899284ff26342ac84450a6d097e5ee8bf2832700e401e802b131a266441e802900762644226846103260fcc2534193804e0094023819304be03c400181f110ae09fa254c7fb14461fd2078c0f1131d097e01d8039007a00a4015825f095113c62e086ae895326644c6883d09e212a44d044f19322108c4cc44cb89962662277c9a106660f3421944ed8fb6266a265c1810e7a20ba263c71d11ee109224dc323098d125e4d0833303070f3c2194181933206040c1876084bf097c4ca445b907a132a1cbc3971359111e4568a4d11610eae4d083ab14020eba219c3ab134104ae09581470aa10b266f082131bc5097e01380290072263401d8991089a064c023803d005600940f88433132226644c6800304be216c16483f304fd0b262248991059216544c942c990b609fc4c889a109da0b2424d8321133a166c4c942c990b609fc4cc89a1091e0b245028447092d097e4c8898f08b603cc12f85c108c513b625f8992888b04ac0a38556859307bc387842505920eaa13fc44509aa09fa22dc98f04a603ca219c03b1322266401c803d08450fce1f989a084ff267c22288f70e3a25541d2827f1166169c2d2845b0ff6051421944eb8652101a274c739105d139e6d88db3119623340f744e5931e138e12d80f289af03cc4c7445d83de1bf43ed4193932a117401d8991133200f401c8003005200ac0f884d708a6268c4c98027004a011c07384e3091e00ac0148999007626440f88003007200f422e84d713420fcc4cf88eb075e23fc471899d075a0cbc4c680110972064c0f187370f7e1c5c37988550e9e1dea271c98f139603b226bc991131a11344c68993095f266441e84bf095d129e4c68999107a264435f85c102ca129a22ec039007a266401d899108b9114e22989a08113022426b898e89c3343c69244df9aee08446bc44c99c06132226ec9fd0809136619483fe899725b439c882a892b125470644c9892a382a249c43b0f6620b217dc2fb13350f8645c88b7135d064e2df85a707c1039e0c980e709ae124c36b44c78822101a258c8af133d12b62568550895f12e422544ad9432154a13ec27d0959125e24b899903de1bfc4ce8321075512b6383899c82cb26442eb81650ba912ae4cf88ab14ca22ba249c85f091e124a22cc98d107a11542304193807600e401e80290056000c0f8819308b226844d18999131a12ac21b883d10a21ce441544ab934626444cc898d08a620f422a8449132612e425f858f0b2a07bc0f186f5092d12a64cc89911346114c4c686bf0b8211242eb8165131a1afc4cc84a78e7214cc3b1814707411296320858688b300ec4c88999007200f42114193807600a401c803d131e022401581f108b226844cc898d032620f44b8845e83272634223819288b300e401e899900762644211443992da20b217dc2f913ea0bea0c9c9991322216422283f3092e263400186bf0b8211242eb8165032610e438781ef028e14ca0c9c14b0325111e41e8998888b267c223871d12aa111422c44a38bae12863108625135d127e6d8837d1b6512766fb84191bf1126e47f83aa89331de450d8776892f26643b08a510ebd125670382151c11117622e898c8927152c4c7447b887620f4233c73908ad1196328864f03c5116e3dd845a88c71aa452186ae88c314c44c6445f8e72107222ec6bf07e9116e3dc81e288b3169c4aa871d03c61ee43f8445790aa20aa22ac6c71325114e47188eb133a0ca41d64451829a05c40f7444f8efe1e044d7444d8d8e264a225c991133211242c7859503c607bc39e86f50ec111264c885d51472174a223c99f11ee1c744aa827f088b1eec3f8443f929a254c4d7443d8e2a1dba1acc35713ea0d621f9c8eb07e628141d64193832607ba21cc7f914ba1fca219c1a703dd)) (q (ReplayFast.packedGroup 6 0x314c14842df8c7a0b7c2908c510a723182290c52118dd18f661d863b984e18de609859f97fe148e5f8851197b60af65e382a382d22ed214dcb59048505a62098169057a0a8c5bd8b57053505a60b48ba688272d04175cb15165508b6554822c852f2a9c116424b85d6092c14b8e1e8497092c71342eb85d6104c14b8e1c8827092c71242c98592377c2098dd485930b246f442e785ce37742098dd285cf0b246f342e585ca146c6ba42e589be3602171c2e30a3635ca171c4df1afd0b0616082e30a32328a171c51f19610b0628e8cbe857f0afc160851919410b0628f8cae857f147465e42b385660afc28c8c9e857f147c65642b38a3a32ea157c2af0566146464e42b38a3e32aa157c51d1971098613082af0a7231a2157c52118ed0a76173829d0a72319a14ec52118e90a4e17282930a723192149c52118e50a4617182910a72318a148c52118e10a3e14782c104822dfc159428f82d22eaa121c243057e0abc14e8b7c848705a45d4422d852614441218291045a0a3c29143398b3e264a197c339133e0cbc435899c8c6b375c1e88dd88247080c0b5813d0245185600087410e2e1bca275c6d70d490c9e10183270252048a03bc201013e021c03b436792da1a921b2c9a3082213aa079c99d06f603ca136c26d132107d64ca836506ce07d2133c00504cd0e561ca89a28c2718b40df8b5516a6159c2b0853d021e2632132c64304c9182e4c9866d144219aa095c12b131d0d661ac899c813b081c04e4405880a268a1fec3fd1345101e20389a286d30da44cf46058cd2264a2fdc667132517d633689928bbb001c37145db8bba264217ac2f51335176600086f28427084c48145d7911e26722eac8ab133d174e459899e8b8b22b44cf4215842a257a2dec8a9133d1106458899e8437086c22040d981b226322ddc531131914ce299898c8b731f644cd45b78faa266a146c089051909d600082748b6b1f5c4cd45b38ed226622d8c76713310d4e1a9899c8b5f080c09142f385e6266a17bc2f713350be617c899a85fb0bf44cd431f84220c7a2d6c20b0b79034e069898c81bb03744c640d781ae263206dc0db131900de0f8803686b70d6c4ce435786ae26721aac35513390dc61b8899e86df0dbc4cf419983322642037c00300dd066e0cd8990833b06744c843b3876626821d6c3ad13410ec61d889a0875f0ebc4d045878406161a0fcc1f9132907ee0fd899483ef07dc4ca41fd83fa26521dac3b5134116ae448899c8b53224c4ce45a38bb226422d0c5d3132116462ed89908b1b17544c8458b912a26722c4c7611331161610d89768b071d944cc4581924e268a004c00912f515e648f89a28aab19944c94551911626722a7c9251345152e49089a281d703ac4c740e981d2263a1ffc3ff134512ce2a8898e88ff080425944438aaa263a1c2c54b131d0dfe2a7898e853f0024221429586fe0e144d640438086266423f899084830a7c14a8b5d16be2d545a9821f0af20a545ae821f16a62d545af8561167e2d0c5968241162515e64c680ff167a2d0c596824116250a5614a85790b020a545898241165e2c54149851104860a441168523051e2a9c4e18aa88b030a545948b2d162609022bccb27165a2c4c120457784a608d22b9cd3d088a34fa2b8c6a7147a1aaa0cbc197132115be15282a703b515ae4c686b9098a0e722b4c82714a620b2296c9a107660ec44b9852c8aa7263c12d805501d110a65eb862717b10cb642a87390eed017619681da808b0174022842881df03bc4c7446983e21cec246846884df187c13745238a462aea078c0f11bf915360788dfa852b0a545a4424384862b9a288c51115ed15263b189988a8734f44038d3e8a831d14414453d8c62071c0f7853b800a07b229ccc5f0db6317229bcc331822306229acceb0f0a33b206ac98d01aa273c069452f8dae1a92296c745104d0f4647c83d1133d14a60a0836e8a0b0e8428281ee8a4f200c3ff89ae8a4b1e7c3d183938726268a1b5c4710ec10b564cc810702261d7a14cc307100e266a124c36b133d08ce0f884688463264c3368a350cd108be3d487a503c508ae67582d519d9088e4158a59104d002e1158525044608bc11e8b850466002c589823116360a6410f8b3080170a6410f8249166a2d340058b668a4b05a45d7422b97862f042928bb104562eca292c23d17020aec16282a182d22eb211ec2a10a4a0a545a6823d04922cda292cb63052a2d1c59e8b3f16c22d544ed8b52852b08f45998b13048308a458b423d845208c458e4229852a1494293823d0482148c114452784862ba2292c51115f1148e55b849115711486635800718d9147e6528005194d147665987451969146e6b688511ad5104e4cc8413133a373c4728dcc882737341078dce81e303c46fc84a71bed03c64ce80f11bf2104c6fb40f181e2268a14bce190436386a125ce210012388a124c2311642092c288824915f908c614b851b048608c228dc51115f5090e571899315ca090c1f5898c82d32e8c0b48ba30b962e920b4c991174a05a44d04519992e1c7c64c451783ea265228ac02703c61d0441345138b361992288caf301122bd2287cb5316aa15ec2ba81ee8a1b339467c8cfb19d633b466f89fb19ad142e4cc873f107a11bc3b04509840e07b2283c999107a266423c873d0ec1141637e87688a07) (q (ReplayFast.packedGroup 6 0xa5a3cfc79f13361e8c4cc469f9ac2357c3f7869f13311fbe3f7898c90d7385c1254863848208f237ec6fd1335218624486e690bf10a45d9485d879a0da20b0c161107d216e46d88d903dd2146187831113591bd637a899c90931224119484796aa03fc5a9484580ae20fa421c19503121fea41fc03f006d2096348882e8e6b163c2c6455f896603941c2455b931a156c23a8735143a14ca2aec55d0abe26ba39ac73513190fce4cd8689098a0fca410ca1f09d9206e012804b006d202e38e88b48ffb23943fe47ff9322238c2cd84488ffb083c4ce47f784f21fda3fcc549032216220b8c55502e218123abc9930d8e1d5a3fbc28904e91fbe42289988acb025418681ec8ac715942b189ae8fdb26840b187db877e0eb23ecc999074207bc37f85b285a70b4c0f647d79322187c2ca826d142e176a3eac61f03dd1dc63f887710ff605140f747d39b561a1c3b287d19b7236ec24f8da11b4d090e20b821a8453264c2fd8a310c09087e114821f04851f2e14b804304591f266658cde8c732f5c31c8bd88f8f36c446d8db2836b2f5c0da8bd88493267c12489f706dd1f166ca8da68f872f5c3188bd8829305440a485b48f7f13b40a583f28f7b021404e47bb8ee6292c3ba47af890a1dca1f7ca1b07dd1eb65eb862d17b11e964cf8da3093e19c46d48db90ec91e8e643827d19111a7e6af869f1ac11e7e643868919111e763fd81450fe11e66611867918491e5e11f823913591e56247898e822b166445e8550821f2d545a9810f022a07b23c9c58703c505de0bb85028f1f1e3c4c745cb8b9626423c7c25901d11e3669a8d488f1735246ab4789879a0ed2145c28b04e91dc638787fb032a1de23b6c3a103de1c3c3bc41098b1a04242c8476b946212ba3b4cd990ecf36a46dc4299853207b23b2c51b05ce125428f82a109920b123b1cc0518311d862a48a450b051c964d083cf0e491d7e24784c68eb7130c3ee47578b2a1552231c98d133211d42a4871b022628742314751897211fa235c46b04651d3e2218a2306fd042e2c4810b0b6511764cd836d06c6130c22e473588ea156c23146fd86c607bc37e85b88e6726840b1873193420efc073472f931e156426984b28e5b266c381894507e51c8e39189a08e57266423c88e30b111ca626a847e8e4f26344208479131a131436385ba8e4b26840b684328e4705b41eb84328e4307bc0cf81910aa110664a4841913351c6e089810b0a651c362aa81490a051c2e3c7878b135d1c264c68559097e0e7236fc99d0d921b7a33fc6b709e1140628086790cfa1c22280c6750cfa19fc33c8501135d1c263c681ee8e0f0f441eb876e8e0b078c37882328deb166446d855083071adc2e086b08233056c0c141178232045c4d646f388de08ca378c5cf0b9a078a377c15f03b51bb647886250c2d1bae200837f02261b22223c447133d1ba62e485c703c51b9e23882328c93266c25e89450c911b96099814d09651b8e4ce89450e06175a324c99b0e061922370c1ef07421c443bc46df933a162c2d486ff0b3207ba142c83510760f82040c99b01020a1236ec86710d2078a36ac6f90bb1141628289988da3266c261860502a216d2366c16d02b6264435b85cb0d5d1b2645d88bd03dd0cae19783210666267449a854a8103020411bc23713190176195805c8937126c4d146c583aa074c0ed46c384f209d2356c13d0b5d1a8e0d681b103d9129e128823b02ae08d220cc4a70832267234fc3131086266a34dc86d10de078a34ac86d0e2a1762348c83f13311a2638289988c93266c41b83f281bb170435b86ac81af263406e89c701ad18f668c8d328c773464696463799e2341a2d3ccc719b514866638ce08a3b148428e459f985230f229ecc291885148e6008c148a33300460d42bd857a2fca0b4c169179d14465db8bce85bf05a45e442af976e2f22148c51105220abc16f8c8e8a23146466442918a220a4431e8c548a23133431d8c3e899b133431b8c2a899b13342cf8c16899b13342918c02899b0af42888bf4857b0a8c15e8bde854705a41518bca849f0804009831b049d05a614d81691771129631681bf0a79104e2e786d70d490bae2e688690406169c2c984a4859325d4266422984521922121c2291686090c2098b5a853708a414d82eb168903c616480f08a730b2429c451b8a3614e2343cdaf1b7d1a066d68dbe8cef36bc6de46719b5a36f2337cd8d1b3d19b66c68d9c8cd7356c17246699a76353a333cd391a9d199669d8d4c8cc734e46a646619a1e349a32fcd111a4919766738cfc8cb333a467e465799d233fa329c2c119a5098662482608ca3312c130464f984230d2326cbfb1819002e0058bea8c97002c5f4464996860a6a114c64904522c62324cb15165d092e708824a858b383c12542bb9c223852150ce0f1c2908f611e8bd2851f08f45e8400b847a002c5ea4241851e2eea11ec64905420b1415d8241047a2e0a324c28f177d15361478bbc8497384c12544959c0a1252078cdf501e114e66f980f08a3f37bc2a642c99b960b2228dcdc905910b9e6e282e685cb35a417242e39ace0b8a26fcd6509be146c6b844df89be35f2160cc9505810afe64982be85673244159451d991a0aba28cc2df0a3a147c64585191935147e28f8ca88a3b147465b426198b6098214ecc5905390a4e62b82928a43) (ReplayFast.packedGroup 6 0x36ca4a6c99d0b361c0c2b6c55114c20f02088c11103dd159e2b3856d03dd0f7e4cf842107bd252e39f846a8f130ccc3c445d782ce1ee22d4c99d0bae291c2d446478c8e264a4a4c1b3035e26b225dc4bb08fd21de5d9851113222f845f181b510c32f1415748459322187c2cb85908e031c042db479f86c607bc38987fa8e6b1ecc42788268c9f193c6088c1c828f14cc0a385ba8e431aa44b9466d967a2c4c10f4635907e26440f8803703c6010c39a420f841e267228ec51d0c690b96172863485670b94336429385260aca147c28f17c91a2611e8be68c6b1a2431a42c18d12366a15fc2bf0f3e0b0466a46cf857e3342365c2bf199d109e2138994848f1b2c4c986cf048e2632365c9910d96264a08dc993133a26442cd88e70e1a1644281811b02f21c822c3c0b90b0d1ef601087bc81b7263407c88f301b5111e223899e8da321dc4ce41358da2264a092c12502691fde36b86ae8b87170c430449d817212723dcc0a110890c9619287f6823304644d046958f721a52493c643097a11fa294c99f084214a2127c00d049d23ee02a89268e531ed4394438988e223ea1c1cdb11b660e0c1c4437d87360df20b0c0a902c11d863b08998899f190c26784b708fd144612b851081df263c04280ee928f10844ca493d932211e422488e30ffa267402e80e69277268c21a83fe927311d42d8493788b209d2499c70313310b8e6ab82e28b0f161c4ce493180b200da2c3c6c90b32175a128c5930b0d07fe4ca8251027a07fa497c6230c31083e1aa835b0262083c2c642ef90720bba496c0ad015e076a494c51d0cd9249e0508159107d2496154899e92470a8c15e825f036a2f12186c30d0a86266a468c98f01de271426b48899a8a137e4448d5509bd21d64688db28a8324342a047d58c461f52186cd3d061a34fa081c021003e2d545a9810f020626342b0898e90d726746c78d951b561a1c28d849510d6132428f887505cd24863db884b0ad11e2e69a878b05c5247e29a8998923b33ac4fd8cec92371edc41341938e7e064a48cc8550ee7123c3b94917931e21541c244198832264a48ac99f06f604ec12440d981b22632489cc19185921ce4c8847910e520864c68b291041244617387698d121da2487cdb905cd243641b8998921300ec10289ac8f7b0d243de408f86d2023c1b749078f621ed40f140fb81f603f414a8348920b1ecc4278568895b12b44c7490390b21ecc2b44901815e00da47fc1db08be00da1c4c389135923ee2e18468872f263441e84790a650e466d88db307220e5a47ccc230cf230922cec83d133107060e081c5135904c6098859d132123ce04f80a103b50df61be8399133e07b446588aa91d73524472cdb91aae36a417188e18d1236622c2c6bb11c2161246dc13f0491130626081ee91b3267c1e78368917f267c1e7836e87170e2c45f899e918b266c13d82f681d703a44e780ea918302243f848b58d6e15523eec7e50fb922ce42587f08df712ec37d81e284fb09f44cc42f793360bf44e382f6916308444d748af8d2220a22e2c99f0ba628dc2e248ad8d72264a1f5c6b9098a16ea11bc3eb046d216e42d800303d922ae00181ee91531c642ec451584e6212c3a18514914f212c26341f9932a07f44e581f8913b1cf436a489b8c8a1adc2b8447b909611ea44cc691106e0bd244ac97313321ecc4258568912717042c846bd931a11e4211455990ca2554495435d932204c40cd43398d6e1af40cc4135826a057c2d741d1825e0dec1ae413182620ce44ce419599ae33d467b85351986169a085c5b3021606540f741c783a226520dfcbd717b206fc0e381ec8927156424948918e7220f4415488f891e0dfa446c0fb01fa26b2445c6d7030513664d1841109b10c4e189882f0e722662410c21f0536211c59e47d38b92122c37347a590aa209a3b2c8f10f021eea2dbc99b104216da34fc96d0ae10a5e34f82970fa51a7e4ce82971b561a1c43a87648cd70a5c3d2454d852e1d9228ec69f0cd5137e34f84de84af095c2a642918f3e1472116c2570f3e08b41488ce085671e7c15944cd84ae08b42668c42857f1e7c15f46538f3e194a147c257051d090612b824082d308b412b8168847b095c11e42df845a095c16f466f845a095c2668c3c857b095c11682bc8547095c11682a28537095c116829a843f095c116821e8c9b002c326451b852e146a078c29701e114e614b853885cf0a5c17346358c6a19ba336c6350cd90b8e34f82e285cb1a7c6ae82e4911318d46c446898c6a362a13ec68904fa266a443c13f0b5d05ce0b9817503b5220e29b8bfd180912764c780bd0906127233cc67d0cf207ba440c99f03de1b2438884b081b3036c4e080d890fb26442ed8a33095d21ee4d083d702de10ca43cc48f11ee1dba1f5c3eb132515865aa856116a5111e3648865088d21de43286c90b5121d66dc8dbb0552368c6d3446d932211b4439c6c70b1921c66d8885b1b6521be1168257054610a412f4833909620ca436c73f106e20a2431ccdf1982332a3f7c4950a3e132443547cb8e6e1cec0f1438d917e0e344cf464b8d6e264a005c2570c961f2c5e287a310c6002a3e5c28f00151e8e0da8bb08c6b26846c1832f1b09095e5bb863516ee2de43d1825713251e8e09889908c6b267419c8b78852f18d44d0422d933208b43e5898d08fa)))) (q (q (ReplayFast.packedGroup 6 0x139c1cd83990a1127ae00285668413308c612820913d51586593898d176626444c78b3d0ac221ba27cc15509f103a612d80e88f1f21643c74a3381120992440c0cb017a031444045bb982230b44b785bb11f128c66088bb3132230b44b787990a1e21ba2cfc2910b3e28be6118c2511f20834104853a945b0b046d44a25941e167a491cb271766289412f8005124516ee3e1825e873b0e742dd419593c224740ca4a2b99be287a286c6cb0a1919b6336829b0f722c9a309c25f10de184c5eb4a29988a0a72513cbe113b52896593898d1766264412f886f0f5a143a511c4a517b1287e67a89e0943b0b4418f4a1b917222dc4c786d7091e0dfc2008a1984d61b2250bc2af04bd284e4fd8db291d733e433189d9125234843388d3511d5284612f8c06941f097c2914a0d999a337a505ccf513c23472503c6c9096128165eb8bd9037e081c24948eb91d61532501cd951a622222500cc41052527fe12f8c0718311d9e33888e10ece15324fdc399073607b24dec4750a9113e60e989bc875313e41d4494b8902252a493c6b7132518de26a89268a5f1b5c2978a3f0d51130e2d386368293264c2618149045103ae075898e8e171c2c3bc4513932625142894757984626fc61240098db2002209ac9930d8e1d5c09a81ee939f33ac3858cec86af0d6c1ab8419139d27de4a789ae93eb106431844739322188c23984ae93e7191c0e786a693cf2f144f349ed90aa20ba1cec1070739279e16f89e68e5b131439649eb937e07b24f3c25f10be21ba318c70106d9124e316863103dd110e249849d0906288c22149e3984630b24eac20703dd009601289d4938f230c46489ae938b11bc2dd49bb89161bca28fc79b109620ba264c51f0991102e4d1840b083610124d9c84f105d248e4dd89b28a1b27144e3850c8d0f271c343486f93762c4c491486b938e21aa14bc9c7052d1a264dd8b1310dd19ae4e3866a8a9b271c2a64637938a18da116c9bb16261a2411644cd962626ec2664661938a1982270c9c509c105a6589816885bf2c4c16f466f962626ec33742bd962626ec15e42a396260a8a10fcb13043d097e4dd825e8c9b26ec326400b9376002c5fd8c0e892b271c24a44c9938e13224f0c9c51a15277e4dd8bf893b726ec5fb49d9938a3432396c8410e59275e42b848b0edd182e118860a89ff1c742e943a989fe0ea422749d5809200da3f3c9a3080e27bc1ff4451863a114225dc7e70975274e4cf85a5117a11024e8c647039e15c2445c1290b5d182e302860b0832222a4e7c1310aa91fbe4e385390fdd273649d867e800f001c4d6453d8a7a0a4a4e5c85512c5223e4c78855111d170e38185c29393247466b49c7938e267c6ff895b1c01271e6ff84271c01271668087b71a0514de60f8536938712fc228817c86a31bc436b86b082fb0e7450a835082ef05f40bb49bf841a2652228c55508a218124dec1290d5926ee5f6864717dd220e6088c1d110514ae1bf852b046526066a28980937323846d449b78e821d0c0f146ef82ce1bba4dac59f0521067e41e873f105506260c4819f0b8926ce5898429132206fc08189229363308c1048c24935708345fe8c25180a244a0d3c25302c608ec0518435046906360c681a70b8912a64cf87130b8a069c25449a99626263c59f88470545269e3fa8a5b0fe520864b383ae8bb3078c48385d885372c4c14d8820934b301c60c896e932f123c42b877a93171b2c67144fd9336210426284fc9313104419484d913de101a488c7b709b1136e171891085930b2426d493b8c82190c0f1429b8536087c2b08b3e8df7268419484350e65170e4cd883709d9071e0e3893a8b6f1cfc2e14437933616dc37d84368e8f1d1c3a485ba888312c4527844092f3263407c8978930f1ae42b849858c8a15c24c1c293185a31024c0c4df1b290bf6094835280d70bd403582fc864f04fc19342938d120a4a148c68905210a76344829c8ca31a2432842618d1209824bfc73913311a1e6d0899f058236a414b86871b2a15346c882a91b7125f6206840f129125ee207821a92f3263402080d68ed31734275476193420ccc1d8465f93420c84030c3bf0761017e02f80610a2d0dce0a083728a1b332c672850d0cae343432f8d210cc634d44948d490ce20b8c3b4854c8af3268c4b687b30af114164cc83a10a0a11dc3b0432f865e26824bbc4890de524be243892e86ef0ddc21085d48cf319e44c949758b4a18a430d463f97ae18fc5ec49718f32264a27dc48f0dae13ea3c8cceb0f2233b24b7cc2f17fa148a1c5c38d071525a63a1848d0edd259e3fe89988b7b267c2de8a610ba9258e41b8739105d0d866d083611b450df6427895e85a736c46d988cd06f908ae6758ced04560b4a4b0c9a10f122794277495f83c61cfc417495d8bb6285c2c8488b86a604c609889928d8320dc27446b58d6a1b044d7485b890e188c30b451592da026404b851486db0db44cd438f8c4218941c7480192da1914445438b8716216a038c99f10ba0f34038837080eb01d41ad44c189aa0e12232c96d08ca15621b6c4c106d91c064cd88010e01217642e899e91b3267c0a088d8920b25b448244e9909613a24abc08511a11136675844d19d9254e4cf83db07bd1a266278247189908f6344823d12a22f3211ec23d17c925465eb8bd913d62f121becdb106fa) (q (ReplayFast.packedGroup 6 0xdc64cf837103d92b7e4cf88f70b792b765688a008273267c0f683790271230646084d6887b212c21e4abd9a8e137a3eec9b70f49185612d8956850320f414044bd89221dba013c3a503c6009c30a42658ad2099425e87dc81a315bc55e40cf819e03440cc4adb933a0efc17ec2fd133924ae49a869b12551e4e1eb80608ab324d42ac45938c8a078c34d85930f2515663d9855895b31ff41d844eb8de213aa56bc04101a9149e36986d90a4d05de386817703dd2b1e56389a295ab25cc4b687e6937f26fc00f42438622090a282c9990e721412187c98d00fe0c3c08680d2842f091c32382170d4d2b4e0f186e695a30a6c12b8bcd144e29223d4c2e70f512b3e4c885c10fad24e623c88e30bbd11fe321847e890b263c3648a19090a0dfa337c55d0a650a0e3c18938833730443374197850636c2074c98f010e03a2063c19b1321030e06180c7032d2b3613d86a29597263c59f884705bd1fbe4d08321079e0eca115ccc104551ea629c87ef099225cc15046d589a211fa324c99b0f5219222bcc7170da906fe0df842913210f164d189550af106f60de84ae84870f141214ac9907a1edc274487d88ee21f24a6c94d13392b1e21083fa86e30de4143837082cb05940f74a73932a10bc20f8a7280eb01d41a948c39186084a4ecc79b13b12b160508036958713843314ac182b62afe35181aa957b175c0ed4abb8f362aa255cc4bd0a252ade35b859b0b212ad63cd884f152929e620f8317053d18c641c8630921b1d14486882e8feb29e43fa4ab38c46168a088c7f902212ac64b383b4929b25144ce88e312992abe1bf84011431197e0ad865e86d7266439f836a955b06ac555c1310c4e25723adc79b0eb501860ad80609553213c2b44aa78e7a24ea552c98d098a1af2551c19302152a864cc879b13b116e622e83630b712a260b78a889537259c1d8431f932a096c54d40fd81fa0c7a45fcdc105cd04e609c88be90eb21d46d8472b9332064c3954a9f89aa1fc250cc8b71172286254ec94507812a6e4ca84211533050428b437388420dca54bc6b712761a9a54ac8371527064c4174a91980a244c5004a8f8a2210a45134957931e03dc4ab48e791ce0ed2546c99f02720dec1244a8b87ae21ec5448432949b29346d84a8982d6076a543c6450d6e1a9a077c98f01ee03ba542c2270d4d2a0e35c86a6950330b414e422d845a287a53fc04114fb03e40374a598d96296253dc6b916510f461e889a094af263459489a889fb295c27e493399f2198248bc5351985162610f8b3f08ad130e4998588889b0ca4398422b99ae14d426142078456081c22647958e722662309c795122d0aee4c78b3d0c25092e15d824a94f302240754a7793b2266253ac8390a3d29ce323864507f925ee4bd89928eeb0e843ba432783a60c9a3afc8570ebd29c638e885710f129be608829294db1b5c37884c08f7f1ae411846f3891a1bca276c7bf021613b2221c0b9088529ae1d086e1090a0e9a0abc0a302ad29a63678ce285ab0b54240407783aa01da3bac4870ee925ee26286b902e12016122897a8eb720143ad476d87421db424387ba94cf05e40f74a6585d6078a531c3e1135e23742d547938de21e4a530c6dd113a078a01ccb5500722d4a285c9670a151d9e49487668783078c36e85930781119628a846489ff1c7442582eb12d2078a162c99f12aa13fa150c2a105891a7e32286b90d3d278e2d285d48c57263c4cf89d3109e1104221872f0d9116ee2dd89e28acf2d542b38b528c5318a431589ae87d72634420846f07d51fde10f829b167e2ca412cc6b90fed055e11d815704b1297e10f82ae94b3338c52accf913b52946694863a949f2d5408b8b528f23287c4f087910b4e23e44da4a4591920852511ccc112dd2886378852e93b3212c4b149ab9a6e35220e1cbd703862f624b7c5210a6a287a1a6c1d5069916e651085b8869b265412d834c8b7730444ca85bb135625ba1b6c0bf01620db24ddca2317ad0e2e6d8838b1b65124e5eb849317b116b62cc85ac8ca31cec4dd42bf8ca20afa130c261057d194e3288652892b098432942bb892a0aea150c495054119864ec866093bf276469149db93b23482147c28f13bd08f611e89de853b311c14e49c597c6276a09ac31d026911963d98464841f27741074989948a268a0a4c149133525de4e2898c834f073c0d347bd9312268a3c4c5cf12ed161e3c489a089f302fc2c3401f803e1ef2198c33109f11cb6396899a82fb05f44c647d38e7e1bca220c441133d0cde39d87d2824b0cdc0924291808203e40d8804f00dd06760ce829093d7263c42b848f132e13ec20083a092eb1b4c4ba448189060dfa235c48108d5271e5aa8b5313d6043a141c9c71b6509d614182748cdf19bc1484a13942636c2526c8c31b65256628b806503f900264ac8008949730b429e4a4998222692266cd291a61110e4c780bd08850a4e266829287d70fac4c64a4588220c6c3f34a438f06121c3bd417b82f617523b3c2e31b42267c4ce8d8f05521d9a520c25f0a3127064258968833b2ff4337419b833a27040cd487790ee276a4f0ccf713c119ae470866a94730e8448c49ab84be00144d581be820b2d540828b528c27097c3098bd893bb26741ad89dd06a9096612c8234944b01fc0f646139766184c4c84509944a0a421cdcdb11b66) (ReplayFast.packedGroup 6 0x17c4d08333133e0444175899c80bf28dc4d0814306820cfc22f86b9125a263c3848333133e04444ce805f0e3a267a02fc05f10021b2202fc341067e24b44c7884f06660cbc10e85d3084e017c22c81f1120e078c3a0882e90031b5c221451797fa29ba032c51703fa019435147ed92ce1b7c4cc474f8e9e263a394c4d50ea119464d086510666268c4b687b3065519464d08033065e267c32880ad08b20f12328c111133216764c7884f133e1d144ce883d136620ac35082eb0ca2241a088c1110b3a268c19489a08dab2b9469f459d8daa029c056898d131e25b43d9884f0b3a20b236ac1110daa1ecc4b68aa913311b564c780af00ba26822cac9b1138d119e4d8853b11f10446088899882fb12fc0be445787a20eca136c9910dd2088e471859b10e5044622b811100661d1411382250442088c11382210146263423389a08447263c482884f1346268411186a10d16163c4cd84d906361d7c37d80e709b21edc26e89930ffa080c213898f04da1fc22c6c7550ea616322c7c8370f3620ba111c91b044613644cd4457844e08844d08457131e028c4c68467907a276442584e91336116c4884457920a267c0888745044e08841cb839313290e5e42789a30f6e20bc41b899b09ba10844ca41bb837626b20c0c9910b8e2bca088c227044a26641d586d513360884088898d014606044b686a10d26268c26e8b01133e263c42783d113421ce438e89eb091e1c1a0c0c111131a028c4c782270fda26444c9899913421b544cd822108ae294c40084d9109e246a088c993044a089c4cc87ed15da268436a899b044220f408880a3131e119c41e896d0d3a1a8426c8af30f6e26cc0c9816589721ca2088c999107a264423c86b7072e1af40a384b902221cf40c087f908c61a840b24111933220f44c884790d6e2a2c37485950b1e12bc0c9811088af1ce422b46d5844e272c4cc87ed13222a944c9453d88f21632124c68917fa148c14d86d51492264c29e82490eae23e400281be9397028c4c789990f36272a58dc3d113c92ae64718550870f264435b87fe8703264c35b8ab881f703ec1c0838711192c664c786d70c251f2e0f187cb0b852c5e5ec8bd7184630943ab867d0949172e4f285cb0865291e523854886ff1c7c196411388020dfc08981ee86df166c545413b82760dba58ac3c5133d2c4e195899e8f0f337c50f878719d928ee3ab8b0a8b4328ec2d04b11832620aa587c74108792c364c884790ffd2c2e47c8995000626c40f64ae1812e064c37348098e2620243fd44838906188c1a547f190ae1c743ce87f1074213543e58ae093c723344f14b09934215bc39140b5839e265202bc49100ae229a059c0b501660bd2583c9a3084e10140e7899493ab26842b784328863268c20f89a30862073c20246398c7227540df423f839e265210dc23f04352c160f187150bb12c0e2b9800305312be64b383d10765091612289a295e3069c4c74a8f92ce039a34dc9070de50e961d283c4848b1a6c49a824481e703cc547490b8832242c20345b1948e16c23f7c3bf0fdd01160d8804f01f20104022806e95c7212c3bc488b83b601744454461933a09e423047af8f061eba261c999106e130a48ac9a308220c8c5634791933e108419189148ecf363c69b866915de1d9a2a6cd1d1a6e19a4494867115e215323c3ca1f0f221e1c6754add89be29465288d468dcf17243734ad3942a12fc1d04ad1933a0c8c54740bb965202ec5934a8f933a07b41bc8af890a725ac429889095172644374858c90f72684153887a950b26841e78333076511464cd898d10721ae426284510ad50f7624788f707b929b612d805b035528564cc8a150b65298e4c8812f035a031a4f3c1d303aa15ba4adc29b13cd1a26344886f1321109e213895b133d297606280bf108e159c4c749e983c61224382428f851e2f5c11e824117662ec44f48bd88b73298c4ce43c183262b4a15ec5b913350a4e1e0899c84930a4c0fcc2bd15a101e64cf8995027607e403c8248910f0af456e477581721dd2402ca8b13411f06536898e8c2b18544c747938f2626822bcc8670af11bce4338ae285070a0c4cc465f879e197a030c0611341170e2e786f28b030c444024115822a2672004c8f500110db6062836c8a97170c4cd433d867a074c44344dd934613741fe42459346160452e854a80ef0b6403b4243848a090a3d0c9731509175e15385d68c6f1e8431b4299853234f236aca8f10ed186600e8019037d06960a181a50c31022e3e087508107020c04583688cd726746c8866a899f133c0f14047889e011c1d344b5896a1b52228c39d08a127964d0843313ca0ed2511ca2313312c06210899495ff2a2424b4ae7841615ca4f3c9e715cd2bf64aa87fa95f71ce44cc40698dd22a5a031c06900c607da57cc27b13b90a6669f830d053113ce4c7848909e52bce4c8858f10e5285650a8582837b06c40de493795e6267a2abc6a9147e1a9207fc38501fe155a03dc93703b501de03d807695ef212c4aa871d0f661e7257ac3b512e52bce143895295e336e46d488e105c62bbe2668d4a95732ae44c94aed92ce0eb2575c419126a1f9a574ca27085221da51cc73914712b9e5e28991176210a450b44ef8ade13ba572c80d102a26ba46dc99f0842236a1bec09b012e02641be4ae38df222a2570c8f7132d))) (q (ReplayFast.packedGroup 6 0x28c4c684bb1331041e4d0871f0e3a267c46c84211346111c4cc40e388660ecc4cc874512ce20f41d087d90eee038c2a440a784420894113805f132a039402980af015a028c4c680d313420294088899d014e0f441e7899f15ee263405881130f3a1ed43d884ff1325029e4c6843313321d142c78447014e266c26e814f025a041a089c427160e13741fe841913361edc3184107884e1fca069c9a1058a0f5c09e89d4814f26340be899280e725b439a40538442089c02f899501ca263c0a3884f13420294088899d13321ce4482858f13361374213814b00a627e43914053844a089c088805f01ca08844ca898f028e2664219818d1342089402f82270766259c10e8111133a02940728219044226544c7814713321ce4482884f0b1e266c26e84270296267c05389d5040604f435681310dae014c24884890356241c2f885ff02fe2aa4345859080a7263c4278401070a13544ca86ad026204f410189671346137420f841b084e26644c7884f133a0e143a7808903fe01cc029899d02261bac0c888430aa21edc0a84053820e04c44b38999133a001437f82690b0616cc50a86dd008611c4348899107860eec0bf81170356034c0298a24820f07bc08385830df227a20c6c98d0b3a264a0a8c41907fd052e4cf898f109e1c7414984d3031a1fcc347868502a2052a149c99f0e3a213c53583a10c220cb20a5c14b046106364c784d30966053c3f94147909e1c943a28999120a163c13b899a81cb03944c680a3131e06344d08995014a017c0888227044a08844cc8147072a1ce41cb414793322f144c78dc11342363c4ce899f1b421d7c07389931332263c175848505d60aa44cc828f16520a6c12b8bcd15d2302c441898f0dae2cf46a8898d1bda268c608899509ba109c20d841f028e268c4ca84dd1a52107c20d828f00160a6c12b8bcd15d2302c32788831982194c4cc8ded18221edc3da87b10f36241c1ff86f11a2a2ff42db894b081e30144c88bb30ae630641dd82af0b76293c1be414795520edc350846f028e0a4c38c84ce890b266c3248ab487bb263c42786d714e2184c24787430e8213543e083dd03c511be39f8848876f263c36b846f131e213c20084d301be12b4483814f076d11be4c68d2905520a3c0058b290536095c5e68ae91816193c660865313322cf46a88aa90d420a4c04b85b712962ad44c88bb30ae634541e183bb055e293c15d89a506fb0a74124850c8527263c42781470e261c640f781e309aa157a0a3c84f09162982072c18d132a029402f8111133a089c11282210526028c0728277133627644cc40e5933e0df426e8427133220f44c982eb01ca11bc48384e881cb267c17586b9133220f40a383f50a6612e40c981a90d42121407281ef03121fe44338a8f15f213fa149c293133112a635c8999107a17042cd84790d7a24e40a384b90faa1bfc395437d933627644cc4293931e1b5c221818d132a029402f8111133a089c11282210a4a267c3af80e7151e213c39781ef0a1626744c786d7088614944cf884f0e5e07bc389883d09ba0a4c213837d0952122c36e450b93361e6c29e4293931e1b5c221899d109e1edc3da87b10e5e0ffc4c981ef08321bfc28582928a4b268c13b842113361014292884113e914f6389899b0e020d8c20c8b070ff506364cc853d088e26320c4c99f0e2606340c482668a7b028c482898e8a57014c0d881aa82fb1ae40be40079a7a34fc181800715c912ee41e84e888cb14f44c8443791222662080c1010ef10b1607389a116120f5c2d78a6d026222b40bf893d133102964ca80a5131a028c4c782c5120a2662162c05f044e0884162871d133e09dc4cd89d913310b16110822700be0b1421384dd133627644cc42c580be04441138221133a26644ec899b04ee0bba052c111133a017c11380a508320b1421b844713310b164cf871d117a169447b82ef09562c1a052c0a5086e111c4cc40a580be04441138225058a0292223c84b08b510de110822700be09dc4cd879514e90b164ce899f117a02fc05c895510ca111c162815315f21b42052c0a5133e1c74088899d117a017c1138221134623dc2d289d306ee21a426e89b714ea266a052c99f0e3a04444ce80ab08ca212c05282ef933e169456f40a58f6a025c052805f022226741138221084e13744cd883905de10dc34e84ba89171ed454f42779346108426e427584ee09d202fc05f132512163e9845f83c6064c34d44419a7a0c0c69f43c58fd2171202fc05f13410d462c58a350b5506a64158a5b1051017e02f86451346190c32086990d1e1a741a0833f125a117c4c7898d109e06a44db8827120e122c29542518b36177a0d4c9b7105502a641e8b1080bf017c4c680a9014e26840cfc4590789017e35c89a1078a0d0419f892d131e059402f86a1033e1ec41a8419f8d42263c554899880bf26841e28341067e24b44c7816508be0ccc328832f022226741138225033e017c41e8998833f09440cf85d3131e213c349872f12d625944cf86b9133a207448388230352267c1e88485088106a61d789671332118c23786c90fda14cc2a48441127e06a42ae45d3931e267c4ce85d3133220f41be45d383c61c6444e8998833f26741288165109e1f74483819f13310f1619789a3078a25b43d98b1280bf26841a0833f125a263c0b28333133e) (q (ReplayFast.packedGroup 6 0x2ecc59f821f10ee07a44238689165223ec3a28999107a0334025802b131e015459f821f10ee028403380c500da2ecc59f821f10ee07a44c788470d122ca44c8804b02ce23ec1cf89930d7200341f183f70c8e032406080c300b20bd4098894502ed01b65fe8c05132a073c2728c3704422802033cb3f043e21dc4c8804b0056263c47d839f06662ecc0f488470d122ca400683e307ee0cbc3648059131e264401f88fb0e8a015447b8167014202440a582f700da033c35181a100cd0336141878308ea291a033c06709ad01b64c8806b05ea1a8c066819880b3263c0258999132223ec1cf816706522ecc59f821f10ee07a44238689165200341f183f7065e032406080c305ea264c09886e280572cfc10f8877176626440f48b2710de26345a98b550af6264c02581f105d60cbc49182af178a15d435c89a106661b2402c806d03c612e40ac857f0afa040c323817900560e7c4cc883d10a623dc04886a306ba068c4a18554834726641ae82310aaa0ea449f89af11ba02343ec4179967e087c43b898f176626440f48b2710de26345a98b550af6264c02582eb065e0fb449182af178a15d435c89a106660ca4364805900da05642bf857d0c8e05e447b8967133220f44e987d882f30ebc0d188f7131a07c417581e309721ae43648055132205644cc883d07ea11f4480835d10a6261c11885a912ca0ea449f85b9135e221410981790fb1024600289d303dd0236314821280fb241c25d406d8d92191c47b87170962265430385f9039e1aba02cc3291326012c1978059015626da02cc1f103c6263425c86b913320fd43a3874b0405012e023833f1341012630085e5178a2f6408f400d801a1ce44cc400d801a0ccc4d0400d816a01f40248b3d043e21dc02381e91766263c006827d132230dc500806d131e267c025808d012229c410e8059059e0f5c4d0404b931e2cf410f88770ac226545fe8c05132626440ac832f1766191c6088219183230b4611875713622c2c0ee86a3021e07b4344804b165206ac12c83d10bf226841948881133901b65e282af04be0aec5eb8bd9165201b44c786d700421294427872e80db28140f8899f065e2684194899d0c8e1c4c4c982eb02ca1762024c99f001a01f44c889950d8a01244ca81cf186e28045fe899300fa1b14608800d04fa01b45d989910c8e0014117887703d2301460c85bb185a0abc6118c250f322f141138bb3132223cc4c68b27130e143c437896b12ca23dc38e8b3f0a02265a113c159182226545d98991180a306411085bb185a23e41138a71043a1ee44c68999107a0a0a024c049045e21da024c995039e30dc5008bfd13261b14608899f00da26440f48c051832086411085bb185a308c3ab89b103ba07b402481051766264411782af178a05640d881ab052623cc593886f13422cfc1eb8a708527089c012823f843a29c2117c21f05362cfc5938a710bae2682113cb3f0aa6087c430421d854e2682023c6c51329003603e821d008e0a6c594807d043e2cfc59e8b2710b200344d0421d8d8a265208fcbcd144d00364c881f1001a264c35c806d0c8e0ccc19480d1133e26744cc889110a6259441e811f105d08664ca8c1103be086208fc99310f20bac47b871703c61dcc08f821c808f01b40ff822700da01f44c981ff065e011c4d083330652267c4ce82eb1336076c0f8827d045e266432488a903c5089e4d0807d06660ca44cc899f13262674175898d03b607c442c883d120e20ba056cb3d131e22f445d86c90ace12745948688808f08fc1498047132201b403e899310ee07fc0ed81e907da26844b386ef044e15bc056422780fa264c175804700da07fc0ed81f110b22664483871d044e20ba149c99d0652268211fc99f06662682113c75309310896514823f186d02b64d082eb132200fc0f883af015a2b144c78859176629c448383d7105e2f144cc883d055e2ca415d422183c2304410ccc23122502b61e8885909220b1c38e876e808f2644036807d132621dc0ff81db03d2216413e83e907ee0fe41f6832f0c8e26841998365133e26743778203044222ec45e899310b22ecc4b58965015a25944b588bd116e22e44c982eb03e20a9c4cc88f71436211c023848f167e1a2459486b9142a2b4c10e404792ca25ac4c983a7084a011c1d483a10e2e1acc0f184b7046102b610c88f3131e2cf436b85670d1202b43728b2902561efa110c00907d20fb41fb83f906ca2674199899f10b2266441582850d6627444ca421d875208c210cc991107e124442c82cb11ee1c743b7420386a226720ffc1d5132907a65248a01132a073c61b40238042008c00e899d08222b420f2c1e903ca06aa0c8c133029a12b20c6c24d04aa26b20a8c56d1339053e36b84f0829720e428f4147919e23544d7411799ae14d451541139346073c13b410797ae2f643178633135d039604b89930d7224ec25c85990aa9038e31f863881a72abc4c740af89ba266a056c98f0d92286424040a7811213ca052c4dd07fa266c3d5896280bf1afc4c9893b0b3612e42aa4027807a009a029c05f132a039402980a3131a041c4258221044a089c02f899501ca014c05780ad0146263406989a1014a04444ce80a701c60f3c4cf8221044e017c0728053015e0894088899d014626344ca80ad01a60f4408987b50f6213fc4c9411380a6) (ReplayFast.packedGroup 6 0x4c44b38352825704ac4d1422f87a20f343bc422792e21652110cd150c7a294210ec98f09121b5c3a7410182021dba10cc7390ed906560ca8a1e841b264c2fd85550d760ea20ffc0bb112a0ccc20441d9943e27844e485a683af0c5c1ec829e839b267c1448952839707640eb81cd0396188435a85dc80071114001856483ef264409889270bb507a62d085a283bb0e841d388f7090e1b820d1c9a102b62a120d0cd8f1b2a21ac4b9829683330c1417f89488323263425f86bc80bb017439841798fd60f120bbc9910136025c471847115150566213895509b904ce150843b0495032e065867882570ccc13b40f581f2014407a410f8e7e1e22067c17f14d903265e28429023d030e4418a288177100c50483fa816f12441668424816b04cc14640b38d8a0e4a056c95b0a45015e5738298808f1c7447b8968805f1b5469e401d8e3a22ca00dc6570cb22724671400d93262684006802f167a087c43b81e9131e1b5c2b08bb3132a019c4b889b10eae271c06186891652110a006c02f167a087c43b8bb3132200344c781e90ac2006c00e810f0d122ca430c825f055e2f1436b86b90166056c0568647132a019c0e781d5184630944b88259018219f430080ba805f00345d989910c8e00bc4cf80b5167e087c43b81e9016e06d412f8a57132a304403381cf04b6308c61289b109ee264c5fe8c37130e19d40f0820d180a28044b9896512d630644d0805702b62bec593804711ee033c001804f036203e402088f901d601bc38880c8819f23dc0338c23132a30941068993136207b40618005090e14043dd40c990b21c2a05bc0b5167e087c43b81e9178a02da061c99508ce019a05ac0c3132602d4594829b10ee07fc0f4802f133e00344c88995039e032442780ad0c8e26842b7815b0f2603044cc899d12e615a41758413120d03265e280b6818700bc4cf8afb14e102ee51c8998808f02b443d80c1002a011a05ac02f133e26443238995039e07540e98993018626540e789930d72074c0ea802f133e00344c886470dae096405985d1134202d44f389d507ae2f1405b866d0176076a05ac8550e3a02d2061c1e910ee0a6c3fb8b271342030c05d80d081871c7442b80b4818326841eb89d4817700040b286f0816f264c5d9899110ee0abc0338b1704bd02d624788f7084a2662017c995039e264c0178bb31322191c2e887f710ee07a40338b1704be0abc5e2815b1341015e5d986891462041429d404b85360aba017c99300960a6c59489910c8e26540e786b9016a00bc4b089730ae100be05a804b05362ca44ca86b9043e2cfc017800d176609044c8864710aa266439c87af1342015c3b983cf0efa2f1447c89d1179a019c4b9896b12ca289c1d683a909260efc25f8231133902d60258995005e00344cc821f167e0a6c59486b9016a21543a284210c8e20f44d0845b0b1227b4429897312ca1edc48587730752181428184bf098a0e844cd85990f7a267205ac9e71341012e5d9899110ee07a40258bc5055e097c4c98b1700cd02ce323897313e21aaa056c00f002e011a025c04b132900ae015899881230d1c1a780c6809726841e781cf186e280443b8bfd180a08844c9825b028210840f48991036a097c017800d1766191c03381f7184a25c433e804b0e8a279c4cc8a390122295a025c9930eae26c44b889a1079e073c4c8864702320ec44b9842f08560eec4cc8909130e0f3c12d8bb31322263459489a9008a23ec51c81ed0d8a016c1448315009502464cc83a1134220f44c389730766259c1df8549133a11d43ec404b85a20b3a017c00d176626443238995039e10844c98bfd186e2804017899508420a6c5948995039e087c59f8c3714022ff44c981d303aa0f44006864700921fdc2fe898700ce30144b98c23184a25c410c89d50cfa266447b83a106fe0da2017c87703d2019c602804b18462c5c3ab821903ba097c1578bc50c1e268404883d111ee023c041802f1581024608c89730d4900be01786c480932ecc120887700921fda036c84b1121015e2198973086d012e30085e5178a2f6450b402b874226f43ec40258d96197467184e111d50036006899f06662682006c04b001a0f8c1fb83ed065e2ecc4c886470056009459e821f10ee07a42b086d7007e264c05a884f13420ccc1948167133a01b402b8b3d043e2ecc1e889990ebe0f5c5e282af0576097c5948bd90c56178412c4057875e259c4cc80370ebe015c04882af178a24c40598b5310de2ca405d80b705e9024615d825f16521cbc249406d8e8a08fa02bc99d128a1b5c59e8bb31322259c4cc8703040613e40568567032204ac4378a7b0c0900de4ce86ff1176080a012c9990096009405089a1065226744c6802b03e2191c41e899305d6213c483816515250096015884f0056012c036899113320cbc4d08167004a0fb402b883f131a20f401b847d01821b5c194827f01220f4447788f5075e259c061855b1325030e4c6899d13261b7c35c893f128619ba060c98d0a7e14cc35c8992812300ac4d08329133a2c9c14d8877131a20f419986d704fe02442ad899281230cbc4ca806701220822036c999009608743af802b8056267419489a0805726845d98b3f043e21dc0f4899100562f14157825f13262c5c033c9951822073c5fe8c37152101662dd8a0080572644015898f0096))))) (q (q (q (ReplayFast.packedGroup 6 0x24a214dcbc50899038e0718a0e8467295420981439392337a04fc14302821f5430e4087931e021c02d8349013e138a117c83d136508364c888e308c9024e04a809283f70a6c51389c512a2012a08cc38d023107d65fe83f71822283a093c84b02a904864da81bf141d046626f8b031a8902d651387a3043d020650787a307c5017e19a828910b900564c98015046602d40408865065e26644d0811d024208044d1864900be25cc57f811905ae26444a384b080bf1ce423e4015846602d408e81210102017c4d088a3113e219c1978015024e26640fa896512d607ec39c86b708e208c44b283a915c507ee4c889e503f61ce41d4884b0ef107ee11886b30e720474090884b09a20834164822e83eb266439c80b508f9049e11980b512e6049c42585691331005643289a3134210d411980b5024e04740908081002a022445288a1113e0cbc4ca84210226094c0e7899b03ea07ec4a289e50b962644497847b0452032c1b140b580be228c44f89c10db9020643289a10102266c4ca874500be08cc451889f10ce212c3bc80b512e625944b5812b1326191c4cc83a909fe04742688231041a1acc164c93f089d02d6451805f113e1d1423e89c10db902ce4ca86c5063d02064cc879b0d81017e4ca84b3078226841e6823310ca268c450832f0166264424e812b0c8e074c4f389930b96239c2cd84a90d6e04244f9896b12ca017c4c986b70702144c36e87cd0f9e0daa02fc05f15d624fc3db831b03e21b7430f838f09421344278405f9322264c35b859b00be140c3868555023a020416480b489e320240f7449d93360cbc4328233096602cc4c88999106e1c0c24e40b3934610844d0896113320a9c15289e7016609dc20287b7133610642a587e5121913be35f84f0896712cc36e886912e6173c4cc81930352212c234c48d08d21d5423044e583260aba267c07f01a912ce11989731332049c4258568878326642598233002a15144d083cd10d2219c19784cf12e627942e5899109aa0f02267c4cf046600542a38569024e13bc36e44b3899e08cc00a8547133212cc4b98569024e13bc36e44b39342266415288a3114221a4432832f06fa139436e4015914622844c7801506fa1b7200ac98f099e005425944f79346279c48a44ef88da264a259c97308da264a00ac98f002a2664434832f10ca005c272401590d2263c432832f096600544cc84e583e2025c4d18ab5132a266c36282768967227c45189a1096607c4433832f03b6266404b89a10e7e275c15289e505fa264a267c86910ca0cbc26788a311420df2267c9a1134610d44ca811313362ad44cc42fd9322238c17e420d9096264c39c876d0932166410644b3879a21544b444b1880e264c20c859b116912a655b8990894b0df436e449d9332238c1b586dd0c92264a238c5c10aae11c454b40fd87da220a049c295012603f2245c1f102ce2a5c4c84485934610d4089447191c611c210ac2151026203c0f744718b9e1adc04c84710bd60942236c5cf0a5d017e4c9859b10ce11b402f86dc89031b1c5864233914221a44338485003a12043cd8907136e1bc44cd884b091a11841198865065e265413b897310561d544cc42fd88e20bf2242c865134622844ca899303a6075443388691342227c00e884b0f6a241c4db86f109fe12342b78461046626643738755132225844b981a889031ed400e447d90961ed4413446f91c2137c0d0421990960862233c99908f220f42a4446191ee1c743bd445b879e2b02228cc3713222ec42148241023e0bfa10fc21f144e27144a88a5e889b0bd45e689c501922ecc52f4437886e266a221c3d9142210a45d944378e06251427e872c8187193406142ff87d20fb4327888305fd05a617a8168882733ec4ed440f99f6277a204ccfb0cc1100e67c89de80371b3c00d43ff8d9e33921fdc6cb00350fe63658ce4853b30bc14e43f7985e2802147c28f18110fd61478c0a80170a3c005423d847a30221f6c23d18150fa611e800a87cf1a2428c43e38d12148a1ecc689180d0a6e14d851084af0a6c12b421f843e14421e2c4a913190cb6471832c83f307e428b40b38166268a02ec05d1341017e04b805e874b0e944d143b788a2264a1d6c9b716090e7e27789a0872f07e453741f7825e07da072c44d134102ae05580e482fb05f44c64395928616121c9c955160d0e164f1899e81330264570437f81621dd205bc3d1016d02ee05d89a286fb213c245436f8e6e15e21b4c65f13410d7639d85c2819702e4065435182ca117a130cc370536095c11e82cb15d209821a7c90715510cb62cd86c90e06251444b43178b821f5412843058e7a1ec437942cd8e7220ca130c2cd04c10bf64c886b706dd030e32780c284c3098417e8a2885ff28a413040c38186098217ecc0b11050bd610f825685a31d5c30c863f08cd0b3e11e82cd8016302c32742cb931e2cfc423816883d307a44c842c78e3a2bf2162c97310f62622115c22b13310aee6c8866512521e2c33542af907a06a214fc95d13210a4e22789af11da1de2146c5c10ba21cc44c8428388c20342131c7490eb220ba0e5c6d30395055608087708253098c42c88c0818f26444ce812902aa0bf456680c684ff1bbc09f888a8147263c051825312ad097e4b6827284b3213c417423f93221f542e086b70fae07bc23b83e7095e) (q (ReplayFast.packedGroup 6 0x262c52a8135143e337c665814914ae11ee5d986b70c1a17fc357415780a6129a012c3c1133e1c7429a83451bda06d44ca8d511a2a266c5948257131a0564694848f131e0b2c03b8157144e30dc01283d10c1216f2012cdc1133e1c740ad82a91b420ecc66083bf1b1e11ec66b802505de15ca23dc3b3019e2752233c88d02510f064d0899508420ccc1e0899502561ce412f43c193360f044258962888b1e6c12c410b903e206408544398ffa2a12209c959157d022e4ca84390c1a022c209842113420ccc35c84dd0226191c2ff86ae8873266c4ec8998882700c44cc408b9332276404543f3948207d207bc5d102b603da0ecc1d91a390e965e680b486df237c257417b82ba05ea1afc3d107ae1de2070c7b106dd022e4cc899f0c1a1ae4248883d13420d7c4b982af01c21cf449d86ab00a610d44d183a5120a1ecc045843901121e3a1afc999107a0d7c3da84e886bf267c1af899d133212ec3d88354876f073c02984a6819f04f406785ae86e301dc068435f9332266c1af899486db19144d1435f934200c425d83578f6e1ef20a4cc110291009607e82ff145200921aac48d14c9069619481a4868b19144b68558868724fc10ac67b04290c764c885f1112505165088144837306e44fb430b812a2772181c3430dee0af2018c96d00610b46660898a859b26743818a9c80d701ac07942bb951a0dc214bc26f07b230620a2cc111832051414e422994d208a2138cd3d061634fa137c98305a207d20bacccb02e906ee69e8d3f00ae0c2c18181ba829328440a4423394222902106c307037d0696198898882eb0ffc119414597fa283a09acd150a9903de4c8859b0419027e4d083290fb5018e0828a2e80bb263c04280f709ad00d639b838c80631ecc166402d932a096c54c402986520ccc503899c801f26640ba8993001e174424587b1109615a2007c06312da25cc4ce809f02ea059c0b785d103e2003c0088029005a00c4271805d0069027e4c68ac90f7a2652031c99b0f361b0202ec05d106e26744b9896d132a08b43de405d933a0174348827080bb34544c88bb1048203241f68bc5186e017436d86d70da61a0c59f89951822220c17f8a5f1452054c00d84e10e7226744b9896d0f7a34a468a832908221edc4c78847167e35446e0896b12ca25b44b98d91132210a461b8bb10a6a12ec42588f709d21c745948471148620d466683ff14aa34d4334892900c603e406d812905c2253c25089af089e0a7c46f813106a9018e6f680571a920b8c47082971b2a137c6a2899317fa34c451781a480bb34544c8899d065225cc4b68d511bda37046c88bb1048203241f68c37178a26543de87b711060bfc5148063026a006c27087390976192c47b847b003a1abc137885b028a191c02e848f10ae1db41d08461132e267c38f870f0666108404f885c80bb139c09584711b4233341ff805c84e325b44b9822d0f7a2652116c7b709d108a64318412834b08b468e413582a6012c09a8b290e7a13bc49d8992826b012c09a8a5e82a710a4508814a826b2ca41178b3e80c70564323867f132500d66a88dc1026a34540ba8c3702ce2ec4120899102de03241f68429178a018c594804b142214dc514800b0c9e0afc0a5801b09c200d427c8ded1b46267c27185d11a5226744cc8535186e2ec4120899101920fb42148bc51652012c50885371452127c6c8815307fe3304665415394aa34d433489290ce21ea46dc8da911c20b8c6a48aef1a3a26744cc832902a6330466541539a7e34f44088991102e1f5440a880d0a6a287c5e28cdf19ae0f3451184710dae123c13886ed0c2e23f435a8721053e2ac40a984af08ee11120a5c429186e30440a4cc1903e904d64ec899880c713f44b984f900c626744ca87bd15922662031c17509fa059c4c8899f09c600d40f8814b1336150c689817509fa25ac4b2897302ce264435f84f91bda267c2718bb1048205bc06483ed085230dc5e280350c8e053c2778b3f0da6297c608888305fe28445148c19132607d400d84e11a52018c4a089cf08ce267c6898dc10b0e335c5348a551aa20aea031c99b09c605d40b389910c8e13bc4ca8993098a108436d86bf029e263c41c879b133a0ca42e8836d076e0fcc18e85b5026a08a43ea8527100e11cc24388f112ce06940a48063137d052e4c9899b10721e6c4b9899d065213144ca8421068a0fcc2da88030296266c41c831d12d6259435f899d0db61b4c346846715ea05241af8356829727343a0814a86bf0d7c4ac446792ce25fc4cc844f08cd13f627e899889ff1edc48a44fd9096224227cc167132205d42e8896d150e264a271c175134625b427185d10d4e268c322899289e3264447188450faa21f40f744e382ce264435b899289670cbc1908b1480bb33044cc852112de104c2a640139342004c007815f00b912c64c883bf14c512764d083d713c911c64c6898f108e2ca459f8c37132210a45d88c11033907a64c887d503de11dc0f44465957226721bcc973104d05c634b8826829305241ab817111560de2226c9910d6e2b3a091c00f0d8a048a1aac8c306a90b3641e82cc87fb333429043c18f561e9c1fe410387c6283c08189ba871b1be434a4381908e05a405a8a291502089461b8c1902ae2ec41ec43639b62235c6d943359266050c204431f83f603245d942c98cca) (ReplayFast.packedGroup 6 0xc5450e40cf80920d144d183331332009404583d7132a05dc0ad81a3092e09144f380ce81a710cc4cd807700c2034c3da884b0ad1034e18282eb04421bc40f181930aae252c0d486d30bde183436c86070c1e20d414287050eba1d543ac8213135e06e449f8375022a08540f740b588da0d3a057ca3301d501861eb83310ade018204cc56f06d1022e18288a70e7211f41aa4025932a2664024830505d60d144d1817702b608844b58973004a229c072808b015e213c36b809909ea034c26a81930e0a03a41978179016a0962074c17700920d144d18995013226641758025015e213c27a84d512e62ad44cd81930dae10040ad88a7011612744f381590e3a118417783a0816b098c3ae8202813302bc4cc8049004a229c4ca82eb068a268c0bb80990bae0cfc1a0845906e2080455a899a815f26640248025114e26541758345134605dc4c785d700b6026419f834108b20dc44798201133603a43cd8859152902664cc8049004a229c1eb8973132a0d144d1817702b6091407381d3019d022e4b98333092e10844f380ae809305dc4cc8049132a022c04c89051552268c3d887b50866288204cc1770092265404c8995131e096c024805b133205dc045899f02820f3c4d18645126a1ecc05a845b010a240c0754099933e0f3c0a0815b131e29b40d6825b00b6175c1998953126e073422d80870d8a021406880eb019e0adc3b0408b933e0f3c0ad896d12e6268c3f784970872055c1998745133614a44a287030f3620dc37a84ec8093266439c884b02ee012423e82730116268c4ca899f06660f3c21983df0aae1c7c306860f084901264cc89d913361ce4425853519ae267c1e78da302ee056c1108d5112da25ac4b98025134637b46e087ef0666363c66080990dae265409583b707be2ff43238c370cfe1c7c5d9800d093210941208ccb0c02012411e81170d5e030c24582d102861acc32e8933026a0d8c2274099933e25b44d1833302ee056c4b98497133227644cd83cf131e26540a0812b0842096c0e9808f010623cc362805500ba116a034c09900d110ce21a83b68793332c1e44417909620c21e4c1171a390e0e3748337152d0b361eb815b0a8221b41b48ad9059909160bb89a102b60f5c4ea80771542266a057c97312da2a84057402b907a00aa0c7c837088900964b689a312e60092091c87506c622c41c140c193420f5c0ad849d07660304152818f024505de4cc89910d6e166c1e482450b820a7c31385ef082e264435b859b02ee0c1449d8182882f105c2e089a11542266c4cc8995133e0ccc207898f120a12142974417934619140c1440f933e0ccc0e6814107ae01dc5448a6c8807016c0b782a7158909161e489a11332264435b859b02ee238c425873908fa09142e0831d098e0a7c4cf85f3079e0ccc3b7871f07be2652122c9a30c8a09121e4c9a11332264435b859b02ee238c4b6897313461ffc2e0831d00860a7c31385f30bde100c20782eb060a078c49d89cd0402265436683c913420f5c02d8a6d027a2c242b7833f11fd103e550899b02ae2652201c9a31096276439c84c7133610f44cf89cd066612144ca43c9931e213c2604157934626844cf8333025621ec0ab434d932a05041a6408b8de217fc300843c804b022c01243c388fa1e941dec7b100d10d5e03689d9097625cc1ab899a86230ee41e483b284370ef420b83110435099e388877d04cd0f06005864f17fa0a3a1d5c341024509ae43a836304d60f021caccc11332335c29a8a58871b266441b850481c7038c4da432b9996045a184c9731509090e52b8986844325941ca419f87861602040c2a30101050e2018143081d065643a8363135d061666b8a69007903866668cdf0329032e61280cb184502d64cf89a30a9e0cac213808e807b295448b8174806f10cc41083ab065e00da012c48f004a26344ca81d5131e2684323803d13ce02d44c886b70b362664471831c816b26842eb819f093900f601e89910d6e265401281cf0c8e170430686ae807b335c0128647132a073c1c68b3f1652263412b82cb016a0fb45fe8883044a30dc06181d3131e12440da899919821ce429a83fb131624cc184899b1a2a295442582431096335c0128b3f1652263412b82cb016a0fb44ca8bfd110608944c78cc11316266429a83091a2a29540e78c3701860fec4998739134206d412d84910282068c0708609091a121c1df8d51036206146c78a2f00ae2ecc006866514ae332c4948cdf143e347469b8aef05c600f46f68221136a30445074243933e0d146088149141e332c3c38d1d1aa234dc3348aef1bda267c38e89a102b637043b382e306520efc121898905ca1a1c1d98457007e137c1e483d506be040469487851a6206ec6a2438d88f6295a01ec03d071a164a184c9d9133106ee02b81bb14f908864d0815b1b822a1411583bf0442363c23742f9933625244be86a300fe0c2417c439590760e5223fc4d1096e11fa245c3ed110608921e0cdb11b6621d443888d70ac5055e0e686c4804b00944cc40e1879e056c0d540259342276401289910d6e238c2cd831c804b121c4c6899502ae30dc1e0899f1b82038429a83451bda06d46a88d1513360aa46d08b2904ae0fa40128329067e0d046c7848f131e0b2c03b8371144e116466b83ed03e2193c49d8cc1092a197427080fd1452))) (q (ReplayFast.packedGroup 6 0x1c74425898f1336265406e87390f6e20bc4b98cc11b822cfc17a884706ae2ca404c83ed035e14d4694825b005a368466b8d5108221adc68a807501f2013c04a83bf1762295c08485370ca61974270811100c9025603b82d715122674194841106a614b4098870706be1e143a98291063901d64d089a3004a2674026871d1096263c4cd899500ee037416b8a890e721edc4b98dc1167e211c1ab8b291a5200b46d08d511a2a01d41df8bb1021203a4164407592e625ac4258739105e20ec4cd83130e3a268c012899d13420ca420886b700ea0d6c1a9852d08ae07b44fd813106be02543aa875307520bcc11b85f50c8e1a5c0ac85df024e05742ea412999ae14d459f82f5035e330461b84950cba13845948a57021214dc032411787da06bc29a8d290e3a335c4d18d15133636440f68209041601141d0879d02b203f4033848b0ca606145348ccb04c61e34499811705c6198c68e851d056d04460888393025101966608d91186e28a41ca81b31252052c66581171a3a06f46988d3d039a01920a5c109029503a638e80570f06011206ec999004a266c4d0804d132a26744d18411109603a400080dd008e24ea074c025133626840268995131e26744d1841106522b5439c847d109601dc3f384350d6e03a40f881e503b604c41d541e58e72212c38e81f10b92076c0d483310b1a011206ec9a3004a267419487e7086a2b5406e41e18f46047a0decd91133a34c40e682e3052e26e46ca8681111206b469f82a1102e0684169890e81d30ef4413406585c60b02016c04d131e268c012899d13420ca44cd86b7132a121403b81bd0f6e0b5c01686471332170407488a6805b266454484210282096c1e7884b0e3a1adc39c8045105e1d4c3aa85c1114e17c401681fd092212bc0f2802300c906f64d1899513362684012899d065212140268411122a191c4cc8ad501b903a630686ae81bb229c30680dc819f0684125404d8b820132059c78d09c20b8c33289b90a3a086c162408b83420a82026c99f131e268c012899d1342266c35b899501d2022c2078627037a01344c780850c2a0284059404d9332103c02d808b133e0f3c0a083290842023c12d80cf08b6013414f840302620eac18d41bd9346267c1948411122a2b544f940e9933226844d1898f1336265403b80e905ae2a2469487b71096335c012899d133e0f3c19483df0e3e10842428c37093e368c59f82f5108e354435b8d151b220d5c39c853516520b2c41783ed035e330424a865d09c237040de830d059a198c5d88929021219c429b81ad14520e543c682e3137236e417381a1054225cc12541bd933e0f3c0a0808f04b604e4027849903561d4c3aa81bc81d326644d18025133a2cfc17a8995133e2ff411e898f108e26844cd8329090a2454323841115aa2a0c59480991106089435b87e70f420f3c1ef825b1a521abc38f8d511a2a1ce46e081e10c1e03a20f0c26104c6138459f898f108e02646028647004a26744cf83cf13460ca4294837b028210840478349186e096c24f8da31b2204e40df803b009e2ec426b824303c20fcc6088c23030a0f8c0d989b5125233343388117035a34741258d310342073426d42cd877e0c2441342cb843e02645d88b2902b60efc18482ae8133087c3d18098858b06b46dc82c505410b266088c191b22335c4cc853519820bd410f83ed035e03f4329865d09c2198c494899d142619c40d682a103420b9c6dc89b905c61e341ca8a81145e23dc1bf42c585ce0682160c981052d0aee3c6811705c6347415bca03052f36444ce82030fa20b9c0d082a1052b03c4143c6810436127c6d042659b2a080a131ccd70cba245c1fd425999820f22122c2c10ced086e4708676840723846d541cd9a6e352a0d9cd350ccd06be1f4864e8017002c32741ad9bda146a0d1cded0a7106866f684c8833f25b44d1406b80d6266a0ccc96d058903a64ab80e880530cbc01441798d6e0c5a0bbc15b0fdd0336066899882d30ca42594157812e0bf20a1c42d043504d6215819e80bf017c4cf411587ce04260fd83d881df259c1ac40e981de017442c84bc81a72cfc5d8821f13222ca452b8296819f267c1ed82ba815f0c2c462409982d2289a049c4e10cc9022e4cf833b039902064cc8cc10655012614f810914cd01161d386110ef100ee0ad825b008900964d08177133201241a282eb134626542198025016a266402480250116265418282eb131e096c02d803b0f3620dc4368319015e078a01dc99902ee01241758305068a268c4ca80250116263c01d85d7067e0d0422c83710402266c0f1879b10d900ee069899900920094045898f00b6265412d82eb02ee0d144d183d71b8237b40ad8d510666050421080cf069a29b4217842b035e00ec1988098807700ec1a289a306660c144a287030f3620dc13282cc807700ec32386430826064c14381a906e61a4414a8315012500ee6608433186e2cfc17a83e9131e096c5fe823d0c9e125468a8d8f07ae056c0a0852b14da06b414c81b5130e15c459486b705962ecc513824301fa05240a28ccb02ea0fec01d83f9066a0b2201dccc11996363c4c7825b07ae056c0a0852b14da06b414c81af036634a44238b3f182210cc61b899b1a2a05d45fe8d350102352417188e10342137c6a28d311a3a288c4da803b0412242444688510332) (q (ReplayFast.packedGroup 6 0xcbc0ac8ade816723dc38e837f06ba07740f780b304ce219c36e87e50fbe24ec3a840b391ee1c741bf81dd0d9207bc2e287e304cd028e4cc80a3131900864948d1d0042021417140af860a241c22f893b0e51028e23a84630e3616c204fc481132102564c684b90a6102461118990809f013c6c740878c7a2b72042c4cd0399020e69481b280eb187c2cb85c1127101ce44a80e4800b25cc6c88dc1000a35444c0406b847a06ba034c6ef00310196250836f135d016e5e28b2713222ecc025805a8043267c6d0802080b7283c42f805a80c3038468e405d820a066a02dcb27131a283c3d683e302060314287405584361a041548da2809f127c492404d84ae0c7a022c3f5110500ee51d80e2806734f469f830d060e20440df8a3b0a1100b608a8982804b07840fd40238346022a010c9b9055219c416240179a2a266c4448abd1a7a34fc186863b060e048411540059b2200b44ce4001800227644cc4001804a267400089a102d20ca41b6400180022644012899d000a005c4d0815b077e0f5c0768021134200044c8815b000a00944ce89990032005c4ca843315521ed43d886f10a5d008603989a2802f26540008991133600944ce8005131e26840ad83bf07ae175c00c80ed002e263c12d805b13320214075890313460cc401040178046005c4d1825e8047001400089911342056c012899d09622654043898f07ae096c02d8ac1027a15bc3c940218822263c03f8615014223cc0d4831b04f2226200bc99d133610444c88021002e031c18d401992e61cc200bc99b133a09ec0574005802e00145388017109600644b687b3104d00660008bb304822cfc10f83ed131e00944ce899b1322005c4d080050e3a212c66b81b51a2a36444d189950866354461b89991a5214d41ab8bfd14ae301444183f3018628a40c28a69003624cc0d98929004625cc00c84988047268c4ce89a1133204d41df815b1b821c746c8831108ae0ecc0d28cc102021de41ea80b7007e332c3c281bb057500666e087850f060a441cd80570f1a0b8c10d81ad049606841738db90406365444482591a61005e39c8998800b00944ce899f000a0c844d04005800a213c4cf8001132200944ce80170f6626841e7815b077e14b200bc9a3000a213c4cf80011322266c012899d002e01040d889a1079e056c1df83090672265429687b713a2245200bc001132200944cd899f1346008c4ce8411000a213c4d083cf02b60efc09a830901e601fc1d881770a5a1d1421787b703521a4403582fb06020be40488529132900164cf8025133a001419089a0800b267c00289a10f66212c1e780011322056c012899d077e14b2002c9991346267c00089911342056c012899d077e266c1e7884b0046263c39c83b1132a0504210803b010604e4166804f09fd00064cc80010f6625b4425856880032664000884f1342268c0028973086a15a43da87b1070500164ca89a1000a000442789a3004a267419486b713361ef43db82d905ae2aa4060880512ca25ac0cc80170e8a279c1d5882f04ee04c441a85c1053e12842f785f10be617a420083750fa9001639c8001066e213c4d18025133a2684194899b0822265400287b706f20064323893b04ee1c5443c899e80330004012899d1336268c4d083290e72265435b8a71029e12144cf400593461f9c56a8435078500064cc898f0032016c4d089a3004a2674194899b08221adc4ca807704b6005c0008085014603ac42c85690f6e1ed43d887e70dd201a43068720800300cc012899d13361adc4d189a1131e00644ca8077002e0f5c0268329082201543208643032600043db82d70b820184022862714da04dc09e8417063615bc47988351076100c40d8a9b1096010c0f680090892001413d84a10caa196c11f820f129e204c522400180aa190c3238033004a26744cd86b7134626844c78019132a01dc00b804d065210443f38a73038e02ec21584270836170402e800100d21834354405d804a267419480610b82190c320898f04b6016c1eb86b700ba04f455683aa80bb263c2b781db11e62a6c1d881f10c6a0ee4483871908cd015601989a3131e266c4ca8077134200641eb8025133a0ca435b80550b82018402286270bde29b4357813d086a2c2202ac025133a266c35b89a31342263c00c899500ee005c19484110fce10d42b8404585ae01dc1eb829f02620eac18d856f1536100c02184ae806726842e886b702b600944cd899d1346263c4ca8077151209e4194841102de05ac4c483a306a604c414f8019000205b400b80330c8617c403440338bde1b3200bc25b00b60f5c194819900c2005c0b5813d075606ac2e08aaa805b080c3e882e703420a541254019933226844c7899501ba212c3db802d1b42013459f8025133a35446c883570e722ca40198757104e0c3400c8cc105ea211c04c83ed035e14d439c8d2910961c7466b89a31a2a25cc6e08883008a304432983810f0619741ca839b016500ce42580dd0e7200cc48d404f931e096c0e986c511e6015402e4033967e0bd44c78847132a2684012899d06ae2ca404c83ed01ba1edc42587391346266c03b82d7151234a4189825b005a3684026871d065235442088d1512e63704660806505c20b6c13d8d3d022e03e4027811102522ec40d2809f00660362032c9a1134600944ce8329009a) (ReplayFast.packedGroup 6 0x26544cd899d028610ec68a896d13461ef42088329039e1edc16b82d9022610c426e840b02e6267c6d0842701ce0ee402989650d261a744b5801d133a268c37d899900021134194828d00a6073c205843101ce0ee45278bb10482264406482cf07da259c2148d291b2233046a88bc5109e120c2b98c111106194c044884f1322266441e847903020594265895e81132ca4025814513fe0fec561808904a615dc5fe82390f2e283c18a80cd132226746d88db3149a044408b88c90ac6038a066c0cd0f1a05d45258c2301ea28ba044c99108522ec44ce89a3065236446608999167a07e40ba878d019a36c46d98a4d022223242698563095900764c78253111a2344044801c81eb07ac07a4129888209c40c6412185c61e34042803301d1046648f8a0a822f065c1088390822b2ca41178b3e822326746d88db311960d1c11f410985362f144c88bb10852297c4ff403b9b6236cc1cc88cb0075034614480d081ef2b0c0ba80f6820b34c40e682e305ca22241228a2d016504060d08265016103de3c680cc811724a4171808a809f013c6c8400b804a002a079c3f50015009601283f4818b03141fa408b9372086c04540f1846607d206cc78d010a150c06c4009909a0022023c84b008d03b6191827681d7025456181751a7a34fc186820d029103a61fe81d880c3335c03040cf93721a04055824b034202c405b8db30f8e04643e240b3816202cc067408b816202cc045402384ae008c1f6888318220a8c0608145162e2a0206ccd151415033617182e50ce202ac0668132813334a404c40cd937202c40d0402584ae009402640c585360bd41d240bb9b7603c205bcdbb117d02ce6dc81a2816336e445f40af999a0ffa055cdc10359026e49981b2813310240d9409589c206ca041c9330cc5019e084853680731ccc01c402d80ce00b2032c0651321020605b899e80eb111c1ab400784e2001a035c09b02ad019e011844280bb0afc131405b9452030c1314031920e212c4db882680532f5c5ec81c30391008e04c804c804326344cc802112e601b2010c9a1004226540578095131a264c4cc844706ae23dc38e80bf01721694014835d133a166445e8ac900b62bac4e980ab0db900864d0898d133226542238357015e26344cc8031132600844ca8095088e14d466b81cf186e3304593825717fa01ac24a865d0d72191c4ce807500ba2ecc68a81fb09c2122c4cc83571b46032c323899d1b1e1f1c02e8d15072a020c03380811a3a021415986711b82008c6a888e4815f26344cc84471345028e0db844e812b266404a89d9133502564d089990e72264c04a898d133200840518069159200c44ca89ef01620d944ce86b90c8e02bc05984bf046205340be40af933200c44ca80a3131a264c0348ac913de02c41b2899d012a23dc1998aeb015d02c64c68999088d028e4cc898d088e268a04ac999012a27644cd40958176267c0188995012a27bc4c6802113322b244d080690146126c4ce8333080e10644c986b90c8e1d1441e884b015e033405883ee817726640188995012a267c4f7898d1592268403480a30936264c19984070832267404f89e507a202be4c689930d7200840188647133202c410c40a3931a26642234095931a266422389a280d325cc036405d928a25ea02dc01506662bac2d4403993420efc0b183b307a2086201bc3d1043100ae4cc87390055008601089d9133100864d089930062191c4cc898d01d200844c88479006e25cc2118a830972171c272403781d2008401c803701760ca44cc898d132211e44c986b9133600c441e8191012a1a7c2e0899513ce074c4c481f1001e114c239844a807300844ce8037933226344c8847913261ae441e80c5012a09b2010c98d132603a435c80bb133600c4323869f0ae225cc4ca81d500420ca43de82d700d100860748c3719822c9c12b8031017634544ca8bfd00d612544c689930d72191c2b8897313ce25844cf823d12d6259434f89991b8226746c780af05d62cfc1e280d901462ecc00681fb1996220c51483fb02ea13846088d51004225bc02d815b133a267c4c98999164e26341eb849d006e0ebc19788f903de1fb44da89d3127e0f8c477803880b72ecc59f8b27178a016c02e859e81d302ec01881cf132902ee4cc898d13461ecc4b68280804706b4173802312e6033a010cd15004100c64c680bb134600c44cc40e38ce6072a031c045028a2a0403182de81c309243e181f8818b266447186f90a0d017659f898f0c320172060c109183102ee4cc80c112e602ec4b689a1131a27644cd8ac909b102ee05d898d132603044b98999133a10dc4b689a1132a04ac05b899e817703044b98993133226344b689a1018a02ec56484d880d301a44d040bb8652263441e86b9133613141f587270ad61e6c1ce89910dfa02ec15e83bf029a09f430540c5933a03144cc898d1326267c17580e1012e01f2070c999133e0bac18287ca81b30c144c6883d0d7212fc4bb893b120e12d422f40a3931a266441e847501b2028a062c999133a26344c98437018226844b6897302562652058c98d016203144e140af85d6043c0574037933a03dc1eb803681bb0cf41cf40d9812a064a010c0830041031e4da8b17033900b61f98429162e2ecc01640c19332263403640bb93361904181893a816f23dc38e89d30b4a)))) (q (q (ReplayFast.packedGroup 6 0x1c3408087c7043102665d9800d14be1f24065810301b221d469882e300d902164ec899f133a127c6c8801d00022f141e08c370dae2cfc14d8045145201746d18c11108e26640428ac91aa22ca45658039013225cc4b68bfd015a0fdc66080ca813326644908085933a266c2088d15133e364400e8001178a0f0461b86d7167e0a6c0228a2900ba335c1998421182228f442381ff15aa2ff43238a830ec62ca456580ad07ee08a404a8d51125202144cf841106662b544cc873910961ecc413408581fa0b8c042878d00660182036c02f111201564dc87c50d0202ea029c01d000226640608d15178a0f0461b86d7167e0a6c0228a2900ba34a466b806d16522b2c0878847182200e402c8229012a35444cd85351b462ff466087c902320364698809905c600cc172822b00a60152060c73908fa088436980350f66107406088350eca191428a843f1255015634080e700a904464718d3d1a7e00bc406881711e218943c08213028e0862087c2210e721b643698a3d1322113403588e30d6e166c25485ed0bd6086458787bb1276113c49f870c80472ecc00e8001186e008a084c25d03ad040e6088cd70ec601643e4811880472ff4011410182ea1f243c68a0b05c634c408140fd933e368c24f80fc819f127c067821b1a6202ac444810101c1033e5d9899117fa033a081c8890211024e049878d0205039e055804f01cd04360dc880a81eb0b8c44480f4813326ac17182e50132013c08240f584ca03d2004c96b001104261728a2d01eb091407a4103925203fe17180fd8ce226e407ac0ab01cd03be3e4808a81cb212c3cd882e817702dc05d80e481cf02c4072c1a101c30a844b9824a81af099414380ab0542068405880b71b620d843e240cf94be00b43e4811881331e3417180551a62247c505408b94aa282c04c80850115032e68a81751822266c07589290ce202ac15081a1016204844dc40c7808e1b741d640b39a52363c4ce80851a620b8c02ac0cf137236c402a80b2818312343018592817f267c1bd813a817b1ce44788781123102e60358062813b1bfc2324087982226545e289911762042452f826e80a7021c516401d80a6266c00e809d133102264c884770c461dac0444053803a266402987b3109615a2054c99d132217042b98b0308ee188c0fb84af06f603ba053c8d3071d0226086899080a726844d18995039e00744cc843500a613644904053932a014c6d089a30172007466089991aa200044ce8d8f05520bac05381a7131e2cf46948abb1552213c1a782f5053634543da80a90b6e13cc5948c1101fa2ecc3f08d3f0111029e18282eb0442264403585c10d6e238c483893b00c612a40538569030613c41c785e706e902e64ca899f00a62682053c99100d612a435b893b0bda1ac204ec84b0e7220dc3cd883080472f1401180c681130a6c5fe8763178a03cc32989a100460a740448a4b044e0382015c14913062b2c6118c2501962ca433e802a80a7268c199848480732cfc14d8bc51596030442f89fe80472f1452f80ad14ba040a00ec999004600744b640239336276200ec023003a26844ca8973134602e40e780808047266401189d91335008e4b689a1132a00e44c8801d12e626644d180b9039e069c4cf898f0ebe213c349869d00a60bac05f80d7014e116401180ff00c5008e0008999003a25cc4ca89a10172267c01c89911346069c4c7869d017e2ca411d81cf02c61d7c0298235049a09543498d2901ca363c5e28b3d053603cc06282a91b4204d45d98cc11aa213740ac8a8f01ce106c0f981e7017a0eec22a88831a2a293c094809d0ca6008c4dd80f481ff134c27940a7931e213c100824f014e117a06bc84f047607c401f82a708be035c0b084d5092203fa085c637156903d60fc8088817f0bac0878350813b01fc180809c817b263c4278999106e1c0c3cd82d50f3d02e64d181cf0255027e04f89a0807325b44ca89a1133225cc4d181cf017a26544d180b9133225344cd8973039e007401c89a10256020205ec99f0256266c4ec40b9932a268c0e7801d007226644b980b9133e03b44cd89d8817302fc05c899911c602f44d089a30652073c13b8080817b266c32488370e060cb41b586dc807300e44b6409f879a275201cc995134200744b989991346073c01c80e3133604ac4cf82eb00c601ac2db8af080c7241c23f845e8073266400e88e3022200e46c78973003a26546948001178a0f0460889a3039e26844cc88e30b3610a46608d510256267c6d082a9129a345408980bd0e2609a42b9832f02b203d44c78b3f108e069c14d80c51762027c0848bfd11062ca403183970215044e4cc801d11c607bc23b817882230e344cd410b8ca6022207ac5b7094900e64b9801d134626844cc88e30b360ca401c80f512e600744ca89991342268c1948039039e238c2cd812b09b210444cf87b707261adc175869d03d201ac22f86ff0e260624085887f023a155207ac99b128a20dc3cd80f508ba16fc086c4771565042e1f2810b134d03de389837c81eb26644cd86490a9620dc3818aa281c7251441b87030eb50336035845e803b266400e89d8813b043404e40c9809a045414d408987f603da00ec9a1133626744cc80010876265400e873912da268c3de8329039e1edc08984dd133e109c38e83dd11ee049c0d3844c803b) (q (ReplayFast.packedGroup 6 0x5d417a82ff003626746c88d5100ee1b6c029801f0006004c56189290f1a0b8c4dc8287015603840d080b1003a000400f86d7167e0bd461b829b05fe2f140228a2916522b2c0078847182200e402c801b002e26746c88d511b6236cc466802b00462ff401d403d92da0182009c99d04e211041df81350bae0ca44cc873911ee212c38e8a4300ae014407c8041038201bc15682b505620ec40af86ef063609e403d4003933a0efc2eb84110652266444a89550f6601cc00989030dde15bc141831b04f21b0c4b083b5163604bc4ee82f705160b0c1c280030fe9003e00b899d08220ca46c8801500ee007c00e8c3700022f1436b8b3f0536011451482f505fe021c00d803d12e625b456a82d7001e01f201ecd511b22007400086d7167e0bd461b829b05fe2f140228a29010e006c4cc8a3d0da61b6422689910d6e00f45618929133a01a44c284710056368424f8cc102ea03a4032400f9b42003c095407d803a00045e28999089a3544015807508e101963c68d3101e900f64c88d3d1a7e15cc4068815011211dc4748064805702bc4cc85350e7223dc425871d007a026c52189290ae61e3417189b9050e02ac07081a1016e1f144448d31198203a200bcd291332005c4ec8d14802f007400b8973003e00041758999068a00546a88077186e2f1436b8b3f0536011451482f505fe1b643698847010a175c02484591b4201846c780710002304436b8999005600e403e8b288057007400086d7167e0a6c4cc8bc5186e01644c18a5f162e00ac5d9408585d628f44c8844d0172238c25485eb00bd01f61ae807c80e3006c4cc8221068a0aa439c88f710961c745218cc100e223dc69e8d3f005e15cc4068815116e23743c0808c80e305d404940618026262202fc73910960e842304017947a005c00f4053885e0f4c53c403381320b5c18d86ef064d005e17589990e72212c415847d08d2117a00ac999002a27644cd4015803a00044cc801f0da623dc38e88a70c061ce442584990efe1e0400a8017133a1b640198d510a6a30dc5e286d7167e0a6c0228a2919ae17ac5ec807516522b2c0a48a690782017469489d91a2a061404d841106523684029882f0f6e2b540d440538f021dfc29a8cd71076065c0178cc1020100ce38e884b11ee25b44c287b3058e12ac35d80a2802f08840dc85bc802b00740008999003e1b4c36c88f7114e180c39c884b0e3a12643bf8781002a2674694849f1b22121c3be88f90a6a2f141e08c370dae2cfc14d80451452017466b8c11108e2ff43b18983006635444ec80751a2a2ca40c28acb015a02544da8929141a018406c8d3105c6086c05580e1034202c400b82648067266439c896d04e5005600a822107c2043200fc999003e27644cd401f80662674029899f066601dc208801f12e625b456a812b05ae003a00fc07700a600cc4ce8d290f2236444cf801d000228f44cc8069003e26744cf83cd06662254038807300be2792038c01d1322226a00fc0710bae007c04c82d707e20212007c1d30d8a003c04f408584fe0c6a038cd51186e2f1436b8b3f0536011451482f505fe113404384711606081c00d80af010624a407e82e30f1a29544ec8d1480bf0a94377401f80ee175c4cf8333084204ac0e989e70d8a0c6c068807b04ea017c3f3807105e20bb40ef82e9003e085c56b81ec80d30abc541873f154d01261e683330256279c4f24033803a26641108d51133e014c61b8001178a1b5c59f829b008a28a417a82ff18221b64369884710961ce44ec899b1a2a0214024897300d210ac2178b29159600e405285d700b2006c5fe80ad00661edc41340a593320074000899f00a60214024806912e6276468a891d1aa230dc5e286d7167e26442268387010e11c423b8573003a000436b8b3f05ea30dc14d82ff178a0114514801b1a522b0c0578a551b46267c052849f020a330407440a5803a000436b8b3f05ea30dc14d82ff178a0114514801b1a522b0c3c682e305ca02cc66080e88067267c5fe8d291822330407581750066026648a84f7064a1b12019cd291b46267c6c78929016603a44da8033040a1e3409180fe809327644cd8739109608841e6833308421b643698a3d014a191c4f3858713ca1ff44c8838709521adc2cd85ed0bd6189402487b7105e20d43aa89af0ef624fc387870d09e101264c8859b0ffa2bac24d85030e1a046c024870f0ef502164cc873912da09ca015c8e30055014e6948999010a26644ec801d000226644cf810f044234a44258535178a0f0461b86d7167e0a6c0228a2900ba335c1998da30db21b4c423899b1a2a014c4b9896d0256074c5fe80990f6e0b5c4fe8ac9045a0c6c1898d51165220d401f8cc1072a2b2c0ca8095005a04040658d3d1b1e0b7416d83bf03a2036c14c4099803a014c4cd899f12da2ff44b9812b0d1a1a0c68a80011332043c1108d290a6a2f141e08c370dae2cfc14d80451452017466b83331b461b643698aeb0f7a363c6a88cc1072a02544948099003a00045e283c1186e1b5c59f829b008a28a402e8395012a33046088bfd0ec62664110853519ae1b643698a3d0852238c2cd8111017600ac38681010bda21c423b8250817700740008bc5078230dc36b8b3f05360114514805d072a02546608c1117fa1d8c4cc82210a6a335c36c86d30852238c2cd81110056) (ReplayFast.packedGroup 6 0xc2e6873904be267c19984211b46173c483884b105e20f45e280c901e60fd44ec8d15062614d466b85c11aa234a40078c37025633040e9800d092a1f2432e8883141628a469881851316073404a82e305ca00946d189990a6a34f469f830d102e0e2c0458d8f13121ef400f8011004500960808889009e015200dc99d1b222ff4441805b1452006c39c896d04e5006e0058973104d005645384870bc617dc42587390b9a173c48380c708fe00540ee400b893e266429a8cd70256330400682d101dd000e00780770006266400e802b0bae1164017897312da0184024899d133e0bac182800b0d721abc32187ca8017212c00e80011652013412b8999001e00ac017897312da01244cf85d700ee1164030899d060a0aa41758da11b1e35446948bc5186e002c321893b18220bfc022803914522ff43b1801b0712266200dcbb30096016400d8cc10195002e00e8001178a2ca4012804d1332003c015802f12e625b4024899f0bae01dc22c8061133a0c141758da11b1e25ac6a88d29026a000c4238c370d5e19fc12386b31766012c01b80970e7e00e468a802d00060074000800f005600bc4b9896d0092267c01b884700ee04d46948d510bae11644b58061133a363c6d086af0d6619fc5d9815f13322a3c0e984dd083e106c4b2803301be0d2c0218bc51652002c61b8cc1092a056439f846b0096091c012804d00761edc5758bfd110628a403880f117ae1eb4014863304220c3c4d783e1042a26ea01dc01d00022f145948025009a35444cc8c37105e209441a828501aa01fc5fe8883145201c407887ad13760d0c083403393321cfc42484c3167e3454019402d86e215bc18d827513ca1f9c1e9840d17fa220c0618a2900e200b40788b3f005206fc4f48043061d00e63cd8a94806f2ca400e8001178a000c017867f1766012c35786b3004a0134007802b12e625b4024899f0bae01dc22c8061133a0bac6d08d8f12d635446948847133230dc031845f120e29dc5fe8d151106030c5148071001a00b40788159167e03dc2494033803a00045e28b29001630dc6608495009600940338a2900e22ff4016402f800600742ab402b9aa201dc0078003108e266400e8001178a30dc66b85350e72212c4ec8d1500561d7c00488f70e3a2cfc24c829b01e600dc4b9896d12ca0ea40198329077e01d43de8b290f6e0b5c3778cc1092a1974017801d1332229c243871d11ee011c425873905d60c14031893b03ba1b2435785a50b5a18b41bb833909ba00fc362402f9b2200bc323812b02b205542d2817b0c3500be660873910961c7424c87810efe1d7c59f80c511ee002466b8d29186e1abc33f86b317660a4c0178067129e2b0c514815512520e542d288c70f1a175417180ce806f0074001855680671ce4425871d09321dfc47b8047001226741758063120e077427489750b321d4c3a68293127e0542015c999003a276468a853519ae3544694800f000600045e28c37133e368c2108333005625cc4b6896512d604ac5fe864703a60a3c357867f048e1ae4359800d16520134441805b145229a40c2809b19821f2450580d91a620b8c019849f131204040508979003d00ce4ce8d8f1252022c43a806c805700740018556804700fc16e80da803f34f469f8299102e082c01b80be802b1b242d6401385d6117a007c003001e266c00e89911332170435b86af0c82190c0c9883701c9003e001800f003a00044c885c10d6e1abc32186410c8a191c4cc8bc5002600543db87210f79005600e8001178a26644c885c100061adc35786470c8a1904321800f00260ca40c98015003e25cc09581591b42005c68a883701c9007e00e89910b82000c2ab4017803a26644c885c10d6e1abc3208643019a36442268d290c8a1fc400e8001186e26445e28bb1048210a408f80451452114459f8087003601f200ac01d00022f144cc89910b82000c35b86af0c8e19143208643001e004c6948193182211344238c37133e368c3c8849f02562c0c1038973082a01a4069801d00022f142288c3713222ec41208429023e0114514801b1332170403486b7082a11c40578083002a345441b80e4802b354452a8105198203a2009cd29032630dc4c88bb1048210a408f804514521adc2e08451089a26741c3809100d611dc594845f120e15cc025899f1b46054c21083330256006c03c8973040e105423880af0106004c4ce89910b82238c254859b04421adc41b80e3128a20bc27880a70139004e68a8d511b1e24a452a80b3198203a2007c999003a26442e086b70d5e190432181930026212c6948999003a26442e086b70d5e19043218193089a003c004804711ee1c744838127093220bc4a7877f0eaa1d4c41d84a2801f00744cc80011322170435b86af1aa21904321800f1b22276468a8bc5078230dc5d882410852047c0228a2900ba267403a8b290096054c0c2809512520ca4322844d133e02a43c682e301f9004e4cd883701c9003e425819313221adc2e0806b0b36241c0f1882f0e2a163424c40038006266c4ec8998800734a44cc89d9002e267419480151a2a003c2eb800312e600f2001c0151a2a003c2eb8017133a01dc00f86d70db6004c6d080030065004e00e8c3700022f1436b8b3f053601145148d15133228f400a806916522b2c0078847182200e402c80171982))) (q (ReplayFast.packedGroup 5 0x1c3cd8a76800f0074001898f0dae19fc4c880051332266c00383290012002c4b9846d0ed20d3a005c73102ce0182004c3290dae22541468366800f00744cc899d133600040018005131e1b5c33f89910e722c6426a8007001225cc024899f11ee004c38e85cf13d5002623687690061001e4b6803509d500160018999000a263c39c818e800b00241948003131e21544cc87390002266c20880050c8e19141ee899f158e03b44b9891a800b266c00e80010006263c36b867f132204d40048b1910aa266439c853519ae2cf414d82f5178a30dc69483dd09aa267c6d1804505fe28a432e800b093e108436b867f13220efc4cd84111a2a0ca429a80bd19ae0884002897312da25ac56a840505b20b5c0068d510dde06141d98cc1012a0f1c1e580070201002e6c88905001625cc1bc87b109d5002e4cd8d511a2a002a004c9990006263c0048739031d00264cd8003131e0074000848f10aa266439c86d707ba267c21083330012191c3228a3f09ba1c840b887b10f81002666b89990a6a00740008003167a0a6c17a8c37131e0bfc32e8bc5008a28a41ee899f1b46266c36b8b1909aa34a44ce82211b1e223c33f8bb314be00144b9896d12d604ac1358bfd001a33046a880ca800b11b43b480308007000c4cd899913b1000e4258999000617342e785d1000a01dc00785d708b200244ce8019120e15a2004c84b13321ce400e8001000617344cc85cf120e2f1461b80c90022007400080030b822ecc5e289990b9a173c483882f107a2ca4025883700ee003c00285d708b200242b48973198230dc06480f3092a17441a280490032363c22f847f1aa20fec6d082a91a5223dc38e8a430d9200540068bfd0195005638e88f709ba02041bb85f700bd00460228a288013003c00280030b9a173c48385d1133e00240248973109626642b440098bae01dc4cf83cd0842116409a8999003a22544b6869f021225841cf80dd07661ce44f388db027e04940c5817f030e03ec42e808f05720aac03788af099e07b2002c01d0002000c2e08bb30b9a173c48385d11aa234a40078135108e26645e28c3719ae14d439c884b13b20c4c064882f1a2a0fd4079883b107a2ca4008875f0012229c38e8b3f0922178c243849900ce2f643c087850e9a0ea45148887004e33041ca805d0f92025450580d91a620b8c1728015003610bc002800700ae071453f401b933a0efc20883291b221ef41d982d701ae222469e805705ba0b6c0208adb01b500464cc801d0002000c2e685cf120e1ce44258bc501920fd44ec8d150b82354461b899f1b46006c00189990b9a173c483873910960de400e89990002) (q (ReplayFast.packedGroup 2 0x191c0028003131e26644cd8d15001225cc05a40098dae1ef426e812b00161edc213899f1b42005a000c9990006001c0008641131e042a000c01d000e1904001898f133200044b980b48003000c4c7884f133626644ce80070c82190c3228647000204ac4cf845f0b9e08742798489025a23dc27d805e800f) (ReplayFast.packedGroup 1 0x289990002000a002c19f000300044c940038e7209cc4d14001804226544d08007000226643208003131e042a000c0010652007400386410c8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000084080000400000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000084080000400000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000084080000400000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 154, 175, 182, 187, 207, 215, 219, 234] 0x40008808000084080000400000000000000044010000010000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
