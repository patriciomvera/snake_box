import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc5588f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x139842))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11b806)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e6354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xcf597242)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c69853)) (.fork (leaf 0x19224444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ae2644b893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd2d9e33a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16629451883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578ad) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2844e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d452825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de39c71867)) (.fork (leaf 0x1822844f89d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb155b2b4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd159b244)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e434859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c457831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45b899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc568ab) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x17a2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744680d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xb5563234)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2ec5589b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd4da2246)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5582f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1762744d893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10c16d) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14227c4e899) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122894)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x12223c46889) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d459895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea39452865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x121812)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13a26c4681d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45689d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x123896)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x13224444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13e2644b893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639471863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4e821) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb255d2b8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x131832))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c336)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10d1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xce595242)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x20220438861) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44680d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xb6565234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd5da4246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb7d68236)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e635469893)) (.fork (leaf 0x14622c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2744c895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128649276))) (.fork (.fork (leaf 0x10a16d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462855)) (.fork (leaf 0x19623c45883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x122814)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e27c4c897) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4c821) (leaf 0x138840))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140850))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x123816)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629451883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c52865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a839) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd1d9c244)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2e45a895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x109145) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c457891) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xcdd94242)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2744a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2744680d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1b62744d893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6604c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14e29451883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb8d6a236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc568a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x10e1bd) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16a2b452825) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd0d9a244)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14224447889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc52895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbdd742e6)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x121892)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d45689d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd45a1246)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x15224444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4d897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x16e2644b893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xde19c27847)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13623c45883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457831) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xced96242)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x4f01e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb6d66234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x132834))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc558a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x288c19043338dd20cc63738316865f1cc439c8a9c864720245a6880c864327fc5af89fa863f24bc49881ce862f206440981d2861f2a1421281af02a207c2178ca8708ea20643fa42ef8a9229f2176c8fd12062a7216ac8a505a90b7615e886f05ab22a40e942c78b7224c42c942c58c862cc431e42c381a603540e842c1906620dc0e742bf860224b454542bd951221ac0ca886e85770a9c15281ca85730ee41c642b79e723d22122c2451b190ad61228d8a856709146c442b1848a361a157c2451b0907be0f78ca0855b07bc64f42ab83de3272154c1ef19350a860f78c9884430884649429f8442324214dc221191d0a5e1108c8c85170884645422b845631d2144c22b18e50a1e1158c70850b08ac6374283845631b213fc00b18c909f611a8c0c84eb08d46054273846a3022138c235180d09be05e8bea845f08bc5ed426d845e2f62118c231179908e61188bca842f2ef411c8217175d09ae11c8baa84d3283c26386b284cf2a3451987ab12e9097e423890111ad096e3218b150c8109662d9864084af191c2cf85f884ab15d42bb8a9c84971e444c387c2848f032c53f42459b0200046c1424398ee169c63c42418d9a1b3c36886d303a608fe415882d153908f611285bd0d8100b653f80c7005a033211bc06f00d108ce5f18be5045b1324541422b98d2076c6354221990e16fc644421398ee2b3c63c420b9946329409fc13f0bba2a020f7cc9503c2325a04dc09b150902ee62a8c53184e2b2461440b5987a02d461f400b8016313c61e8c3f03da002c1148235189e02ec5fe8c0d183e002c11a80bd189e02ec6288c35186e309c6148c1b181608f45fd41ed98222b1c60940bb987e30f45f98abd17e9002e11f80bb046a303c1148c0104662fc41178be1041607bc1098221045607b40058f471e8a2dc2005c00b16fd07b60f68b8c845708ac5cb422184422e92109c213176907be0f78bc4841708b45e940bb846a08a405e822f0462308c6128c11182630345fe8bff17e62fd45f68bdb179a02ec10b820b175a2ebc5d48b9d017e2e6a05dcbbd176e2ee405d8236847f08d411480bd187230ec6138c290476307c6068bff047b2fac5f18ab917c908ee6148c2718222b0c609423984722e640eb8b9a8473082c5ce42378aa229fa11acc0303be3012114c0bd04662fba05ec235046e08a410b820b177e2f045dc8bad175e2ea45ce80bd173508de1188bce846b08bc5ee4233846608c41168bd0846708bc5ef4231978e000c5e4422f97aa07645eb422d83de08a45e141ef842607bc5d942138442084c5d14221845608845ca422b845608b47a28f4316dd08b60058b7c845707b45c5422983de085c5d841ef842607bc5d042138442084c5c94221844208a47a18f4116d908a60058b7a844307b45c4421783de082c5cf41ef842607bc5c842138426085c7a08f3f16d5085e0058b78842707b45c3420b83de2e3c10582131e7a3cec5b3421380162dd2105c1ed170507be0f7820b1e7e3cf45b4420b80162dda0f7cb8503db29e45c0400b94ea2dca004c0091612002a0f5c009160e002a0f4c009160a002a0f3c0091606002a0f1c00915ee002a003c00915d6002a002c005155a001a0f0c0051556001a0efc0051552001a001c005154e001a000c001154a000a0edc0011546000a0ecc0011542000a0ebc001153e000a0e9ca7b14ee2a620e8ca7914ea2a5a0e7ca7714f62a520e5ca7514f22a4a0e3ca450015070e521800a8383274400541b9923a002a0dac91b0015068e3e08006833f1efc00341998f7a001a0cbc7bb000d06563dc800683231edc003418b8f6a001a0c3c7b3000d06063d8800682ff1ebc003417d8f06000a0b9c77f000505be3bd800282d71de400141698eee000a0b2c7750005058e3b9800282bf1dac005415d8ed2002a0adc5d3000d05662e8800682af173c003414f8b9a001a0a6c5cb000d05262e48006828f171c00341458b8a001a0a1c5c3000d04ee2e0800682671634001412f8b16000a096c587000504ae27b8006825313d4003412789e6001a092c4f1000d048e2778006823b13b4003411b89d6001a08cc4e7000d04562728006822712c40014111895a000a087c4ab0005043625380068217129400341058946001a080c4a1000d03fe24f800681f7127400340f98936001a07bc499000d03d624b800681e7125400340e588ca000a071c4610005032622f80028187117400140bf88b6000a05ec459000502de0038457000902ce00384550009029e00384530009029600384510009027e003844f0009021e003844d00090216001844b0001020e0018449000102060018447000101fe0018445000101f60018443000101ee0018441000101ae219800880cf09d4002406584de0012031c2470001017e122800080bb090c000405b8482000202cc23f0001015e11e800080ab08ec000405382560012028c1270009012e07d8000809301ec002404580c60002021c05d0009010602d800480630164002402f80aa0012016c053000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7cc542441f950e0a64476845c87f712c421d841e82670f9c26e83fa825b04cc09644b1946e0de444d889503a61e8c09584210d8912be53f821f01a11126540814308921b1a256c59b0b250e0e547838315f20e1a22dca8f075a116a255c383151d128e5468a33063e25e2232cef103ce3bca1fec027005200d453e803715020f540088031007200ac01281d7095a2a045438a7d0006119448983fd06fe0f1a1fec3cf15020ff42cf8a8287fb244c1e38a81151e12ac1fe844d05e62a2c2d28a8287fb244c1e38a87151e12442518afd07fa1172232c465150912b601b8a81006a29f41ea8027004a00c40088a8508ca2a1c01a8a7d007223b41ed43f591da0fd2255c4c11505129e08a811d0ac5129657181f28947074c3ce83b905320e0a1e3c3c709b60fea232ca7f043603421bfc37f151d0fee54683c7138a1eac519831f074a25fc2dc85b30806227c1ddc11b07750fbe3e388de87cb3b0476189971332074a1e2ca7f044e03421a0c0d114fd06de0e9878f10e503064828340802306dc01b80290062009c01280350072138c0608a81150e000c01581d7078a2a0c0138025006203040658491005600a454380371502075c0018035007206dc1f28a8f06fe2a344dc8387139a26c45458385060229f400884bb077e073c3e288530f4a1e1448583fa878b0f14547837f08ca0f9a1e2ca7d15020fbc1e28a8288cb1d7c3b1824688132a1454081f50e860f1454143fb8fbe2042065ca7f1576032a1f2ca8114fa0f5453e8a83078b2a1c47684c108c906de0138025005600a401a803900622a1c01b8a8101820f9453e88ed036e1d8c27181d7078a2a3c1bf83e6878b00dc01a8a7d15020fbc0138025005200d401c8031150e00dc54080c107ca0f3c53e88ed0a86138c22381b70ec6000c0eb800d0f8e0e8c3f9881307d60fec2db85b1039e0f140b4816308110fb61f68a8e87cf2a342de83e68943385c71643df82d6073a0dbca8514fa2aec0db8a7f07be07ca24fce8503c63a1a24ccf13093112763c98a8a893729fc10f80ca87eb14043e388df16be0fd2221c4431e3912662218f1a892f10ac280884711b90b361668a88892b26144c18a9c877f175c2dc8374818b293c53440c181820314270803514fa1d7c1df448792f62a3222cc4590ab911fe5438197033e1fba23cca810c12186c2fa446589760f42230ca8702fe06043f744599622157a0d9c1b308c22a0a129c25308b1118e51a85b512e9118636786c888bf14bc29c855c88bb111c54381d30f222a2c22dc2f3070511663cb8a8a82932a042fa81490be5115e546897716ca25ea167c125059d11260ab814d0be10b3e16781d28287050c540441f883e1a241bb43c9946611221dfc915092210b21dec4fb09690b3e54383bf03321fba060c037005200d4013803914fe138c060802b03ae0b3c5478a8714fa0ef4476841515090ef648883c715022a1c53e800306fe0ff42238a8503ea1d0c54183cf0b32167c25d83bf077a073a167c2cf151e2a1c1e4841515090b3e5478a7f09c6030401b8029006a009c53e8039150a24445408a870056000c0eb81f50e862a0c1678a87006a23b453e42cf8a860f1c1bf83cf0b3e16641e28403146e226a166c2cd15da0b3a1dfc125077d0ff64768a86879300d454388ed14f90f1e54683c90f5628cc1e383fc88ab19243268a9c88a73b041aa8ec288a32a0430786210be9113e78384011e1111364e683828897203c58a880c88931eac44a4447950e1fc45a887ee888b22dc54e44439e2e07a478c44418f96214c3c38784887f18ec2f58638887b16f44ba43e587ca29f2216c42d14fd107e2018a37083d050e09d81430be110ee2db840288730c7c4fb4437946a16f435f4403909e100a219ca87102e26b43f94431908e0ddc51b83790d8a05140e9442d8aae2c7c2ac442794622a72210c68b0d12073a1edc3db14f9107e35f88950d161a243d181ce8833141c2a24417884a2a1220ac42b081f1f1c1d0440992022272203ca85035207c2096c12d0be50f9647683e4880721340e743fd8b7228cc3d581cf109a22521fdc6c916861b021fac5011216236a1f7c73715050fb64d889b915160bec1c243eb824e05340e943e9902a205c54e43e7951a28d44e286bf0d161a2418f81cf0f4a25d21f2ca8514fa07d412383df8e860f6e2a28b1f0a850f5639b8a8287a704a40e943d195022a1c1e785990b3e073c0e987cb0f0e1fc21e7ca810be62cd42f843bd8f460ef21e4ca8d138a1eac51983a5078f213c44a43c5950e04a418b81d3032a1fba1e1ca25145e2a721e0c7a310090cae1948aed06550dfe4dc837f15fa0e121dfc19503a50ef644e8b5d112d0eee0d181d28773201c5a8880486ff26c44dc837f15150ed65408a870be21fcc0ab831687671e4c5058958875307d454242dd85ba2a221d2ca8d063e099a0f8c1f115090e8e42a868b0a0e12d21d0c847120223821cfc853039d07ee0fd8a84873b0c0413343818f121fc21bfc2f307110df60e983170f3a2032039c07309962a221bdca8108ea192c2fd4379912a061c44d4377946e1afa1bac1db0cfa16642c943738cc2199c16a436d8f4e22521b4c1fb15ce07d21a0c89d169e226a19eca33106a2252199c3330ee10cee2eb82c68673292450489b714c90cde0048a4f138228b45344335940e) (ReplayFast.packedGroup 6 0x2cb435640b58b3a1aa2058c5b50d9e1b0a04ecdf3054637d2005c2130a6207bc110822f190a08ac13a826f001602f4114823518ca314c6338c11047602c46098c1118aa314c5f18be5013a149c53e40b197d62ffc05a8c13182231546298bf317ea02c42a78a7e816b30345fd8c0b184230d405a8c4a84df09bc60d827f017630c213ac27f017609d461a8c4d0016319a298c20b195d084e6618cc10a6232c41098cb28a6308bc640829f055a0a261058cac845f0a242988273189a08bc13a8c368a63318c1398c47187a30fc6308c551596314a139c22f186630c411d8231842e305a117c21704de307210bc2730a6214d411782310a5e085a29ac23317d114c62848bf88a5f2edc2498bb88a5335cc0038d748a4b36b40028dae8a4736ec3e98dbc8a4339ec4838e788a3b2a1c28e8a8b1dbe26cc76e451d9dba0e6476f402b80563c242538f0680572a2c015451b9e5207ac795427d9e620024799427584de308413e850904522ff2137c2750a3608cc137451b8a122fea119cbe315062f94119807314f9082e1058a848a2f367c3d68da08a2700e40e787cf11ad143e5418a0d0a1b1694354450997e6138c5fa450598a631542c1857f03a513fe54387cd11da11b43f844fd950e11dc476844689f711c42fd44f78b6618fa27aca8b031605fc4ab44f38f1e1fe2278ca870fe61fe423a817f03a513be36886cf062d13b654185a51506283439d86ae89d7130435944e98d5e2a0a273c5a50d5d139640f81d286b73b041ad8ec289c329fc08d81290ab1134626586e907d1133e3538a8289971bb4378831689931d7c2db8638896f17d4540413f827e2a12253ca1f1505128e3d5889e892f152c53e445f86a20d4c0e8445d8122024c0e5444f862a0c4c0e5443f87260e6c54d4415905220bc0e9440995121e4c473883b14160f9e4358a8887b70fe417d83f087ab256454543c7913e0eec44a439f9d82262c761439987322a3a083c10706550dfe547838b15e20e12167ca85043e04c41b442bf91fe242454e41f5857e0e12099ce1b10c23872035c6690cce2a7201cc855073d00de3e581ce806b214c3e588d88063141c42a88d880573c1c784844f14222a22014ca87062e074c3c387f680232a3c01a8a7d00222a1454388ed0829009e45d88b503a5009647684968023009c0128031002201ac067802b006a29f454388ed006e2a0401c80030052075c006875f02660dfc2488a8f088e07d422682f315161e443c5890b0a020f6c0e984a30b42073c1e784d907ce0f1a0fac039004a00ac0358133004e00d453e8a8711da00a401b8a8106fe111c54780310022033c248875f03ae003416786470b62128c31d83af07062a2c2d0878b079e073c26c81f5078d0b3e01380250062004403580cf005604cc2488029150e00dc540837f0ebe00d453e88ed0072000c16784090a5e242c3e384a707a91026014803514fa00dc5408027004a00ac001803900d600c400880cf02662a1c1bf82cf11da2a3c0eb800d078e102422384910ebe2a1c1d783ad087e16dc0e787c502c6242c402440988ba1594280854a87cf14e42b143db94fa1594253854a87ab0c5c3f943c789b20e8a167ca7d150e23b416783da82672a344e281d7151a04cc01380250062004403580cf096e0c7c2de8a350ebe00dc5408003001e25d44be818b07ce1e9426981cf0842074c2ca833a828733746794133806a00e401380250062004403580cf005629f454388ed005200dc54083d507b6000c0eb8491078e0dfc1e78a85081208643b381330c8e050c2d0863b151627341c143c7804e0094018801100d6033c00181d7121e0f1a0fac743150a07d410f876508bd12be26986c488bf14e4297845f16261582167c2cf108e137c51b890f1135033e0678a7e88932a3c18383ad0955107e4398a8887fb27241c143fb8f5627141dc4169951e0c1c1d784aa82672a1c53e87c70a021fcc2a38565062d034644f8b1d113903163c3816903a6135c44a406b82660ff4543803514fa00dc01c80290056009c0eb806b0ebe137c1fd406b83ae0ff4013802b005200e401b803514fa2a1c0998031004a004453f80d10ec60fec26e8a81083e0dfc25181cf0f4601ac3398a8280d7075c1fe81330b6228dc013802b005200e401b803514fa2a1c0188025002229fc068876307f61374540841f06fe2444035864708921b1c39a8741029a1b7454285f7095e175c0e787c5018a26fc4e58a9d07d223c43f940c5950e1f141bf863b018a1ffc47687f2818b2a1c3e2880f018a0fa225bc75f09b21a2c21b44b38a0e215446f44a39502191c2eb85950bed107e51b85b1005200ac0eb8a8d063e107c21087a7094625d44c484b2883f2a3451b85b103ae003c363814d02b60cec20f44b393920e0c545441f89461e9c0e743fb946e16c454086bf0d821a2c3468421029a056c54281f30e860f3c1bf8a8d0f4e128a099c3fd0266075c00189130ebe137c1fd413387fa004401b8a81150e00c400180290056009401381d714fe03443b1813313720dfc5478385070e2a3415f89c90b7a28d44be89750316074c26b84b306ed04ce1fe80290062009c012803514fa00e400881d70056000c5438a7f01a21d8c547891102660fec26b81d3062e1e7420f87c7089512ce3d38420884f289c21344b194fa049c09185428877))) (q (ReplayFast.packedGroup 6 0x19de7208e568cdb385c71746699bde381232dcdf11c09195e6f88e068c8b0aac6ed42459aa20912321cd53048918e66938d3a8c6f349469d462d9a4e34f2314ccfb1a21187e67e8d128017002c675461b801633a230ccc430505085e30c82171831186660a8c2e84fb3c8413e42ad9e3e09f214fcf211e490a2678f8f24811f023c669426b811e3342005c08f00163352117c26b1975023e30c8289055a0a7c047822f190518661358cbe8c2b09ac65e427d9e4609f2221cf15088500ae782802a8c233c0c015454b9e02152a307ceff0a95119676d84648a5f3b6423245219daa14ba284ced30a110ad673b82b4856739d4159449f9ce6127c2908e7e893f127c745460d9c92182e71986099c3e181e70686059bee14c66f085258a2e3732155cd9d05550aa66cd82a88537366414d45239b2a0a5a28bc2af0a4614946c985171b4514962928db08a47148c6df42459ac60912142cd61050909c66af82708a53356c13642af8c060abc2948d590a6235a2294c5291aed180e6a186019a5a17fe68b85fb9a0617e667885a999b60a86663828b841632d2141cc590471082e28e820b05420a2c63d8c570505082e1058ca68a3b310428dcc15185508ce5d48232856f2e9c119427d856e09f428d8f2e84fb09f479b42b7856e147428d8f2c8a3b09f479a446588ca3bbc28e8ee488cb119477c452f8a5e3bb428e8ee28a5f119477b45098a123bac28e8ee08a13119477a42b5856a148474142b5893e3a3a159c2b30a423a02159c49f1d190ac615885211cf90ac624f8e8885570aac15885171b550ac62928db88557148c6e342a985520aac28b8da8855714946db42a98a46371214dc29b0552145c6d342a98a4a36d214dc5231b850a5e14b829b0a2e369214dc5251b650a5e2918dc0848b091414b85311ae10a5e2948d7e850b0ad414285311add0a162948d7c84e30acc13885311ad909c62948d7a84db0ac413685311ad509b62948d7884d709ac155808f18fe0a6a135c20b195508e611c82a9052e0a1463e4239841632a2119c2710a1208cc136823904d614ba186c5a915050c061868a8d0602249c54544f79dce0ec477440c582c60312199c00706650be600087cf0f4a1e120edca85027a09ba081c64709ed03f60ed82f9020603f227dca810c9613ea2fbc1d9011201e403444ad83b612b2083ca8b06a6041a220c00108810e76179839c874707641d141b3835206ca12bc257150108f610d823c8497001412545f5941a24a44fc42c783b60b1a19dc1db067517ce0cb8a87033e08c423f45f191b22c9447045ef95061ac458c86ae825b04b454040cb8196033a195c32b15150efe49883be867f0cfc54645eb8d5a2a0a2f4c6ab1505179e3588a828bcb001c3b845e38bf62a02164c2c915111786000878483cf079c4ec45df92b62a2a2eec977151917664bf8a8c8bab25e454645d383d2291a2e8c9751519173e4be8a8c885f07ac21740ab815629f22a2c54514f9150e2a18a7c8a8f151c53e44f983be13e22e6c86d15110cde48483368493000412445cb90de2a22254c003095117260f1891e8b8f1fe454345c58fee2a1a192c3251515170e0ed80fc85970b2c54442d185a22a222e0c1e10ba916be0ec8068815f02bc53e40a9815229f2056c0ad14f900ce0eb803284ef001413b432d865a2a2a194c32915150c9e1938a8a86930d245464347868e2a321a2c345151905ee0bd8a8082eb05d45404061800601820bbc177150105e60bc8a8087170e2c5474385870a2a3a1c4c389151d0e1e1c38a8e8b27076c2c9438d871a2a3a2d6c95d151516464af8a8a8b1f17dc540458d8be22a022c5c5f9150116263f78a868b0f17cc540457192c22a2a2b7c7f1150d157e3fa8a8680130024534455d8d522a0a2acc9571515031e0638a7e83ef07dc54241f983f22a121b4c3691509155e2ae8a7e896b076425a45498aae29fa23ec55f14fd0d762ac8a7e86af0d5c1ae8a9a850f076c33f85b70b2509ce540864d135a17da118cb530fe900fe01f8a8708fa2a02047c287011e317462f8c5518a602ec139808f18ba02ec6298c5518be15b453f8c3f188630b41188c110136304a139ca7d01b629fc61e8c43185a08c40f6cc110a3e304a047c54904e630fc61e81ed04e630f42b78549011e08c46178c1504e21424119826d047214bc1358ba715622ea22b7c273187a152453e8c29185a023c11841ed984e30b40f68230811f30440478c128ac339140138e468ab709e413d81ca867b1eac19e455191ae2d4c46e454d99ae193c66c43b387662a2a17fc2ff039510d60048423086903360668a7e88cf075c3e4848f08cd096632382588a5f14bc5dd427384e6311a015c02b1e19152e0158f0a8a9309cc624423384662f9a284c50917ed1506544879311ee21aa29fca83098a14ea29ec7f3150d14ee54186d10d5914e669486d51a5514de547839707620bcc1c545359c8a22ac723403591da00d446c87cd039d14c66b382251ac9149e69b8d2915d234aa279cdf3103637d21d8c9c707622a321a1c31709e6074a151c8a711462a7213fc4df06ed09d623787f0844b2a14112876514fd09be5428203087507ce542820303e608ee0d881af039508d626f8556845716f431c4229950e03ec08587ee84430b6c4558a8884270d0c54641ef83ae119a05eca830d62) (q (ReplayFast.packedGroup 6 0x21763d58980873326cc1cc473d950226c42d283ce87330e6454547338e661cf41f4485b849e216a0c8c53d032215ba0a6c55d029a17aa397ca830e6e1cba42dc2630491214647d8a8680cf019c17081d08203042c0808542885b29fc26f842c87e70fcc1f8483f950a080c09e83a890732a3c09e8397070920ce32385b104b51e5654383170f2920be1cb8a8a90572a1c18b81d30f22171a414c92113f51e363c685c690430ec440447bf950e20643df429d853a074240fc40d07e101a603c8068900f2a04323859f04ae2c3c2f1480387222a6a3b7ca8504321dba3ffc64703a5046e44a876b113e046c0e947fd946e137c44a47f99d923b2c2298eaf1d691fde75a8ec48dbf34a436f8d2a895f2a0c36884c504732a0c2f48b290bd5085e18b84ef095d02ee10b80bb04711e06101878115051fd615b803f04651fce6e98de68ccb335c3328cd88fe3167c134c73704d11fbe76089a91d85063666b818d19b1084e546821315de0d1a0abca8315020824078859f02ae162a3f6cea31d691e5e14482ac845708ac2de87968fcf335c32e8cd88fcb34046844437886e2a323efc21f0751051636281450d7d1f5e541859f0e6213a2092c41f024a0f9a3eac7890bc11f0e0d281a70395085610a83a88f8320245a5880a8f7f2a1c23a89b90e9504c6542820302620ea23decb1506f91eee54186cf01e11ee670e8e248f6f335c32a8cd88f6b363c1298d90882728cc2098a8c85cf39b41738e6e8eb7363c34e8d90869f0d3c3ad47b3913e046c44a47b18f26258a3d7c20704022a6a2cac5950b251e7e51b84df04fe0514362479781ee19023bbc6cd0eed1e560e983430f1e1e3658785c48f0b124453f47838b4626242ac47038d9e1c0a3c0c5a515011dfe1018a810412139c54140f19506082410184e90b3e2a02075cc5518a603ac07881d08efb164c0e7477b829e13a23bcc79d11411dde3698a9c8eeb38f4729477389ba073a3b8ca85043e1dbe0a581f08edb0eb41c6426584ca092207dc0fb01e60d723b5c79d113e066440747638ec60b5444d47698436101a3b3c31703a61d963ce880e8ec72c7426b872881ff161c07f858a8ebb08840e842cf859e2a123adc34d15350b3e10182ce836706a438e8b1d03651d6636881d28eaf086c53f47558bae176c0e747539a1234723a8ca871032021c04f844b0912202454789cd089a0e3409e8a81137213c23a5c53d168e157a3a4c4bf09691d1e54783af0e111d163ee844a8e8712441fd43d394fe137c44d837907a6155a3a0c4c510e91cbe2cf855c8e5b1b4426b86c48e4f29fc48787268e57000411d472985aa074c3ce889e8e4f29fc26f84910a911c9653e8a8708e614f4377810b162e125a391c4bb09691c8654281f115aa07da38fc4750a7a043425b446988d207ba38ec5b10d9e1b1a38dc15b028e1b1a38cca810b3e1b3c2f747178f261c562b781010b8d06de54482dd05aa13140db471388e6159c24b4711951e04f4387ca8f072e0dfa383c707151d1c3626d84b48e1729f447a847714fa131c39b85448e132a3c0a584aa8e0f052c1db84aa8deb2a14100821103ed06ce2d881b28de716f426f8a3f0d7d1006510840115110ce654484c506711bbe08581010a8d048e2ae812309d11bae54586b50dc515065448a1d0a81139627286ef0de61c1a272c6eb0de61bd437784e515391c1e41081d28e0b0ec41db88048e0716d4363470194fa00f407880a88d5f0fe43574175950205d4566817a8dbb0ec41d688048d530c5c36e86a88dff271411546fd88da07ba37dc1290256179237cc46f03dd1bde54484bf143a0ce6544879306711b960e983170f3e203a371ca8b0ae216443c885a303a51b862c8819707a91b6e47288eb09291b6627783170daf168c2f446bd924624940e746bb8f1617821a1c343150d1ae620083f913f91ad64c3898903a51ace18082f3060e2a2c358ca0d13f108b61168a7c8d5f10044fc42ff85fa0bfa253c18503120742200c4a708022a2a173c2e711ee2a22356c9291256073a355c67315051aa61f486d7062d1a9e49487a30bc11a8e4778a8682fb05bc0be85d08d3b1e5454343399512239c1f341eb91d607ac39c83388d3329f40578ab70151186653e80eb0c1b01c4055460b9d423ada304cea11d650ac674a8e710561181e7258e5c8c0b388471d46039c4238d2300cdf91c1d17fe6e78de28a53373c6f445238a52148a2fdcd2f1a8917e62328d188b53341468c45319a0a347a145c28b19e502460488cce8a4b32dc667451d8122332228bccb719910abe157860d1cbd0abe157860b1c990abe15786091c6d0abe15786071c450abe14b86051c210a5e13685311bf509b613685251bc909b628b826d052e0abc6cb45178a2e3742136c51d04da180c6ae451d8a3a18046a3451d8a3617fc698451b88ca17ec68d446588ca17e46834465851616a467a42a180021e9440787df0f090a2e11b82a119bd08de048828b1995082e0ec8013057608da048c283041632e2034c1d9012201bc0d38068877b213c25d81d90d02136c1de4217842e186211cc217188608e428e8c5a8507085c141851b188900ae232802a8a5f14bc015461188ca1842348c52f0c211a3e75e8ece8d1b3afc76646879d7a3b32342ce9b1d591a0e74d8eaa8cff39a415a467b9c82396233cce431cad) (ReplayFast.packedGroup 6 0x2a122e6c5cd151122ce4598a8e8e971d2c54345258c2a14924c2c22506d10e8e25e84dd074518363068a7c930722fc547497f93fa25f62158a8e92f7089410d86c0861728cc5004309941e27f20e5c3090616072a4bcca0f0cfa0c824bac4c712e925de23985c492eb1e4c50e887492e316642ae496f90722a2c4b6c793150d24d63e9893511bd20a641a8a33105125ae1808309151a14465198320812b237c1d48511012a29f24b4ce650565259e54586b50b46177a2d5c64b0c7d16562d58594921b06a440f43058ce62432181c303060a072a077ca8301de15724b2ca830e7616940778876819f025c04c81ca819b29fc0668ab3019d0b9e17386828cbf197c0f349619b96374a4afc39f1519063611b828b02860634662495392a614d4544495d94fe033455a834092b7393c4acc8bb1cc2127a4abc99f1d85126e53f804f09350bbe53e82ef1616125a3ffc64b0ffd25560ac81d292a739141708e4681bf008400f8c5518a603ac06f8a7d0ada29fa1f2c45307ca2a324a8c4f3150d253e6f98af31be9181e30382b0806f1f3401b480992161244404476592021d92214c4291509253653f890b0a91252e3628b2f0d8510062008a82923f29fc10d80cc899f141c25d8671123d02ae0558a7c81df2cec26740e9869e03a4077845e928f345429c89459a3a34ca445ca8108ee222a4a1ca7d185219fa49ec90b14fd24e612f8b23074124d64738a869267238459188d690c3283c430492d90c22a22032c33f00ca0d1a493ca8b0b420f52345cf1114823c3a0a2c557028a0f4a1bbc4dd0d160dda492c8451092073a48fc84909ba12d21abca7d011a02e434c40d781ae03641ab82c290070e5440145279a72149c68a8d1c91f307e456081f08b4f211c482855088b3116453f446b94fa1cdc2d34033813200ca0f7c48f0bb611ac0f7436186c22a6a233c5db08cd169e53e88ed08ee151a084c1090b4e2a02044c0890116072a1b7c35506de2a340e8899711f1247634e8ea69237047c10944c38986074a48cca8d075e0cfa48bca8d075e0d1a1b1c36313162a3248ac4e311290c36545830d0ab1244e4808894921b28dc50142d18d460b42129c253150d241e54482d1156e0b2a0f1c1e3153915c62b88a8a8bab2a342ec8b310ba908b62cf81d280e701cc11648ff90e6000c0e845718bbe2cac2b848fb941e157247cc00303a523de3d385e08a27097c48087d10a2523ce48083fa8d7724a435d47a98f4e1ea235dc7cb0d751ea63d4833e91e3271413344a39202128a435ca8b039e1ab443548ef8d46239c16448dd839e0c7c3d388d38f961782468c2250d8d233e4908a3314051e663cc844091932a0408481768093091c02480c6821304241868a8a8e1b377c6fe8dff09e6372c2ff41998b8e1c540cc81d28827145438641a18826211c4fe419b99ae33640cd81a103a123163e388ed11b5230e06b80d9153522fe215842513f110e651a84388cff02ec1418871187919d6351891111c114be12986750bc113de4df88170f810ade15b852e85cf0b9c33f42b189ee0b9c1584509856e142224fc2e7093d185612186148a471d6c291429b8eb60a6a154c75b055119163ad864484d7090c135422f848608ba048c23304860242047c243011d09b6121875b046609b22fcc243046617e228dc2430466146a14bc23304861d6c14b8e0e8a3b08cc121851c8517090c119828a846f090c11982368507090c11982828177090c11980ba88cb090c11984651a3d18a600586288c3f002c30f4691856e1a42015c2b70055184615b86108a430adc290468589ee1a12341c4f70d050ace17382b2856b0b9c73582b4917713dc74b469d89ee3a62129c69d04a62a22421c11f0b850f9e54481cf10861e241f348b782a2054c0e548b387122b741c640bd8da202f2055c0ad155e02aa3eac7a50fa917362e68b470b95210e4208843039d20a65058828915b2a042f18b2b096d2186474886080e701cc54148ab946a16f4363456d98aa15b462948a588562372446ca85029608640fc488b8e6e161a444cec110e63b0a441ca85043602340fb48818466090c11b854d028521fe1c28afd070d21f65428203027a07ea428c7cd11ce23623fac21903f51f266f38dc91ba51b063608b3b0d7d19d63e287c9039d186e33a8a8289a71b4426986c286cb262c1b28a8c886f0eb421b400b8486186c3fa8cc50f6a21f400547f584d6002a3dac18d196113de5478e9106023a4a121cc7709ee31dc63c87b504862a0a3dac109150113de545830d18f10ade27b8a8e84672a1c11987f514fa11ec15b475b8eb62a243da8a8685cf39bc736885105ce2a1a428c85114f921f6117808e89b3145426c84b48df32a14046821f02610e3e09e83ad071d122e28c848b0df121ee2a68cb290f30eb419f487784121e042ae48739352269c0e9479b8d4617c2167ca85011a0b3a3c3c7870f361782438cc5501b6314a008ca7d06a60d4422f82c300221a62437ca8b150e1e442e3819f0ab121b654585a310d71e2c1ea4869822202fc0e748678a2a14640e7403b809a00ea0cac19502fe227a01dc03b006503de07b810506b9219635188de8aaf155c07a85488e2729f42b384730e2615ae58b85468ad315a42b58a9c8e271c4c53e4861898e0f9a36bc85f162e2a0c36786d690bf2a0c36785a309d1)))) (q (q (ReplayFast.packedGroup 6 0x187e5428425058d172e53e803d0d3116ae2ef86e102b6074a2c5ca8f05e6120e1cb8388889b2a1c02e8397032211dc540443796be237a1fac90b07e9102653e88f508ee15121eeca0f106a27ea1e5cd370a4e14e43f24365875212944684343950e0c5c1a184750e950d8e1b1836503a10c061808a8e85bb12242d542c7950a2234560876e857b335c3358cd884b737cc4118df484570d9443c40ff81fe25542c541578e4e1d7c53f40638fa2123c402405d87322a1a02dca8d0ba22d842ee405790960a9402b805b00ba018c00083dd07c60f2c1eb848312de096c16e8c2915062a1c54488e7131e044454789010f8e147c0ed8a810eaa2a1420789ed13ce27c44ef8e1b1cb613140ab85a50212167c19287bf0f29055e11589b30ea2220c434872914fe30fc32381571362163a115ca89097e1d545078a8511ce2a3c15e84090c9611d41bd822b0d2a29fc163836e88132a2425f8755098a06dc32388070d3610243238755077e16cc0e785c108de26244cc858f07320cb2204ca8d0e8e0eb42df83490b8221cc1aa8a8a86df241444142bd951e022409e8839151a0e14545839912590ae63af85bd0d950a767608ec313320dba04ecdf31bea027414e4089951e022456b844884b70a9454383dd00ba018c2048a8b04b620e4542425b950e0a94204896f1512239c24183d707960f8c1ee884b1c36015c02d805d00c6000454089010f8e103c16e89df13ce30a42e582bd11521ffc12d8109064a1efc4c8872884b72a1c47389010f8e2a144c7851f081e27b44f389f113be2a045478e5b1366219c53f8c3f02ae04fc21b844d03f21d443dd876682af0ac46768c1119622a042a68cc5045e33346708cf70cfe145c0a18d0b10e211946e48d4104d633e46878d230a4e3534142873b150a3a7c5458a871da22a3c34582b9151a3ac4229861f04561d1c04487290b7e0e6412d8157130d187e1588e310a6a382c6e4826b19f2187c1178ccd19c233dc687862d048a191454384f30cb6128433b82e70d0e377c3a88deb0e52380470a8e291c7a394c4b4891d1d723b24290802b08861e5c24c854b0a123b1475a8ea312b2393c71c8e251c2637f46f38dd304e2352436f8d329367175c2ca87050ea21e52441c867039e1f3446f42b9950a023454782b907622cc41c683990b1e162c05f820f039e220c0fb822506ed0ae654082b9041e19062f18b0f0b150ae6542808d03ee08942de864084572a140468a81151e192c23a837b0b1e083c1cc81f701120ae4112822b151926462cf8a82858f2a3c163858f151a0e640444437950a2a3c09f85db0eaa12ac47c843713162a0a21bc22508ce29fc10d84dd086d25be16e8a7c821304245414705858e1c142c9492d92420eca16ec2a515122a1c47383dd10960174031840f13be2a14496884b150e0a9454488e7131e142c00089010f8e12cc0e78a85081e27b44f389f113be2a3c1eb83dd00b6017403187550b2a25bc2df85b90e8e0cfc3a883b10ed60b724b7c375150524b6540896f125a2a0a47fc8e7131d19362dc83a48c7b1224325863c85bb0b7454442ed8c921934176487986c623fa028c05106910d2e1d6834a8987023453f405380a60cb2177c2ef0a86147c10781f685bb130c16e477d841e15723a3c87915191c1654685bf10f1020603e80810bae166c2db877c89070a94544805d00c600043a383dd1096120c1ee8a8f07c624c454389910a3e219c382448389062a123a3ca8d07ba1d1c54247058ee229fa241ca37151e1d1c38483b112021eac19e82670bb213742dd85b5078e073c3e884830e09265654681211231264642588e7131f24041f7407780ee25724c5c67d0d02073a4c3c22503ed10566f984151be925d62cf86cf0c8e17023abc7570e4125c628c86388563355c1078d54811f0ac4047896b1999023e0478ce492d7335c66c8ae119890dbe760836f1d85259e5418a0d0ab91df6356877c8af32a2c2d287930ab22d841ea45738ae615e40e9476d87620eb42e7414189be155a044c3070ed900ee0a0803a801b022400645df9516177c5a48590921312f425a48bb9506283c39b867d12e1170e11d83030b85129654284a5075122be3b08909147600223b4c76915091fd651a86730e061d64363475b844a08643624719909a0db2222c8af088910b653f890f085918e6423890511ad07e6542843b158a07e2316c6390c5a34a46958d2115d2345236cca8b141a0f522a3ca83141a048a08ec547023a151234ec1a911051a16542814b0fe91a0e53f8c3d03da02ea24fc71915050ad636c8a82855f0ad4157429b856a1a0a138c271053509ae1358ce48563023c67342af8d3a1a12155c69d1d51090e24f8e4b1cc508ce158875b0466090c15742a985521d6c1558ddc8e7f0aa46ec473b8552375a24fc49f11750ace73382b28a07026c2818a7e8a3f026c28f8a7e841f1cec541873f041e29f239dca810e762a0a353c1630d4d216e04f896682af080c0ab41b38c3606ca209c831097e104a3eac8f512e9122e189896a888324bc3d08440834310340d042098bb6122a045c20304121e042c5403b811600ea36bc7c50fa9161e10182090f02161a35dc6d715050bde17b885a84172134353400d801a082a233c84908250dc642986ba86c311bc233435b9d823b0c1ad836086df0dc41b748f991f2) (q (ReplayFast.packedGroup 6 0xc5c15a85a3031203ba156c51f055902d62638a1d11ce1e4c2858507039e167433780b50bd214cc27785c4890f2a3453e84c70faa2a144738793114613fc47b848711c626ac4d7847314fe1714067810b1452125c28585ba8f071f2c3e68a8d14fa1f5454288e7114613fc24389ab135e16ec0d4849d0baa1c4c53f45bb951a28fc2de84cf00b6073c44285bb0d821d843bb46bd937229f227fc793143a1e0c53e84ff098e239c454819905aa1f2c23982290d7a141c24b46bd839e1af42ce83d493732a1409e838500ba1f5447387930f8e111c38a84c7143a264416a85330b4603ba49ec50113710ab649e88de85130a241564645951a16f43224a3b8b6617724ddc6c9163a1c72329c94713a515ce62a857318a519463288653153925be05d85168eb337ac353ce01115d19567188602885b29fc248875f085915065478425150902be6e482a8815302bc054869900e61502322ca8d147e1eac02d45c39c7e394a0ceccd7033a3362154c52909e627d2115cec104563b0a00bccd70caa336200ac0170026170a006c013002a00320b7c16f109a1a9a040c0850d120202122c2450551190e321864488870914322429f88860a7a144c443051119b63ac866c92ab1d6471548af8eb238a2135c26b12dd023e047896e850b353c142485b99c6255237ec30106fd132e2658a808b43168454445458a8a29f224ec51f137507f60d481fc888f2a1c02e8397093a111a34ec69d1509173e180842b07151656053885a8a5f272c45744d9810602142974481907a13620c4c61b0b9d01863e686fc808f175c2ca403d807a03540c4804700c111a624084688493097412440b5816a2a0a3a4c4dd0e9128e67188e388b7716ec33786c29463141c28581ce945b20642448810890f121c515c2d50fa9050e0a1853094532a1410d81a90e41289e4c583dc930f1484284898688b3136c22c4179947e137c3af85bd0d8105de0bc8aaf02ed25ce6ff897294472a0c2d1855902b617a2510c5391a651a0e34181ed0df2309a2a5c4430a95038662a80e118a527ce62a8c5313e603aa50fca8b065a2b341934a1b891212a231dc78f10261712082c365041e17aa07ac10501ea18ea04ec1e10139024e54288f906d2024c11d4a178e9a1252272cd2909ca34aa40ec2ab1d71096e6f98df504b6207232cc6590bc92856542845d04dd1c364b9894f0e1928466f389f481db03b40744a019a9a0a1209bcce112a903f609b80fc89b312fc26c49f59bfa25ca4f9c1e10ae509c6699827093d3145c0a149e391ce17c24f0c03f0add136633884d884e3379c6a482711ba527660a18d0a8f2f050c2d4454b8f2e142424cc54b0931275e71c89d59bfa25cc71241df99ae33640cd81df0ca90016002850493a7352413849d18286342c68e49cf88e614f22d0c793141604921b1cec106c63b0a265c6470b42163a198c4cb066127262cf85ee8c0317fc30049c78cde19c40e749c391521732286ca83143a143236acd290daa34aa2ecc1470bb1164e2db85928bc72a04323859f0bc527065418a1d0b4a03ba238ca810c9611c425b49bb8a021da453f487b998a21ea4dcc90b11bd26d63398a82816b287405a487b8a3a21ea4c3c02b0a96261a43dc14310f6026a32ac6550cba074a4d9c1df03a510165078a8287e710141f945458a1611b42a24997932e074a40ec81d03a52646418890111bd085654281ff0429261e22184990f2d183e307849891c723a441888d38a02212e48288de831b1e8c225409b91a6026c0c642339096026c46982329103234c04d88808c03212c300466d909619b2250c84b0941024604d80908bf3026c46985f88a37026c469851a8a3b026c28e428b8136234c1454237813608da05dc09b0175050e469814288cb234c04d84648c53234c314400b91a6002c67d8d128887238c221449991c612624b9c84b1c2525be4698cf892ab234c67b475990963852268c90f091a2012198c4d106620fa2243ca8d0b66262424342978d9e1d62136c8d31096026c1368601125a0a5a1b1c36303be21ca003c0071535250e2ce86d890471e4c411430990760c22496c94f1bbd238e7878a411e21212e704884b1c15149e6918526842716fc520897304251abe1fc84010d5e2d944fe477b82b61dea469cced0c3633ba393ce391d6a393c39348d1923a3ae22fdc7cf0fa2073a291c5fb0a451756542821b019e1c820f7c50b0fa207ba0c0c181033e17520fec21b027a080c046842503f9061e0c381a30ba922ee30d8a8508560b1a44bc09b14fe30fc4388236911b22645ad8896870f01741c34283839e24942f041ed81360a0c4a1409b9822304c0f6809b14fd05fe0bf81970ba921e639d8dea8adb21144694283850602ec2b68c3e90c32a3c17d84250e21208e54488e7083d08263e682088b9f083c0fc4487890e2d3c2e746f38ebe1bca410ca7d01aa172a37ec50b0df91f961388d331a911c9e4ac8ea285631c9c4fb411f90c22a2207ec11f01f909c6158827084670ac411945238562148a142c2b10509190e1588642848b0ac4122426d856209b214bc2b1052d1d4654583f905ea0cb23a5ca370ce627da393cb3f14011b7e28088ed11c51a5603984b50d022a0a345c7c7150d15761d6882087d717ac2ae854301ea0faa33fca83098e22ea335ca85043207c21fbc3f7085d) (ReplayFast.packedGroup 6 0x1d7229dc221033503b65418a0d0d7503a629d8a8281cf03a407680e708bd06165408599111505de540813515160bcc1cb832b02ee0d440c24a7181a61832537cb0d0abd14ee260853a94db152406d856294d72a2c2d28a0d0dc106b650689fa80df01bc0d64a698f02151a533c90114661eac42387b28b2316945068590870b01741c24a659222211c4994a6395062a245078a7d0e16131c33f850b0a0e0f9a530c13f0709297e189831507c228524f4ccc5150232c42a689e894bb156c224405180a20cfa39cce471c8a1cc439c8a5b916222e454e491b951a103448d4a598e6e178a1b7c07f00f601f41b748f78f1623da52bc209077e073a389ca7d11da1c4a529c61b03520c82510c673146a0c82505c5351c3925e62128a848b4328844e9459795122a1c4738a8b141626c441185a10b2d034648080d0922b24041e44745951a074422f8978868324541a045e18f8e240420787a30e8a17821e0c901078129467288958949b117c546400d801a29f21b6c90506d923ee47d8a8285f30c7c0e7803905f1061653e8185094e0b0c525c0710155237642388dc823f2a2441d811e948f28343568a02948b0edc24148cf941a211c4674a4382461dec0e946df950e1f1c1a142418dbe209412043cb9a12348c1e54645951a27143224a3d884a25fa510c1ed0c2a333409b8d0b08ca28845414977903225da514c90f09aa22820bbc1771501289e18082fb13f5147653f8c3f10e2147248cca8f05e60ebc1c542679b92099a37bca89107a1bda462c307123105f6482817c8337066c2a68a808aab138c2aa80c68bd32a0c50685e8886f10dc46245798af22a2a36fc777104e09022a1ca7d11ea11dc2a145f1941617c225ec0370dbd102625e84088be31ab44fc436b91ce00dc2f8436786ce0dac461405380a60c92509c379052d1c6e4ce856887a7128433b41898aae0f4a0adc15b03121c6a38fc71f150d27364e181ce914f20c450988a71045249e325858e836f283c0db4597950e1e4c5058597033211bc35689268e2f1c5c543406b914e01aa2bcca1d0af11436263850c8af32a2c4d8857887672a2c4d8859b12560eca48bca8d0242245a035c8a305aa11d4035418f831e2a6a2c5c1350b15270e54387cd04e926ee4188486890704d424147f7951a3ac422987f6937300dc0cc49b580ba0e323c6c78d150d26be33182a293573b442904979822e245a4b6c117030501ae03584b692af255c760494789b622524a2cd09128a274a49ec31f11ed240e3d6889480ef29fc06980768daf24bc36b48e993fa2d944fc48e39a660a123acc73b0eb116ee0f685ba9193137c36243b187622a3a44bca7d1852225a41cce010cd91e162918539150519be54185f90cdd1df62798dca8cdf14e429145bb8a4a04da0bac17511921df22cbc96d0add15b617d870e816b20c405a4405811a20fa133cddf09e618020facd09128d05f626f889a8013240c51e8761001102d6543856d151e02d41d88597150a2a3451f817d080a25fc3398a8282fb2a045458397150a04f454685bd147e05f45408a8b072e2a1409e8a8d147e0e8c13387d3006e07d44bc8a8284cf0e8c4738a8d0b7a19bc133417d94fa16ec3e9817d0f9a07d45138a828b772a045458a8d15062a1409e8a3f141e19cc0bc89fb14fe0c04046870f107e08942dd46bd8ce60f722ddc9010b7519be18f850b1321165e54689b5105115b62b68a8f14fa23a44e683ad0cde24045408a7d146e23a452a85971322147c4da8405150e2a1409e8a83098e16ec59781050da21b3c15a466f8742165e3e38a868adb15b42cb8a37136a10144fe459794aa2a3c2cb8a8b15022a144e683ad15fa240407788390fa62a1c540883f044a26d451b8a830b7714cc35e4597939a2a3c1d68a8f14aa26d45058a8715022a14077883f044a1e4c2dd8a82855b1e144a6429f811a0ab213ec29f04f915b605a8a8e8a83226c5a58898819b138c06640b5816a2a1a077c51f011a055a05aca81150a04f447380b515160bec1cb83b10a8219bc48087c715160e5c5418a0f11ce237c470851f01de238c53e84c7099e142c2cb81cf0f121e8c2b689ec81df2a2c17d8a83141e0eb41d880ef056a0fe426286d1064a042433985e88cdf0e1448087d3151a1eac51f85bd0ba223844f6459795061b3c33785970bd1238e54281db107e08940d9478389860d921fbc31707ed03be20f831701dd1d0e07985c48e83073c2ce84e88d93243c3a140a9918602a235ec72d0569107e26289c281df1f0447380ee824b04940cc841e8567393c15945f78e7e37aa20ace510565027604e8414835b06b42fb43f78912202a106c20d07ed16ee3e388e709ff240427f85338b621b3c4dd40b5816a2a3c1d88644816b2a3c54080b5027a2a1205aca87151e0eb43e38a83143a02d44738793076215045408a850b762a045428203150628743c981f9011a20fc11285328b7729fc3af890b11be147c0ed85338f8e239c48081b309ff0ad4243c8a90e810ad618b876709121f020c4cb1d0d9103be24481b6816b2a3c53e8a8711ce15040c487d3127a29fc5788a8111ce1f4c542813d0762263c53e8a83098e1f5407780b483132a3c54383b10a822a0454186bd06020c4c57e831505f6121c17d8301062a0c4c5408a85027a1e0a077ca83143a22a448087a3101e))) (q (ReplayFast.packedGroup 6 0x2d6c46c459394b6391a1c0c8f5070115261d8838a8a5f26c42d2888a800b037c33280050335064e0c98a9a81870c7c061424d8976119a124c24d04910dce1b989ae86bf0ec41c643599362156206bc0d706b20d7c46145138bf6240440244e1827e12aa268cb490a79123e3aa859282b325e41134107820e056401084cc88fb2a3c09e8a7a88c729fc24884e088af2a0423b873c858b121432582c4885f266451d4421951e156c383439d951e156c255436d89be28fc1b643858cca26cc0cd435d94fe1244487875f09be0d721b3c847018507d60d48a8319fe07d2103c207085d0d860e787a305050c2e50e86d3117a26842e942998ac2000c391425d844a0ea211ec05d07620e2a068c2d50f3a20c406841d58e5a0c5a0bbc05d06fd057e492882282bb02040e740758d5a2834420406d80da01d42d74159820e09420a4c7d302d104ee29e813196921712081c3971231039641d85f081c7108451b814480b7016c54340c994fe089426f8548818728cc1858b3f13ed016e4e2884712022a3c02d847d09a21f443d5807b00fa030c09d80c3108e2404547805b09a229f423e8a850fa21eac5198a4f14922954064813d02962a0424788110dfe040c40b81488193038c5458a85011a1eac519815901c62a2c542808d0f5628cc10f86ab02620ea45408a83041e11bc0ae80e500ba1f8c48c898f01922014231837f062e0e74315872c82bb123c4084159891e0fec2de88110dfe09741ce8225017e0dfc38788f90752017430d820f01ca2a0a09dc51311c2032435188eb11ca239c4088a8902b200242de815d14fa2a140468901108e18ac40b8a7d0f5628cc309874d153a04ec18b86a9132617044c08457021224840bb859f1505056648087ab1022204c40b884711c2239c54488eb150a29f40468a330dfe14bc2de82250e9a18fc09d83170ffe07840ac8a811302115c101887d1042248c18089210c36008454586b904a1057640988190fea2a0a0a4c74d062e04ee26b84451141039640b84b702920c5c26b872d1142057c22240e3950a28cc49080e502961aac3d5813b12422a1404687ab1466205c07184d7114204ac222823d0d8a0ea40ae8a6881c72064071413b891e2042072c7ab091e16f440886ff10ba205450b40e3862e1ad42da89808187211c4808a8f00b611f454284d114fa1f443d58a3301ca030c071815504be263c4088a4f1492295440b87dd0fc6075430d813b0f56201412e8a8482772a2c09d8a85011a135c450812b088a08f4362815f080a0ea40ae87810b1904ee490813b062d09761b085bd15020e7438841d5950a02340ed85db1501016e547847d108e134453e805b138a2a1410d808d0fa21eac480807b00fa21f4540846f03aa2b7421581fb0a26238410780c901ca20443f1814914ce0c5a0eac84709a229f423e8a85011a016c10d887d150211bc54189c50fa21eac48088f903ee04fc107848f0bc62044533831680b711f4542821b108e24542688a7d011a1f4451981d700f601f430d87c3035216845418a8b151e016c215841d084625c4289830901922a244e2824f0f56240451988471022201440d895d14ce128c18b81e1058609741b3405b950a2a3c23e821b0fa21eac480808d080a2a044e285d9138a11f4542821b151e101404681d7034e28cc2d08a8b05fe211c48a87d10f56240410781d500b6083c540846f150a2a3c0eb87c3108e1f443d5890104f2203c40280e30192263c3f1814914ce0c5a02dc383070a0a64540846f151e052407280e300b50a6614c8a67062d0a66408880f0926123414c45d9894a04fc0a5848f1022040c533831686cf08841b3827689a323b4285898e85330a64063447d8fa21eac4808a33108e01fc03d807d14fe25c44338883091a295423e89c514fe123454287ab09a220443ee87e3062e1dec54787ab14661b7409d871105e617641ce477b86c22a0232ac9590caa39422d0c5a1150504ee5458989130204ec2d646dd860224843888a8a88fb11f453f44638b6a118c22b89dd0ef5016e3d5880514661b741b085b3150223c402d83010e1e2a2a23eca2909aa04a423e4977835a2a2a49eca8b05ea0942491c8d71266238428f86a30999094654581d108be094235fc5bf02421afa113ca8f075e0c1c1c54183844e013c0c1488195160e5c08344cd94fa0b0c52581d089732a1c53785c6896b12e426684b490f707b443d409b9102026c54045738166029c438857314fd245627189148b4328344908a5284d709ac66b808f045e32cc6588adf19b101ae0358a8085170a2c2d0471f8e3e2a021fbc09f07ed23de041893c918b288c54545918b222a2a453ca591501118e2318a8c908723145464837948a2a3a411c92311ed056e4bb8a86828f051c0ad458b875e162a241c483151d0836172820c8e9320dc3a4441f883e2a22188c82315110056007801483570c440d58842908327fc5ae89f880df0a9c0374555844a15523aec8a715111b5e42086d6807709ec01d47238eba391200ec01d0032066a02fc8550e45016602c805f067d29ee4e2853715190e3654784ab15ae0e32375ca8b1242283437540af815e2a1a21cc421087126f64de81e693d307842b0487b90f627a253ccb6313ed29de45b84aa94eb1f4c1c24a73951a0d24569834484a3094450f42c984a60b223aece4712a6) (q (ReplayFast.packedGroup 6 0x198c2c944998a0a19ba1fbc9af132d0d662cf86408683374c4b489af13fd0cb624c8ed10a110c9e04f80a7016e1652181c947150d082e54583030659032e35188e080871f14105402f805e010c06541398f9222ba009c1531509003e5478013001e04e417f41b7836e2a2217cc6651a020f2a0cbcdd3134505960e481cd018d05561ac8a8a822b14042d340ff80ba2462042c4d71295020e0d888b680ff37542944039844a07c2006ca85010627140068a7f09221e02006ca87010a01fc2de892f138a1e9451a8981032e05941298039060e000436b83f70f162a2454583f906aa1d4450f832700ba042454183f90b7a28d418389790ce60a5c006821b121a0a9c45b80fe801b25e43fa86c3044a138c07f88b702aa003207fca8111f207e453e820f08ee0f3a042c07f0b7a24bc4e287a5146a26040cb816504a600e418389790002186c0d781b103520f3406788b715062a1c1fb878b0fea0a5c545892504ba1b0c1aa805d072e083c1938109079e179c3f081151016188407f407f80fe020c04282f880731e94497807f010a00e43e789c514661d244808340887b28d421e47df950a02343ef4a23950a07ec56e81f684171e2c10549a59d8226947614a17907225ac3364a1183da215465946f1998a1bc24ffce531c7a265e35388af12d724b46f348d3841e10ea1c0ca87006e0e040e7485b91da234a23dc47b150d10be54685dd085e265a0f6c1ed026e216c4b5851693f32a0c29c87e48337148c0cd879693d304dc3da80ba93bb2a341d68a728f6326c43d844578e6e115a4e9c20f08de1cf24e7c5170f2d27063c988e70b8d21264808849114126ce424867491af240442488d689f3240427c4975900e0c8a484c5071211238e543847711da14f23c2cd1d11c502ee05d813710b625ac4b746f192e6333442d8855196625ba2ddca81196215342dd46e98c521e1215fc531131218b43328974824f1ba4093812b0de22a7415f85c8812325cc04848af9c0622ba4aace0312a919b6701866c8e7f38044aa46578e7e195a4d7c73f1bd91cee39d865693471cec6f6426b84d634324ccc26b1a1d002e135800a811f023c6864989811e343a298c08f0015026e04d85308b53026c2d445258136342a0f6c1ed0a4918560f68614817702ec2924931814e2622247c9c7091d0bfe17f8a8e8ae315c42ef4781810a1e021b0c5fb06c123c652e8a8e8a1b143454145b9926216e21bac5d706e9056e0ad8a868adb15b454746c1908a1b0225ac515096905660ac8a8e87030e04543488b94e229f2068c0b701a110be2178a8c8e9323c454640c9843e0322202c40515090fde04383f6880701fc20144c589ae131224bc49714f916d648285b48b17162c54746718ce21d22232ca7f187e21c42324155827a055444548238f96211441149898ffe167c2fe487b94422a32420c92114411e1631688408ad7080c43d42458ad635043c28d0f048a280467f83ca92eb28041224841908209124b9c0bb0c29199668a85390cc90ae626f8a3f057125c604787858016343c316451b8a361e12133c267150d19063208a8085bb271416e495980ba06122dcc5b911e118f608981ce868316cc08dc62b023509664e2863d04b2074a123c24712220d024a3c31702621c1a4a1c3170f19249654585491249200e401838a924b26042e883550659014e161880300a523be543855f0a7a094c47749138e62179203bca7f011a086c03b47358e6a179247bc8b711f1100e042840311ed236e25b810900ba0c9246cc4df120a2252454c475096d201602e85c68b2b2a2c50689210dd6074c5a485948c5718ac40244f98f8e0ad2262c4c50da222a427c465d950613144e0436394fa11dc08e401d99ae336400e865d06c51c3638689f49193147c0f8448f839e1664247470f951e109453b45ff93ea25cc49685fe8d071d7c2db827e8b3729fc482823482b723d40ad4027804e000c03345719516166c2b8878b039d0c8e18b8323138a122437243ef92160fba2b5c08f04d608bc30a8cc50d0632c217fc2ff0e1d116622c8a7e892f15ac24b48c38c7a2cbc16e4435841e07da208c289085609f21bac5b706e90bae10d83ad05d6104421a44e795061cdc27348bd890a12a243eca37119121ee09e84a490ab33142a686fe90830f2c500481799fe0f2a326ca8d0c9a0be23f1c3a707562a6a018c8ed006112d642a84b48fbb21ec2d447d192862a2a141c7a705051ee64f4872280c71eac4e280628b27164c72246758f56244a130ca8d04c20d44539465b922219d449980aa8caf195c32d892d1bd51e862d185ad0b811e0648587a50bf620123bdca8f076e0e7228bc1ed0a2d18ee31d8a868e0f2a1c18b89cf105513460ad881908e613420faca851a8207d44e946ff999a04da142ca01050a07d469f41a1941a06844678a8c85eb0bd448646c5987e0fd461446c192021e8c44a46a98ebe137c36046659a4234da2d6c99d13462a72264c5b112e90e166ef84f3142108d653f875f04690c3628f883111fd0af63aa84c8830f061c545424b857a0e120c3c109061a2d8c2d64181951a1e840c38181049512e60cf84b8800f391472382d7000e296a31fc8ed131d18ae07c880e8be3137c48283788bb3074c14b84d70d95174e29a87b88b6b21244a3415f839e00dc0af45af9c8a0b5c72345a191b6) (ReplayFast.packedGroup 6 0xe416780c9108e186c5428a8f084a2a3401c81031516080c0a58a87044e01740b487d3004e239c1868a1d0f261c5c24380671055009e5428a8f084a052c54681690fa600e4050861b0406137c18383af121e2a241f183cd146e0f643fe817d0f5a0d2442180510b7e1afc36182250d9e024c04a802700aa0b42064c26f0a3e055a033c985028d00e64238a85151e10940a58a8d150e028426f822700ba243c01c80e3151602845428a8f084a052c5468a8109be089c02e8307075e243c30d83e3079a28dc1ec87fd02fa17c43d683491086014418c85bf0d86134c36782970dbe000c5448067120d00e601c88f90a3e023411280c90aae28dc13a40399502137c5428a8f0296243c0f888d30ee200e43398a3704fe1b040ac814508ea04b443340e3950a038c28f808d02ad038e54085a5150a2a3c212814b151a028426f822700ba243c07b8a85151e052c2128a870142038c54382091501038e0718a85151e052c0508425151a2a04113805d02d21f4c107861b150e0f8c1e68a3709da143c2f884ef052e01cc17240e38fbe261430d84df121e010c07180fb04fd03de0f888d30ee200e406480f7146e09d636089c702b103ee2db886681ef03dc07d858c82b3284c3ad40c9921e146424680c88293145446b40cd8f5a2362050c149019a028453f82cf15022a1410f808d151e0c3c0a584250ee20edc0d8839d05f615e4543414994fe0334542808d151a2a1410f8a8f061e052c2128771036223c2066ca85019a1094547411b92b6099c30240cd819a2a1453f808d043e02841678a810f562a3c0a5877106d2186c1078149147e2a1c2bc82fb106224043e3811a82931b3c4e440cd951a2a3c5428a7f043e02340a583690ce60284507820f059e0334545885f1502197451d8226819b2a1453f821f011a052c1b4820f0ee2186c05082cf15022a1c0a480ff093e1b7c04384c50a7e1b4406d89db0bde03342cc82c110ae216413a41238e7e25ac2798960814329fc542821f011a2a3c18784250ee206c41f08421151e02840068a8514fe023421282cf0ee2186c54089a300b6073c2cc833a814330fc53f82cf196202ec5478a85011a10943b881f51c3a25cc4c4814b102e0a14353821f02462a1c5468a8b1b92374c1c28e251a82101c29c8cff10e23454540836907c60f3407f80a1185216a429182670c0a19ec44b84531d3e3ac41228657094238c431b86030536105434388d11d923b444c38e5b0fee066c7514123951a2a1453f821f011a2a3c0a58369041e0b3c54084250ee2186c287807309da1b3c2d28547141a0ebc1e683e107c624040ac870900ba2a1c3e984ef11de11d41be8b15041e1eec091876685a70b4c16c8a9a8593391472382d705be1eba051c9e90c05028605180a1059213f20cdce1d1512256c5288e451c8e254c30182db0336099a032c40100c9129e00f802112450746253896d03a10dce120878c85c319e42e1868c83271ed437f418f8326000c0c7409181761ed404842cd951201c417082cc80d72a04035859f06e6190208dc7b302361ca43df85489133183c144402b80561a3c48484531d5d21fe751887e8e47377c334877d0e75063e7228e470e460b7c16b818e8ec71e8c3fe40cd8ec60b544888b4b019a2262346c2e712d2141634388d10d223b2414485210c1d0d6654085610a0a0d62121ce4f048518263048ec685570aac346491d85563aea484c91d0d1921fe48e8eba8cf738fc72a46379c7a19ea298c5310c6d002e00586368c5318a431b462d8a6218b2408c00b0c591a4677d86908c233bec308460f9df6183a0a3c1471515019647480648f9f251c54542838506073a2f0c84d0bc1134605b8930826b1f3c4084103826a040a21ec4d1150d001605d800480bf141c02f441b887a2a32103c41d040d083620d820c907b20f4484470390fe2a3a04dc525013516e62dc8a8c896b1a0425a40d1814a0342292c1ed0a4915563d689dc868f1c0c1a3454b9d921484751802b0fee152a09bca3f0aa9041e41081068123024409b47a58d6a1e940e9480d894219e2330c7a3101914162b086610a09240e5438dc914552036487880c8e0729044818a7283ab28fc38181d4828f168c0a38558902324043d188108013272c004470791da1c1a0f1c957134a078c1ad4a459852146a44ac4dd112924f61f487c08f0b345429c878487ff037c070893c872b01741c542e588ea23ba103c39507fe0b941034a3b80ba1b7a3accdc9150e377c27987588dbf2a1c47386de9457374c1c2420d87360832514cc290cdd1396272852292d71cfc4b58954943f31542c18c5293ff255c4d28a9c8d4f377c2fb86a68e1b37546f3870c93d318044e0c087013e096a059c0b3016e096a032ca8d13fa1acc52080648d4f1a9c3be83f68e87270454340f981f21d0a2aac7030aaa02c2079c0f901e616224d9c52304cd268e51f84dd1365232e46588c10331265e1128702928f21cc37149258bbe1b84521480b906228aa3e4ca3307b91f16507883510e91e963c889628287050c4fc47818bfe38923a8cccd13d11c0e51f87028d4726b425b4663847a1d9a275c29709d6074a2f3c9f512a906de5448835036d14162828560827317dc09c45959c8a0b7c72343f79ba60fda002c9d9000a14920c9ce451c8e1ee416f82d7032514264ec81428a0b))))) (q (q (q (ReplayFast.packedGroup 6 0x15a2134ca8714fa29fc28088470c7d06364828a8f004a19cc38882f30de62a320c0ca8509a61c440078a8f05fa175208fca7d11da2a0439b8477083219cc544811f098e283c3c787890a8a0f9c3aa848f025e201c27d84ea826333fc684411d8c6e309c53e847f0d1a02bc3ba85231c8a391c4a980e10a7617e2086c8931149042e4238a0d09a6260c03d82b10cfa1a044c5803706e2223c4994101908e29f44768a8b141a1c4c1de811510b60dbc5478a49149e1f4c3e58565006e262c09e859d0642177c5198a25151a0eb41c387d10dc21f640e9871b092d03a600a8a7d150e2a2c22b88ed141a2a142678673059e28dc1908a8f125604f401b842d01d207e207cca7d150e11b45428a8f027a19cc0bb8725032203b40e940e98ce610f45068a87041e03a40768303105611b449f86ad0976259a04cca850a0614043ab4097941a210203ece451c8e16bc16f843e80db256c505853e80c306440864015802a16dc4f389ed13de2a142148a83150e29f4547806115021cdc23b806d05f623b420c83f514fe086c04c8503093a0c3c09f81530a5e025c1fc82bb103e2a342dc807c813329f4476898e80fb00dc5408477119a142c0e7807d11b9025e53e88ed026101b65418a7d00c22a1c22b8a8a80c300542db8429150a2a3c09e89ef150e29f4476849d131d00562db89e713e227bc4ef842915062a1c53e80150d9e018438e8225089e1c82030ca810e6e167c2744015950e1f1c2db89e713da27c45418a8714fa02645408015099e240426b82c1062e063200aca83013229f45408737151e025c17d85cd0b6e279c4f689f1150a2a1c47684cf002a04fc0a881530a5e135c1ba810100061c7c1bd8131073204241fc82bb064a0cac129824f01f222dc067806100da23745264101899e27b408e40158b6e293c5248a8314fa133c54388ed01322a0423b8737151e025c17d89e713da27c44f789df150a10a41bf805d089a238c2b7824104a609a41fc810d0a16233446482250e5a1b1c455848f079e1ffc1a481d30b7e2a340b18109105a0404085845b113e005403985e504f6296c15d82ca823b2a1c476847700520b02086c11d021904c65318a80821b1c940e94099812e173454785b713e2277c5428429150e29f409e81f9041e03a4430847d09f1025e54387c7151616dc4f689f113be2a0c5438a7d021a29f45438a8b0b9a2a3c2db89f113be2a14214813d03f2083c074858d0b6e277c2e68a8f14fa27c42148a85027a07e410780e9150e2a0c54589e713da23b42678a49149e025c3908225030211cc098850b01322d240bb85c5060e09044558a8c83032a2c54384b903a605dc18381808b1b19142e88706821b2a0439b847713621694535858d09d6043447145d1860e08f427c444f8a0618fa04cca870a7a15bc120878b0e81025e5458a7d0a06026404b8131089e05dc25c45cd885a29f22a1c307047909a653e87371512131c2a182690b9a0404094822c89732a2c54386e303a61e4425c40c5818a073a2dbca8714fa23b43e383a08af3052c07f44d789ae1b444a5438188ae2a2a1a4ca87150211dc1c083490309159e5438a8108ee13844da81850701159653e88ed096a159401b84970b3a1f6c3ec86d8873f0e7c545454b8d3e0f3a098ca87026229f212bc41512d101f63d3878704a61ecc03e413188e61c943778130810b2a1c54084770e6e133c27089b504ae0614238803703220a5c04281d288af115c540441994fa12ec20c452f8a5e2a0219dc33b1d3914fe3028654882b28e433d42b39c6218da051c2b301461052290c1630ba110e64d1843883a3243c42687628047040c547401f803e008c0e8417d908e28dc0be42e18a02169c54284d305c112f648288470979134e4be8a8485c32a3c1db814b07062d7c3e9885a853b2a3c1db814b09a502767578a8d1d3e2a2c14e809d13aa0b82282c5670c9622f227ec08f0c5901f63ff84c480f701f403d850b006913be45b84d38ab60e0a223ca8d0a16141c2468447039d0c6654689a303de0c62246c50b0919131646d864088ff18dc34682d90ba61dd2230c46108fe177224fc2930522031a246c507063d111e3d3841a86932a1c23b85db0691102653e85070811108622a86a31539101e344868287f72424468854a870b33145408cb10a9a273a1a7c70d1c49037606e834e86db2a1c47a8473087a111c3e9870286b30ddc3aa43498bae0e02070c0e1143e1ee20aec901008623b43e384b302b90b5e7228e4705ae0b7c3f1415d83de057219dc45312bd028e05187b880573a7c5458ea3123a1fe4290860f0056104218cc9c50b7a0e9218aca37138a1eac2de831f13010c4e244890107f50b9626e894a85b338c431b8e390cf61a32168c61514210b3e3398294858307bc24742ad90a617d214dc8470e950a564238a3712fd09d651b8274850b28dc1ee4275906a27f2137c0bb0d8a07b2113c5170d8a25ba0c9c6150d8a25ca0b4ceb1151a2a2c74f84530a0905663078410828f2a140d2866a828b28dc44a414190ce18e2096ca810e72164c1ac8667115103ee1a7829514e5038e189831501c62a1207bc75f0559038e22e81f2819324140a040a1895e1b7a033c19303d90156422836c80a3278434c403990ce1542013ca8f0072009c0bc80a080732a140d4861e804f2a1454784250296) (q (ReplayFast.packedGroup 6 0x1400a8ae7035e06c42ad813d089219145454005950a29f454388ed000a134c2074005800a00ac5438a7d150211dc4768a830e6e106402f802d151a28cc1df803712021eac4e2805b14ce0e943268a2d063e16cc0bf81d2805b2a1c53e8a8108ee23b45418737083200540d281a70ab60eb417989b5079e167c2cc803700c228c400084ee805729f454388ed0056134c207402b800a005402f81a5034e156c0158a8d150604f417f81d714fa0ff426785bd074900ae1cb82f3071d0016542800509a60c0a002ca83005a29f45408a87108e03141df800507620eb4223863e800b29f40168a810632005430d8a83146e00b45438a7d000a07940ee804b00be063447682f3010a156c022849e800b396c53e8a87150600b422b8e9f1c3a372468a8c270c2a14e42988cb103da262417c864315023504500873b0942017c0c68c3f01fe331428b80050ca60fdc15982e71ba60314768854d002a186c51b84d70e6e11dc53f84cf11da33fc1c28523015e14a4712841512d200ac29f826d01be038450f809d05e60dfc02d82de81ff2a0c53e84cf150e00b454080c5077e00dc42382b1149e005430d8a3709ae017c0a5810b01fe0c62085ca810e6e2a1c0f5847711da238c0c882410ffe22ac31284b6818b38746e48d15184e185454185390a6200b465881ed13120be43218a7d15023504500873b09423b4454384571d3e005430d8a3709ae1cdc23b805f031a30fc26788ed1cb62a3475883ad08a60bcc0628cff1a12194c6e983f705b238941548523070a16a40a580ff143e064411683ce805b2a0c02f810b14fa2a1c267802d09a602642de86dd0e91042e02f8a7d150e23b4546809909a6103a067c40104a1017e53e8a8711da2a0c00a861b151628345428457023a211c07c81a5034e0134546803309a6042c4bf82ad00f624ac03a8a31021a017a026c9210a2100ce2ad813d075a1c0c1ce848b0396033c02684a502da00ca07cc0150c362a0c53e8a8708ae2a1450688ed099e0b3c51b832109ae0c0449589290d5a28c401b80f8823b29f45438a831516115c5428a7f14fa140454388ed108e2414452810194fa14045458a8711da2a0c00a861b108e0dbc12686ad0201031e06389f68233211c51b84d314f20a52074ca8d075a22ca06ec52319fe0e12063cb6313f9005600a8a8281330bcc388404985a609da00aca7d150e211c31f8a7d150e23b40248a810e6e11dc20c80150f8e10cc0f58901023a211c54285010a1629fc10d809909a6232409f807909820bbc2be857b025204641e1889a813329f454388ed0f8e0e8203cca810e6e201c48087c7062e13e42258b150f460df40e7859909f501264238a8714fa18fc543811d0f8e29f4476809909a60e8200ac01514fa2a1c423863e805b211c1584015823a00544238a7d150e23b454285030a02142c2838a7f043600b4540873708ee031c26988d5119a07c409f8807009228cc24683bf0506073c0ca87190f4e138c3d9895d0ffe074c320858305de1a9406e4049805a29f42808a7f0a062a3c06384d3150a047410d81f1027e054446688d50a16141c0748a8d05e62a3c1d68a7d150e29fc4768a37009226d42ad8079093d01265408737150e201c23b84710091037634b89fa818f29f454388ed081d031654087d30f9600dc459875512b101262b78185018900be54682f302ca01240178744805b04745428a7d0a0229fc10d85070a16140c00a884701d22a1c04c818101862a3407e8a8f072e288c20e842305e60eb43e381ff14ca22cc2ad8079123e031c016828d13ba037422f411d908e2a1c53e863f146e19cc53e8a87023a135c48087c7099e211c47680e90a162a3c1b18a810e6e11dc091848d138a0c4c16082a107a1048e00a8a8714fa23b408e80e904d20c945478363081e134c72d8dc91bbe3504613861505a226243328a0110f2140461f8a811962331428b80050ca6240c09184571d3e153423b87371da213cc68a85390a62110c3348839146e19cc26b87c7151a3ac422982f305b20e1c7128e27027e387413388070c7612621c3c901150e1f1c47688c9044a14cc18b82b5047a14f21b1ca370ce6135c4768a85027a103c26988c908fa089429984f8864b211c31f88ed0a062a3c3b884d3081d0476543811d14fa211c31f42cb951e0bcc3e3871109a6168208ec015146e19cc26b80e914fa133c4238a870a162a3c1658a81023a16f424682b1077e288424784d311ba110412987ff064a0bcc3a4432588022a0423b873708ae19cc262813f11920dfc112805d0a9622aa08ecd411b92345461386150a7214c422182cb0b7626243328a010e7629f454384571d3e2a0400a8cb10a163b445478503146e19cc26b8a8501d2063461f8269151a3ac422982f31cb60c0c26988d50ee2331428b80050ca6374c4d78a1702b638741fb8e310239056e5438a8108ee1cdc267867311da0a141a4863b07321ffc1bf813f100e19043ca812f07be056a181ca7d150e23b420742df80ba0f42165c01514fa133c5478847150e03a454282cb0b7a123415884d30e220bcc3a442cb94fa2a3c0748397150a04f454388ed151a0bcc1bf84d3081d04c661382d102610ac603d80c2831b28dc3398a7d099e2a1c47685010e26137c0c68a810e6e11dc0f5846b06c61a0c4a5820907a212f436989ad149e) (ReplayFast.packedGroup 6 0x1cdc2cf84c91516178c27483cf03860bec09f86210c4629d402f4083835228fc30d80b109ba003418a831f039e053c143407b9b9200146ef8d4115060054542802d0352309c30a8cff011e1994500887914fa2a1c30d8ae7006606cc54687c701060b440fa89031ba625ac48088ed1cb62a3c09e875f187e08942d8842d1da21b3c0f084f309fa110c33488390a7234541e68a3701da24e4423843713be02542818105041e131c274807b0b3e32ca041c74d0ec216c454786cf0c66184c31a81030f822a2c40a86bb14321e8203dca8b08a63a7c5448e1d07fe38942d489b31d62387415984150a7e0b9c4b483fa80672a1c0028a85002a00b45418ae714fa01ec54782fb010602140198a80810b2a3c1cb813d07160ec427c4033899e00ca041c02d150a005454181a90c3628dc26b407b95160054541861b14fa02745458a87000a005401683e1150a2a0c0d48a7d151e2b9c30d813d00f61f1c041407b946e01ec396820f044a0da428188470c7d020e54388ed12021c1c21e866280f7130405e40798cfe28c2016ca8714fa00b4269804b91da103a016ca8f150e005403d8a8314fa186c0168a810e16012c24687c880972a1c5428015005a01ec53e88f51506131c5078a8108ee1cdc30d82390962115c545872f151a0bcc5418a7d0e6e00145438409006707bc041402d802a01ec41a8a830c362a1c53e804b150a04f400a802d15c601ec41a8a83141e29f42638a8711ea001430d87c7120200cc49a840f012a293c524820f010a05342f588fb15160cc4084847d072e0bcc3b287c109f20fac243841f024e11ec23b87eb065605d41aa865e806700cc50784c7150e1e4c1b68703101601741cb88c480972a343e4848d11fd00ce4178702805b2a0c53e802d150201ec543804b0e16283c019402d80f600540028a83005a29f2025c07b151e2a14546804b000a2a0c00a807b005a29f2025ca7d150e2a0c540870b0a06115c00a861b146e135c00283a3023e07bc03c402d951e2a1409e861b146e135c50784c7150e0c340168a8b08fa13e436785b1020900b630d8a3709ae012c016407b950a001454180150c362a1c53e83f511da1f1c03d840f108e240451987ab00b6293c524863f09660c7c2818335062623cc22584930e660fa40578ae3048e16141f48813102a16f43a685d90ca20cca057c74d03a902765408737150e11dc3e388ed141a26c42d284e70a8e0ed203dc005150e29f41fa8c3f0f8e23b472d8e1d1a822a142798ddf1506005430d8dc9184e18545468eb1081e211c4808a4f14922a3c768863f0966142c03d8cff011e13f42218669094202145458e9f08a6027453e8005151e2a3400a861b15062a1c476840f149e2924423863f00f62a140428a8b05e6114c74f8e1d09e6377c6a08dc9184e185467f84fd088619a4250808f0a063b4475883f514fe396c544813d042a040c1cb84a505a20e2c10283cb05ae28043ac82b30d1a38c43ba409d950232c42dd84770e6e15341e58d0914021d6416c8e251206050c28b8237198a31546298a1f0af215fc1e840858a062a1c3e388ed150a115c0218a0d027a28c4252859d041e259c274852d066204ea03dca7d150e0014423863f0a16140c3e388ed120212cc7688a8f151a396c70e8a891a822a142798ddf1506005430d8dc9184e185468a8539146e14c426b84430cd212840308a8b00f22a04659810303da04c44c482f90f0a1d64159807a80f32a2c1798a870f8e020c29984c906aa021403c87550c4618841e04085951604f41cb825d02ce0caa041c901150e1f1c15a831708fa238c03c813f047901ee3298a371206389420a8969055e05a4030ca0d0d5a0c8202fc9b71279012e30d80ec805b2a1c19084f9004a0c0411e4025950e1f1c3834005804a001420b8a8e800b009426980051506283c00a861b04e900960168025150e00145418a8114fa1cdc38580150c362a140d881af0a1a2a2c204850b151e0bec2ad856706920eb41f68a8d0106000451883be805b29f4543802515060014540804b07021cdc3858a850cfe10245188a8f006e1e2401684031519012e0028a83141e2a1c0128a8114fa1c2c00a861b04ea0a1451b830109ae142c46a815a806712345104025804a29fc0028015150a012c0d48835034a069c547855b1506283c30d805f004a29fc0028015150a012c0d48835151e2a0c50781a7034a186c5438a7d10521f545468033085625fc03d8075110e20f202fca8b072e017c21588bf11d20c04074405f951e283c54280330e222a3418087c8804b0054542804b03522a0c53e8a8f027a2a1c00288f50c361404482802500c20e5c165805e80c32a1c00a8a85009606a45478a7d120a0094080405f8dfa1f24546404b950a2a3c09e801500962b9c0d881af10c223c43228a8a80972a140028a83002a186c14280f9141e0c0454582950e210116547813d11e100ae2158098800b001454740138a1611a2002ca85000a2a2454180150c362a1c53e8ae7035206c40d7855b00562a0423b8737008a2a2c17d83f900260bec1d6804b0e1d004e5468a3f0b7a135c47684cf010a0ec402f839907da298400988b70576093c132820b098a192c217405f95022a1c1e784610b3e16643ff81d3006e12dc38a875502d61482025c2a505ed01165418a7d08ae2a1a015c00510c2))) (q (ReplayFast.packedGroup 6 0x2a3448087c70096097c06588971116154c1a380d708be010434c408f951a0ba407d40718eaa04bc320403d811a087c547814b11f2051c0d3877a804333fc7188a8f0296043c3ef842b004e19cc5468a8b08a63a7c54388470a9a3ac40ff8e1d011a350448087c70096032c44581171b9214e468a862908862a1c0c9808f0cca280439d8e5b151e033c0568415021a075a00dca8f0856211c02783af011a087c0a5801b09061f4c01e8065004201c406989230cb6241424d403d811a035401e88210502045424d411799622084032410f8a7234545468a8b08a63a7c0088e5b1b922a1c54783af1d6207fc70e814b004e35041018cb119fe08bc314808f08861994500873b1c62049c3a987e507ee043409c8dc91a8214e468a8629088608bc047866514021cec0138a37151a2a2c2298e9f1cb62a1c54783af1d620234148828f015a0434173813b12d21dd47228e4702fe08841a285bf022e1aa4087413985ce0e0c459813b08460e444b482c90ee904d6547887902721fcc4a881ec824f32c42dd80bb18520b8461f410f8586126a067c6730a7228dc68a8dc9150e012c3e3826f0ea61f940ba85230f2e225c203875f04fe05042488533042e18c409a40ad87ee08b43f2401180222a34547808d004e2a041018673108e1be421586b312022a1c3e3804b0196222c410806582320a5444080ce80b31fcc43c81ec807f09c40f640158eea049a008c901004e211c54781ff1c3a02340a58a870f8e005467f8e3100222a3c00a8a870f8e24040138847041e080c02c8203196200547188cff1202009c42381ff1c3a02340328a8f151a0bcc101820f002a2a1c3e38901004e211c046814b141a010c22b873d007e11bc4c5887700e6043c1a98351063a0b0c48c80ad0856032a032ce9f0465016654585a5141a010c4d8873d08ea11bc4c588770a8e2494180892b021e21a443981550fd2237a008c7df0ce610ac0658059108e240454387c71266222c5468a8f0ce61acc10f8a2302420ebc0088e9f046632c4440882104a201942664059951628dc0634011951e052c3398a8d02420ebc0d08917063a00441c480590f85043e5468121075e245c1a38a41021e0182121ca370d6e284a119ca8709e6377c6e48d41045e13f42218669011e09bc1e58a010eb2043443c8e5b151a114c54782f3024215341d78eb103da0b9c3f9813b032225a43ba817f122e0d1c0df84df0ede225c215804a82ff0d4c1aa84c90531005654384f30f8e37244808027108e377c7588a8d03fe38744388a8f0296350468a8a370a7219cc11c8c3f002a2a1c01385391a2a37246ef8eb1151a35041078203196233fc119822f011e2a2c74f866508a628043ac887902fd00564b987df0a6210ac08c84431cb624cc5458e9f0cd230a4229801513120be4500875910f207b43f987e519fe1d4a11cc7c70d521d7c31885b1042e20220bfca8709e6377c6e4822f09fa110c3348a8f1cb609bc0bf4233946e19cc26b87c71202283442f873d09f211d43de422d84de1d4a102ca8b0b4a1cf44d88475124907fe54780271076283c10281ff085619cc47441ff83fe2a3c0a58027040a20ec50786ab11d2293c52487df15021f24180892f045a0dfc02e80a0845b1a2c1df8a0f00c61eac48089c5039e203c25f823906622a1a105c86707dd08160ff8205151e052c3ef80270d562a341d78a81141e28dc1ee83090b9e01740504205951e10ac0f88a8681431eec05041ff951e1be42158a8703e3239c207417f82fe07b608e82e713aa095c09d41dd8d02213c4fd41d785ce049a0b2c52302c904ee4688909027506066ef85f70301049e343812682b321fc0eb4127824e25a40ee8410827704c409d815883af050c0eb8eaf08a60e7a0f2c761066d07864b48e3912b60abc0a141d7855607820a1c81d0d1e049c144860f0262050c0eb87ec83bb077430741e1824e04c444c41dd91a204c20b4c7ed02d1075e19d8e9e83ab019c40841cb84d620420e1c9991021019e0338998829b05344cc41ad8a2e064628489f882b71dd420a853502b506361e38980830b1f941a040639202018a0c0cddf020a042c3be87f282ff25143f9416d93aa05b46fa80b309c905d603f878082db377c1a7416b8dda264c2e0412982523b120b4cec50659059e6a08a850c06090c3f68143024610441968ec50c121fbc12d86d50465059603f87811c71056e70e89d4829f0a5c0e985b10d950476718811c80cf185403382d0829b1bc44b9875082873b2c4d5413b9d921842098cec9135504a6751860a824f3b4434841239da20ada08fc8390c6d04763368636821b128431b410b907219da082c66d0ced040e41c86788203149429340ff93b2149a07ec5ff12a903e62ff8e2681ef27d471340858e220212076c421150103a645684c4803f13bc54740198032129a003c595000d006e00d801e81c72c04071409981322a3a070c0f714fd03260648a7e81bf119453f8c3f10e21492062c1a501f902f650086e90e4502765028a25140502464e384d6810719cc36787f080f7262c023405f8ce606b2019ca0f0ce609d2016ca370ce6031a00ac09105a100160028a83002a186c5438a7d150a00b457380330d9e2a3c0d987610e9a017c00a8a85005a00cc54181b3000a2a3c543807b120223cc03186210105017e540845708ee) (q (ReplayFast.packedGroup 6 0xc8c18a80af8896264c05783e881a716f44d1801b0e91033e2c080c38e9a1cd205fc0d512b900a629c8d1502f230fc05d87e515020efc2a68cb1146e19cc26b8dc9150e33140ba866f185223b423b88a7099e00dc4e288c30052006c1604031950e13cc6e48cc51a2a002c2218ddf0cd2064c70e8e5b150232c42a68855044e262417c89d114021f9401840bb8de233145408cb10a9a25bc4e840a1802233144b7854d1a8214e468a852319fe1e5a04dc67309ae1d7c04d871d04b5026e6e48cc50a7234540058443196208bc540854d0dfe262417c8a010e7638745438e5b07ee065c0f6885b00fe30a406e408f845e1bfc67f875280bf27142de8a350ce6240402d87ab09ae217409b8a2d03a61e640d1848f09ba1de2013c77512d2008e54782e70275005619880f08023005401386730232009c0088015150e1bdc544883b141e0ce4188802300be2a0447386730df229fc51b836f00c1017e5438a8910760ecc01b859680472a1c4738793107619cc5078a8f004610ac4c180e512821f3442880bf0add008e5478a0f009a2a1c4738793012e2a341d78673029624643458023072a06644028a8113861b3c2d187d7036a07ac35680610f622674213404f9346006a026c30105e621ea00dc05b063d0056013867300222a245078295150e004454488e7004e20ec5458673141e2a3c0a58a37083e289c3e3803300be2a04026867315162a1c5478011151220ec5078a37144e239c3e3803300be2a040a58579003600445448a871076239c0198014809b2a340268a7f0fbe1eec02781b680bf00445448a0f1076107c547814b0406008c41f8085094a265c546404f950e24043df87ab0a920c5c1bf880e8067023428f884b14fd006e00d84a4802b00445448a0f150e20ec20f88e70ce62a3c0a5801b06861f7c1d486cf14fe089443e4011802a2a1c013801114fe211c02180411256219c0ab4015804e19cc061804f151a004453f8a8f151600542c5802300660fd4543403392161f4c5468121075e108c2158203151a0bcc103884709be18e43cd83470a3e039c2e5860d00c900560088c3d12e632c405d89711a8237242218a8713122a040278a8d1516114c54782f31d3e009c33985390186048410c8e5b075e3ac453f814b108e241426f834706a60d44075808f009e2a345458a8f075e004453f8905004e211c17980c30242137c1a3835106a603ac1a68a37187a25cc65880bb12e235046e48443150e262454084531d3e396c75882e100be38c446c85f1185210ac21187ad049608dc08080330b4e26545008e1d0a3e06fc39d8685059233fc1e9819105ce0fdc00a408f9bbe1f1c1fa84f3185219a40808a0110f233fc04d87e50fe6179c0f68e1d141e239c0388295011e15e405040c3950e00440138a7f108e28dc0678041125224ac43380c2819f009c51b801114fe211c46c804f151a2a3c54580cf004610ac14d85a702e6101c43340cf802229fc51b8673047232c46a08011187a25cc05d898905f2280415f8a8b009e2a346e4873b004e29fc1708c2908a63a7c4238a370be223640be8e310a7234547588a8f129e1f1c3fd80d3085601c470e8cff019d034e6a08011187a25cc05d898905f2280415f8a8b009e2a346e4873b08a62a3c74f85391a2a3ac453f814b004e246467f80cf1c3a04cc4318804819f02ec3a987e5032e396c54780ad021a07b4173807f0276148c4b485a90eea27cc16d8e44818729fc354862f0b35025654589b101020824435402d908e00b2047c42b16be0252038c83b13c5017e54783b702960b1c1c18059834a069c2ad404f802229fc26f8847146a19d2026c847146a19cc35e88e708260dbc18f4035950e13cc70e89d7033500c63ac8058803719cc50780a080232a3c013801100362a0437c842b005e2a1a010ca31006200d200dc011011a009c423801b0042018c02680210022299c547814b08561f7c37c820f150e24044e288f306261f1c3728627100d0136061868111d22a1c5038a09108e24543d5890111e61b243e384930c66185c1e2844b066e036c198891307d100f6506804c8043006c0138847002228cc0108a87005f211c480805b0792154408980c28043087c547814b085600840d388f880430234547814b004e10ac45d8147007a0a7418089768037211c0088a33077e16f40178011004e006c1b3892f004100be4e289010f56268c2fd85130c561dac31987f48043211c02d843880370044013809715162a3c1db8179011a087c0a5842b0706211c48083c909c6127a008ca8f004e2a34008802115021be4339842b108e1acc00d81191515006e5438203003500860138847151a2a3c010830105e601045454021805e0082020ca3700bd00be54389b1004e16940f58847151e052c51b8673023200b43ef86f90f8e293c10784ed079e090423a846f052e01843c884dd0b8e23041bc40218022396c6e48a870a9a2a3c54683af1d6207fc70e808d043e052c0138d4115163a7c103845300420bac0908cff1c62060c01e842b0082080c0138011150e2a2c54780210402083c01e842b02962a341d78121030609841758207009e023410f808f0f8e193c14d802f0292074403881408083288c0d281a70ab620dc4598cb1024e0e44117898907961ba40c78a010e760f4c173813b12d21dd41fb8191108e) (ReplayFast.packedGroup 6 0x350454387c71d3e033c0d48769086a299c09f890112e9037610d8e1d15123a7c5458a8d1d62114c0f680d78ed20c3c0a980be819f396c70e8cc5029a1bc41e58a010eb22a1c2798dc91bbe2a042a68cb112de06443f989d5082a25a405e8879023a0b9c0ac853f04ce146c6148a810e6e2a1c23b83bf138a1f1c48087ab11e628cc189863f08961234518881305420f3c22884790b3e19cc2ec40cd9516114c54384f31bbe37246a081d5088619a40338a89040e387474f83f903520bd471882a5054e22dc47c821d042233fc1e58a010eb204341738687019a1dd44b488d10262048c208832d1d8a1fb44ad8e3913aa1fcc0678a81196215340d640cf818a2852066c2f30b5e165416b8802815f2a2c2298e9f150e13cc6ef8dc91a820754221866900ce387472d8cff079628043ac887903da1fcc0c885171962080c07784a480bf2a1c24888f280b3216c1de80368057033c51b8dc91a822a2c2158029001e32c41178011150221544b88443131215345278a4916be38745448e9f150e396c66282f308a6017c5af802915122a2c103842b002200ac1798a81077e015402c813f02a6023c53f808d05d602bc0dd81bf037a1f0c4ae826301ce0d2a057c0111502023c53f808d077e01545438435100e02ba02fce311d62033402c813f02a6054405f805f15162a2451b82f3019a01640a98151017e3ac471883ad08a637246a0800f196208bc0088a8110aa25c422189890a9a387474f8a871cb6331446c87ad14e605fc67f83cb14021cec1e9802312d21dd41fb82270321017e53f8c3f10e225bc67f80ff032228041fb81970e76043409a8023125a25a40f6877500fe017c52240cf81a62a32066c21b0392071453f80cd0e8d003e101813d0e22003c25282fd08b902fe1fc82bb05e902be2de8a371202016c4e287ab13460b7418f818c811f19cc3af82b9120a0b14121405988b6016447c40558ce6089410d8a7f00aa0ae426f890510ce155c12140359852216c61f402988562a2c543867300520bec4f384d701ae2a2c0088a871492293c04780d5151a114c7588e3109e6372466285391a2a002c6a084431bbe19a40c98e1d1d3e396c5408cb10a9a2154113898905f2274450087e50eb21fcc086815b05ce25a434388d10262048c208832d1d8a1fb467f80348143135c2de89c50f560c8c057885c811f00a44f38a8b05f62a241fc89ed1b92004466285391a2a002c6a084430ce6293c5248b5f0856387474f8a871cb621845408cb10a9a0dd411786ff13120be4500873b01422a3475884531c62135c047813f018621c40678c3f01761f941fb810d05ce1a1c06e84151c7225a44688131024610441968ec50fda256c036805f185233fc136408f8052279c008867315162a242158b5f1492293c4f680a1151a135c71884531d62372466285391a2a002c6a0844310c232c41178a810a9a1bfc4c482f914021cec17d8e1d1d3e2a1c72d845b06fe1f4c13d827900ba0e44047823b0fca23e41fb8225021a14cc1738687017e07e41118cff05921dd44b488d10262048c208832d1d8a1fb44ad8e3902ea148c113879681bb14e468a80bb0fca2a042a68cb11b922a1c66281750cde30a423b8737099e24040f7836104a606543ff80e8819f19cc26b8a810ebe137c482887d0be210c436686d304821ffc2428475095215dc12a80ed165209ca061c673149e29245af8a8714fe1d7c26f89050f3e21f446c818904822354463886702c61e3205fc673149e29245af8a8714fe137c482887d11b2062412088c709e10286069803180222a1c5458861150238c40bc8c3f14fe2a241fc8031027e054c0a882bb0b7a24044d184a30792016c3d5831505ba068c24784d907761fd4483898d0e9a296a018ca8b08a63a7c72d8dc90022331429c8d15001635042218861196208bc540854d0dfe262417c8a010e76387405d87e507ee0434173808d10e20bec3398a89150e116c1bf87d304f609e402e839119fe028411d817511f210ec20a8e39044a088c4b488ab05922424120895b11c621fc614813104da048c30184110c0e00c202fca811c8e391445c88b108aa11dc39b88a701da158436680ce806304a419640299a8219cc5278a490a7210ac74f8a8b150e004451b84d7006238c46e48011198a14e468a800b1a82110c5278a4916be387474f8a8b150e396c06180d31b92004466285391a2a002c6a0844302f230fc0a686f105f2280439d8a7f011a21c451b867309ae38c45af842b1c3a3a7c5458e5b00562a0405d87e507ee0434173805f027e00a420a8e3912d205644ad8e451c8e22d453f890107922714461825909c61ee411280be80bf05e45458a7f011a2a1c22d87d313460a4c148801b00bd030e5468eb100560bcc22983ad150232c42a6822f0dfe262417c8a010e76030c6e485391a2a002c221822f0a9a1bfc4c482f914021cec5458a8d08a63ac451b867309ae38c474f8a871cb61d7c35484df120a21f446c85bf086209043d6834508ea14140bf8c2907a6145c01189d10309030e53f8c3f10e202ec3f283f7032e04d4086892d00461f1c0f6896900fe1dd43378e451c8e30a445c88b111da11dc31f8455086614ac2c98777018500c606a8a8d1d620bcc229803101af080c09e80850d9e16c4354878281ab24043e38a370ce6135c03189a30f56)))) (q (q (ReplayFast.packedGroup 6 0x47403b8e1d02ea10544b482af028614fc67f826c815f13d42ac85f31336068c237886b09ba252c45088fd0eed01de54388e705aa01dc4e64083950e2a2437b831111ce1e4c4dc407791ce12fc43a405b950e1f1c18b8323118214f2022c9b10b4a076c39e858f027e234a014ca8f075a0c1c0d881af073a011409f858e804f1f940fa81db0175006e50e88e70f2626ea00ac4d3150e00a400d80bd005214d454584d3004e027c05383e500221edc00d8e9f1b922a1c72d8cc5151e01dc658822f1a8221544cc81c30886016c758808309a600a400d8027150e004441888e706de1f1c4c88515015e20c454388e70f8e0a7c5078a4f1492134c09f85d70eaa12943c483610f1a27ac00a408394fe30fc438807912de33fc07f81911402065c39d84f3010601fc07e8103004625a47188774817b2a0403b8a8e8107350465887b7198a146c0418c28815f1d7c419405b950e239c1df87c71202264402d86d7039e044c19e4079811a086c0d48769086a04fc40340278052006c5438079004e2a3a03cca81151e01de186856a804f00442a680290a6a20c400d8a8711ce3a7c5458dc91cb633146a08a49149e283c3e3829f120226440c9802b0ad625c44cc8cb10886089c07f8a010e7602bc5468eb105e6114c05e825300ee00a454388e71062006c50787c7017a1e245458011132202bc54684531d6237246a0802b032625c4221854d198a266414f856b1962089c07f8a010e763a7c72d802700522a1c4738831141e1f1c05e886302f9009e53f8c3f10e2086c67f8191032e01e4614851b00fe03f408e82e7018a2a342298eb10a6a396c00f8026818b099c07c841512d2035c09d40779c3606dc0018489103211d432587bf09521574219838b0a5604fc61480770912192c5438475103212a42ba85770a9e0f0c151854080ef29fc61f887104360a2c67f83f70a36203403f878105ce170c3438969027623440d48131086a048c1bd841102120cb41948ec508be1fb403b811a804f38c401340bd950e121c4a140b58fe603f4133811d01f202c612b8022815f24043e387ab138a1b5c1df8a3300b628b40e782d50226212200fca8d075a0bcc0d483f9081a0fc402b82a7116e007c0d5837f0636246a02fc9510bcd013654388e70f961e24092401b80362a3a01ac113016100ae16880350de1006e2158a870052239c545801b040604f41cb8b5f1492293c507867300561f1c53d829f04ba013454682f30716017c215801b027a2a2c0148b5f1492293c0268a8d05e6283c543820311ce1f1c14f825d0ce612bc299808480bf02d412984fe809b2a1c50780d50057218402687108037004466285391a2a00a474f8a8b150232c400d8e1b16be29245278d4100562a34758845300be29fc61f887101761f947188a870f8e239c4c88e5b1b9214e468a800b045e153437f898905f2190c6a08a010e7614d41fb880d05ce1a1c5af8a49149e017c61f877512d22344011813113da048c1ba80bd082230a4196866f1d8a01fc3c08726805719cc00d8a81150e00a44738a35077e1f1c36b89c512021eac02d8a2d039e00ac0db401b9b92004466285391a2a002c658822f1502153437f898905f2190c543802911ce3a7c5458e5b16be29245278d4114021cec00d89ed13ce0dd471880c30a6a017c4388c3f01761f940cb80af1502017c61f8e3106ea03145408375150e1f1c25189a300b6218c14140c5951a3ac45458453196208bc0088cc51502153437f898905f235045008dc90a72345405d87e5032e21c429a800b0c861cec54388e71d3e396c4a787c71322042c1738687017a30a4337807f01fa1dd44b488d10262048c208832d1d8a1fb44ad8e3901ee33fc13640af9bbe03540c084f30f8e26443f98a8d1d620b9c2f380bd08a61a1c3ba8c2912d219bc4688267026203e4062401b996208bc0088cc51502153437f898905f235045008673149e29245af85391a2a00a474f8a8b1b92396c00d8a8d1d62114c7188535146e135c02f8a7f187e21c405d87e5032e02bc3f98ddf196208bc0088cc51502153437f898905f228046e485391a2a02ec3f28197146e19cc26b85351c62002c321873b150e239c72d894f0f8e2644068810b0ffe008c4b487750bce01fc3378c29010611dc295831714361e52062c1231c7210444ad8168817b133c0f78a310f120d82050c7c712020282057c5391a2a002c11786ff13120be43218a010e76041401189690eea179c07e825b015e19ba02fc481146e19cc54388e7080e241426f80371106017c4a540af810630a202fc78906e5012636787bb06c9006e5438029141e288451a86730f8e006c48087ab138a13744248a2d01620b52015c4dd016100a65478011005200ac21580bd150e0044014802b0856396c66283f518520b4402f8a8d1d62033454387c709222a2c54682f31d620fd461482d112162a241038cc500922a1c545845309e6377c6e48d41198a0fd461481d5088619a403382d11c3a3a7c72d854d015e04f4658851701fe280409a8cff032101265408203027a03141cb8537094a02bc1c58809077211740ce83a70756204c40d87ad049e077c1a88048817b29fc61f8871011a086c67f84051cb610ac54384f31a8233140a686f1079602f470e8a010eb2377c6e4887915021534658896f03221fcc06e8b5f0436) (q (ReplayFast.packedGroup 6 0xc044f286ad0b6a1eb44ee89a9099101863e7886d00c201041938a8d13ce0c1c2aa85b480bf29fc61f8871011a0114378814d12a215ac67f82451962115c1e5896f185228040c8851b0e76065c03f805f023a008c4b48e3102b5016e03f8175023a02c2007cb5f007e004c00a8a87001e016c020893b0991019e4d8806700c101ae4d886ad00cf1d5423784ca80c301ec0e7405b951a2a3c26989ed13e206a4022840d008e29fc10480430922219c0e781d90dee136c1ed894d00ae089447b400f941a2d7c32380a7013e2a1c4d885a5124216cc51988230d6a170403086470b4a029c04f86b50b6617043738a0d150e26c4490896302d6208c1df8a4f14922d7c54784d313e2011453f89050d92295c433800f09b6119c22c80c10d3606e439e805b153901864fd81dd13161a4c3aa846f09a1016e3f089bc808b07f403c403f80262a3c54380151362134c36785b1141a19cc3dd8a370a661aa4361822514fe1374202808d06ca07dc09f8153099611bc356848f0e56018201ec203027a076c12e81b280272a3c008854d002a134c6e48a871cb633140098d41007e021c00d85611c3a00f4758804500ce023410d856b00b633fc658845704d608bc6148855079628040358a87141a1694062406b9c6202a2033ca87002a16945068045007e031453f4045950e00545478013007e00f400d8e1d010e15845af85731a8200442a684d31b92396c6628067011a086c2b5805b19fe32c422b826b039608bc614844310aa145c1e581911402195c1fb880d008a146c61f8209096a1ab40204067951e2a1c00a8013007e00f45af8a0d067229fc482820909aa12d43568041151e2a3417984d313e2279c1fc889b121a04ac2318057054e1dfc11288b7012501167588dc902ea10544b482af0286256c7188e38807b283426989211466208c529804514fe023410d856b00b610d401e873d08de262a02dc5a509a627c40d484350a8d011625a8a56807f004c547801509a62a1c01f8044809b0eb41ce403f8c9611d40528a0d146e01cc5718a53125201342b58405007d01364d885a50e7a163c107813f0eaa129426e808d0a3e0382022ca87002a01145068b5f136216940e9879114d613d42ac89e5125617cc237886b09ba01da022c015141a293c5248b5f00262a3c54389b109a6011454682f3010a01342698a87151e00540098045151a0bcc04289b10b4a016c23a864b0e7a163c107813f094a023428f8a7f120a121411a405b80222a1c2698015002601140508b5f00b638747188dc91a8233145478a8d05e6021422b8c290a9a32c4117885500ce145c07f8a011d62396c0e98561015602a2026ca890dee1d74026831111ce1e4c3aa88a305aa03cc114806b065e115423a882d095102ae51b85f0815335040ea84430e760f4c53f8c3f01be21c44fc8cff07ee146c3ba817503c102865478a8d05e60fe400f82f509f2015c15387c712020c5c1d888b708960e2c3d6831d14e5016e54389b10dbd01165068a8f150e26c42d284d3124228cc41187a514a611d4325804500b6023428f800f14fe163c4828a57027e136c47c82250aad025623a892680ef0de4465888c80e7074c3ff8475008a023401fc51f14fe1d7c06440138ce6004c51b84d6802737240088cc50a7234540058d41088600540408673149e29245af8a8f150e26c42a68e5b04b628dc03b80af1d3a004c00a8a87136201dc32584750ce6293c5248a8f0b4a134c01f89ed146e19cc00a8a4f14922a3c54389b10b4a134c0bc80a114fe023402280290c8900fe546803f015e2a1c4d889ed0b22192c23a8a37010228345278a4916be2a3c2d284d3012a24143af84df090a145444d80c30ac6071c0468255008a070401484f8807f29fc0468045079a0f8c01484f90f8e0c5c4df853d11de239403987770bd1004e04b80411d6224a40098475010219cc50685a5012a24143af84df00b21214233851510fa1a540648a6d0d36023439e80ab0f8e2192009cc3f0de2053417c8a010e7602f470e803f002a2a1c4d88a7f00820c0404b8a8d0c9611d454785a509a60eb400984dd129602a43e9838d09c2163a054ca870482157c29e893711ca1ddc4df81e6802702343258a8708ea2a3c4d885a509a600dc0e78755002611a42c385fd0b1e231c398813d080a14f411f837f044607a41cd839302e202a201fcddf0eb205743e382f110f230a449b851d1d86274401f40c5896a025205eca8711ce1c5c46a8671006d02be3258a8708ea28dc3398a0d149e29245af8a8f136216942698a27010a163c2ed80af150e26c432585a508ea134c5478b5f146e19cc5068a27010a163c2ed813f0e7a083c04080bd027e192c5438475146e134c0bc86a9151a187406184f9005207e205eca7f011a07e412e80bd0b7a0ddc0af40bd951a00a427c80430c3a0d62057c04100c2252426e894b048208c42c44077802a2a1c4d88b5f141a020451b8673149e29242d281d30f2202bc543801503a61e444d88b5f141a00440408a3704b6372466285391a2a002c6a084430ce62a3c2d2854d09a6396c51380851962115c1178c2910aa019c28b82f913a228043f2873b032e01dc54381d30f2228dc04089b113da258c2f9818b034611bc1b88773111901de04b80411d6224a403b8b5f146e17c203bca7f187e21c4337807f0bce) (ReplayFast.packedGroup 6 0x1f94009809b09be24145468847075a1ff40be84310f5a1ea4001834507ae0b3422f400b9a8200446628cb1045e2a042a686ff13320be45008dc90a72345461f80bb0fca065c53f88710016110c39d8a8d0012114c0038eb1150e396c0078e9f03e2012c70e8c2907ee19bc03f8175023a105417389690d0e2344098812304fa0cb476287ed0a7e33fc13640138ebe124410b8660801f2a043398a3709ae211c0038a87141a02044d883051252252449d84c90f8e240418b82f10abe074c237879d028a073a004cdc91a82004466285391a2a002c2218673146e135c5468847000e1acc7588a871cb62a2c74e8a0d005a0c1451e89291256008c53f8c3f10e20234378814d004e0be4500873b032e0024101813d03b600f43e38cff035e06c412d8021002a30a44108ddf09f21f7448081f1081e1fcc4e585230032387447588af02da099c11586050a7e047420a8e3101460b9c155800e801300440038a8b005a34545438847141a0c144958929004629fc0468539146e19cc51e8c3f004e37246a08cc5029a1bc417c8a01032e002c221873b1d3a2a3472d8a81002601fc07e811d05ce00243aa801d136216940468a0d0ce628dc26b813f166a1d5402484dd0222143c4b285ed11a60ea4014897b0c3a13e200ec7c711ad002654089b10b4a19cc51b84d71d6200ac44486871c62396c4238a0d060a009403f815b12d2234454089b10b4a07ac3398a3709ae00ac4448131024607c413e8e1d065a05d47628e390fda256c004801c805702545404025950224a43398a3709ae2704059825b052e0b94035400f82b618044b480f911a238e4098806d001d008e482803880272a042a68a7f187e21c4009401d95021584096899d0991006e48087c711ce20c44704017936208242ed846f14fe161c34e400f8fda048c762832d04f9001e5478007001e2a04269856b011a147c0ab4015809a2a3a003c00f150200542698a87151e04f40038a89143a006c418801d15122a1c50e883100362a3c09e84d3002e2a3c09e84d30ce6279c0244017802e01740118a8f027a134c1bf8307151a05e453f803b01c5008e27c85430c8900760208673146e0c044958049010605dc11e84f8802f2a1c544879311ce28743e38124800f003c5408a8f027a004466285391a2a002c1018cb3002a134c6e48a871cb6001c04b8b5f141a19cc5468eb11a82110c00b8ddf09e61f1c13782270cd2266417c8a0110f228dc26b80410086240402484f9062e0c0404283b1162a08f474e838b06fa017c3a1802507361f9c0468215080a088c70e89d10eb21f943f981ed04560d6c171888a802f37240088cc50a72345400580071a82110c00a80971d622a343398a0d16be003c5408a8f027a080c65984d3150e396c04c83ad1d3a28dc26b80410092096c18089291256173c0bb84ab0fa600ac4cc82f914021cec00b808d042a10141118cff0ea61f940cb801d000e35040088cc5150e2d7c269800f15022a3c09e8015012e2a341d68041060212ac3e9802b13320be45008dc90a7234545248a4f141a19cc51b8049125224ac0bb801719fe1d4c3f281970406023412e84050446085400584430e76173c1cd80991d3a3ac46598e5b00b202e443e8357185200fc36681610a2e38740f18cd7015a1e5c019401d987e25bc00e84d304ba28dc5068a4f14922a1c4738793017a00fc16a87430f8a27840e980db0482067c4378827061620940c386a1153a19640bd401d9c3a02b4718811f00fa0b9c3ba89690046050c00e895b0f2e0592019c52300b5005e51b8a7f0ebe137c48288670311001e0078a81151e04f40088cc50a7234540058203196600542698dc9150e396c1068a49149e283433989e71a82110c52f80331bbe13cc3e3826f044e19a44cc82f9140221e4024805109ae021402189011d620c5c27c8e9d08960ec458a89bf047a1eb43ce838b004a1d0c00b8393185238744e887590fca1fcc4ea811d082a0b9c4b488d10d1e38c471c805f10e207e42028cff07b2088c3cb833f000e148c2df82670d5230fc0b3405f94fe166c2038866809316c438e80490ebe130a019c4d3001e2a04547813d13ce27b43398015149e29245af8203150e135c02f80890fa609ec13c823b012607cc0fc82250a3e00cc53f80c91182137c218405f8ce6004426b8a8f027a297c0bb856d04062a342de81790dd629fc04681f90076101412e836503e606bc0d8897b0d9a090413c839d06be1db420d80f50db6125444888850b91014648087c71046018c51f8091064500fe54388e70f2602f44058050804f1bc46a08026802734546628cb108ae28a2007ca87002a26c42d284d3151e004c04f80a7007e2d7c5248a4f141a003c0398a8700be13cc6ef8dc91a8200446628b5f0f8e00ac0e184430cd22664009800f064e3ac400a8e9d007e1fbc547854d09a6396c4f68077002a27944f58a870026082435684db00c101de53f8c3f10e202342b58cff1962115c1e58897185228040c8851b10f202d2039c5ab0b2201cc0218a0d0412262c023820b11ca1f5c2d6407394fe01140204061816e029c04f875f029d017e0098a87001e0c9c75880151d3a350401f87ef151e00442a684d31b92396c662805f00262a1c0078015141a2d7c01f80a7013e2a3c4d8820900c22a1c1048013001e0c9c00a803f151e))) (q (ReplayFast.packedGroup 5 0x2a1c0038009151a000400185a70a3e15ac00782f30f8e080c4bc88470f36045428a851900ea2204009800100062a1c00380090b4e147c2b58979151a003c17987c70406211c08a8905104200640324013946e0d7435c86190e020942007c007150e25e42d385150a322a2c03a804313150026000813d0406000c5468847000e2a1c53f808d043607f42b581fb0c361acc3e3890100960064410806480033ac45468d41000e37245438e5b002233145408cb10a9a08bc37f89990386110c0008115041230a428b80ff14021cec004800f15163a7c22984f303e238740098a87000e004454080010922169c28a8905108e1ff40e88801057a008a009cddf0eb221e40f687f319fe0642007c5a70a2a01d44c5816f06e100260038a87000204546148011198a32c41178a810a9a1bfc0018eb1151a396c212840d0012003c2128a87000e169c28f8a8103522a34206800907f20bd402b82a7116e234c28a8209120a1694356873d08ea007c3e385e10922262c033854706f9003e00f87c700e20332004c5a70a2a2a04104890503d6211c5458a0d0b4a26c4356857110d61b841ea867d0bae011c523809d005628bc0e980090f8e103c24888e50fd213dc197873c80131354517867d0bae12b42d28a8d060e1c1410987ad133e227422287310c921d3c37d40019b9235040088cc519622a042a680031d622a340038a8714fe30fc4388cff00020024229800f151a000c53f8001000e00b2007ce9f045e1bfc0e18443133225bc07f8a010e7606440cb8e5b03e2012c70e8c2907ee146c02d4009951a000c53f80011b9235040088cc5196208bc540854d0dfe070c2218999187e25bc07f8a010e7633fc0c88197043602344388a871516283422b85a5136230a428d80090c3619f43408a2313a621aa004cdc900fe03f45438a8b136216945068e9d03d63ac442380071cb6031c3588a2f0f8e07c42078e1d11ca016c4ff8ec11d861cc44d3893705e2290a000c21b011a2a1c54081eb108e001c21281a900de0114187869d0ed210d409f8153116e02fc0008a8b141a16944d880170116161c015898b10ee151c10281d312561e4443485590aa226841764003951a211c0038a870ce628dc35984d70012000c00785a7080e2414011851f00160a6c0b987fc801f2a1c4238a8d0012000c1cb80070ce61acc3e38203146e1ae426b8a7f011a002c01689010096032c083400b884a00f40424003951a00242298673002228dc26b8847000e1acc29c8d151d6235045438cc5150232c42a6822f0dfe002c2d38115080e241401186a90ebe1e7c1048515185200dc06585bf148e0dac28b8e9f13a2) (q (ReplayFast.packedGroup 3 0x40018007005e2a1a001ca8f000e2a1c2128003001600045198847000e2a1c54083bf001a19cc004400d80c600343e3825f0c7a19d2005c56b03fa147c2d38a7e80132a040008003108e001c4678a8b0d5e06a454582fb00220efc212884700aa23e409f815302a2023c15d8a7f07e601a41ed808d0ab622dc20581cd0dea093c124895d01b2014a001c0011466001c54381790ce629fc46784d7011a2a2c17d800b15020efc001800101a6109400080070ce6233c5458a8702f229fc0468a3309ae0bec0058a8103d6211c0f8804f03ca00c2001ca330ce6135c031800d0f8e240412f81cf006a0c8a000ca8f0ce6) (ReplayFast.packedGroup 0 0x150a2a0c00280011512001c00d8a868003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008808000048080000000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008808000048080000000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008808000048080000000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 175, 183, 186, 207, 215, 219, 234, 243] 0x8040008808000048080000000000000000000044010000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
