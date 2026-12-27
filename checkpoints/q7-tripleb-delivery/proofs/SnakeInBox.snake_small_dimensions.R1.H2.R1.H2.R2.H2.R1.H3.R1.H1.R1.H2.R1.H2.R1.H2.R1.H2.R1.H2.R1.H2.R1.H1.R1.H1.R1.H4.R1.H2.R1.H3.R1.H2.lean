import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12789e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xfc5f13e0)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1141dd)) (.fork (leaf 0x1e61d439853) (leaf 0x139842))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c48821) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeddd4254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5388f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc638a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf55e3258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdbdb035e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c440871)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe45c124e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19222424809)) (.fork (leaf 0x1d62b45588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda19422825) (leaf 0xff5f73ec)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb956b236)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf15db256)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb155b2b4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe9dcc252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1318b2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x11e88c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x16625c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0x10c151) (leaf 0xdedb624c)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x110619268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc758730c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfe5f525e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11b806)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12b826)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23bc758af)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd65a5348)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x109e0c264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5a034)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdcdb2362)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615428)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10313d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe5dc4250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcb58f240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc5712e0)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862))) (.fork (.fork (leaf 0x10815f) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12581a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106605262)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683504))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc48831) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11161b268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe2dbe24e)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb6565234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1c629c51883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d53a8)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b264)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x102dfe3fa)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12d82a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f44087d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10de14426)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x128820)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xca58d240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf83ee)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba56d236)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf25dd256)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd95ab248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x133836)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb255d2b8)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeadce252)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x79072)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12e8ac)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c457831) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x110e1a268)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe3dc024e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfedf63ea)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf05d9256)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23bc738af)) (.fork (leaf 0x19626c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x124898)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10a60d264)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122894)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e003fe)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf85e925a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xdd5b3364)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x154878))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1348b8)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(prev h 12 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c678cb)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe65c5388)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x101dfc260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x116a2b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdb5af24a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb4561234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0x108159) (leaf 0xecdd2254)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x123896)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x107607262)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x640a813024043084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfbdf025c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b454831) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1151dd)) (.fork (leaf 0x1e61d439833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c629451883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d5254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1161ed)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1161f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d632c5586b)) (.fork (leaf 0x104a07) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x102dfe260)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdc5b124a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe45c1380)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc9d8c240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea19422825) (leaf 0xffdf825e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf1ddc256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd8daa248)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea5cd252)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x107147) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b724c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe35bf37c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23a4738c9)) (.fork (leaf 0x106a0b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc7d8830e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xfedf625e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb7d68236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b8a6)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x124818)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x109e0c416)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x108a0f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac738e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x122814)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e00260)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdd5b324a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x134838)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6989b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe65c5250)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x420740c815)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1308b0)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10915f) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12589a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61d439853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11a804)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12a8a4)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x123816)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106e06262)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c457831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12f82e)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61dc39833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeedd63aa)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xda19426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x150870))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10960b414)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1035ff260)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12d8aa)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023c4778ed)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcad8e240)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1005f93f0)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10615f) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd9dac248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1d439833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeb5cf252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd259d338)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x105e04406)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f2fc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2102202402803004)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfadee25c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c457891) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe3dc037e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x15222414809)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219422825) (leaf 0xff5f725e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf0dda256)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d418)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe95cb252)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220430841) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x131832)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x6a054)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf8dea25a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4768d1)) (.fork (leaf 0x12e25449883) (leaf 0x143856))) (.fork (.fork (leaf 0x107151) (leaf 0x12689c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56831) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10fe18268)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdbdb024a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc29833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb4d62234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x1478de))) (.fork (.fork (leaf 0x10c159) (leaf 0xed5d3254)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132834)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfbdf03de)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12781e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c456891) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4a7f7cf9716a13fb67cb8b4e9fd73e5c5a64f9b9f362cda7f4cf9b16693f9e7cd8b329fcb3e6c5984fe39f362cba7f0cf9d15a93f7e7ce8ad29fbb3e745684fdb9f3a2b3a7eccfa915653e8e7d18aa29faf3e8c5504fa59f4a2a527cccfa515253ebe5428faf1f3229da7eacfaf14e53f4e4ae86ea9fa3257c1384fcf92b604627e6c95f01153f2e13189709f93208450e88249f8f25cc4988fc58e0e21e27e1c7ad1f83212c40f4fbf8bca27ac2f14fbd8ab2178a7ddc5e70a9e16ea7dccf7509ee1e9c2794fb781ca25927dacc411ef2310a7d9cb390aa22cea7cac66d0cde19c43398f710f261e544c04f8f80f601da7c8c87110e63db27cfc17f0b7939364b682a71c9a0aba7cdcb2b1eee2cb27cbcb4916963e4e2b2856712d604d44b94fa1967226bc59d4fad96ae3dfc5ac4fa795fe035c5804fb19f622c4457f8b011f4e3ec47d58f9d16223eb45628ad515ce3ec45898aef15f13e9e56c89a915b53eb65808aff1576268455e4fb19f623eb47ce8ad71f562b247d38ab91f462aa47d08f931f2e3e6c7cf8f911f1e387470d8a389f1f3e3c5234f919f2229527cfcf9f14bd3e6e7cd8a6c9f2f3e5c53e4f939f262a327d0cfa115353eb67ce8fab1f523e8c7d28aeb15da2b6456d8ad5158a2b1c55d8abd156a2a8c54a8fad1f323e5453a8a7714e229947788a629f5b2a1453f8a8101ba3eb27d8caef15f93ebe7d78a611ee6298a7d7cf9514c93eb629989649f3b2b2c7be8acc9f573ea47d38ab69f533ea47d58f9d1f323e545438a89150229d453b8a7114ca3bbc5314fab9f4a2a5a7d4cfa315493e9e7d38fa51f422a627d3cfa3154d3e965478f7b15213e8e54e8f75153d3e867c98f9d15153e4e7cb8f9314f53e5e7cd8f9714d53e6e7cf8f9b14b93e7e7cf8fa11c36386451b4fa19f1e29127cfcf9114a53e767c98f9914f13e4e7cb8f9314d13e5e7cd8f9714b53e6e7cd8f9d1c32385c51a4f9d9f1e290a7cdcf9114a13e667c98f9514cd3e4e7cb8f9314b13e5e7cb8f991c2e38545194f999f1e29027cbcf91149d3e567c98a571f2a3e5c7098e11145d3e5e7c78a3c9f2b3e445254f939f263e5470a8e1314613e567c78a3e9f2729347c8c95f14913e3e4ad8a3a9f1b00244f3800a9f1700244f2800a9f1300244f1800a9f0f00244f0800a9f0b00244ea800a9f0700244e1800a9f0300144c880069eff00144c780069efb00144c680069ef700144c580069ef300044c480029eef00044c380029eeb00044c280029ee700044c180029ee325844ae897c9edf257c4ad897a9edb25744b089789ed7256c4af89769ed3002c4ac80089ecf25540054f6592a2002a7b1c94f00153d864a5800a9ebf25240054f5d928e002a7adc94500153d66479800a9eaf23c40054f5591de002a7a9c8ed00153d46475800a9e9f23a40054f4d91ce002a7a5c86300153d26430800a9e8f217c0054f458e3a001a7a1c71b000d3d0638c80069e7f1c5c0034f3d8e2a001a79dc713000d3ce638880069e6f1c3c0034f358e1a001a799c70b000d3cc636e80029e5f1b6c0014f2d8db2000a795c6d700053ca636a80029e4f1b4c0014f258af6001a791c579000d3c862bb80069e3f15d40034f1d8ae6001a78dc571000d3c662b780069e2f15b40034f158ad6001a789c569000d3c462a280029e1f150c0014f0d8a36001a785c519000d3c2628b80069e0f14540034f058a26001a781c511000d3c0627880029dff13bc0014efd89da001a77dc4eb000d3be627480069def139c0034ef589ca001a779c4cd00053bc626580029ddf13240014eed800e131c0024eeb800e13140024ee9800e130c0024ee7800e13040024ee5800e12fc0024ee3800e12f40024ee1800612ec0004edf800612e40004edd800612dc0004edb800612d40004ed9800612cc0004ed7800612c40004ed5801212bc0054ed389560022768c4a900113b3e25380089d9b124c0044ecb89220022764c48f00113b1e24680089d8b10bc0044ec3885a0022760c36300113afe1b080089d7b0d7c0044ebb850e001275cc28500093ade14180049d6b0a040024eb384fe0012758c27d00093abe13d80049d5b09e40024eab84ee0012754c27500093a9e12680009d4b092c0004ea384920002750c24700013a7e12280009d3b090c0004e9b847e002274cc23d00113a5e11d80089d2b08e40044e93846e0022748c14700093a3e0a280049d1b050c0024e8b82820012744c13f00093a1e09e80049d0b04ec0024e8382720012740c137000939fe08480009cfb041c0004e7b820a000273cc103000139de08080009ceb03fc0004e7381460012738c0a1000939be04f80049cdb02740024e6b81360012734c0990009399e04b80049ccb02540024e6381260012730c0910009397e03a80009cbb01cc0004e5b80e2000272cc06f0001395e03680009cab01ac0004e5380ce0012728c0650009393e03180049c9b01840024e4b80be0012724c05d0009391e02d80049c8b01640024e4380ae0012720c02d000138fe01580009c7b00a40004e3b804e000271cc025000138de0028023000d38d60028021000d38ce002801f000d38c6002801d000d38be002801b000d38b60028019000d38ae0008017000538a600080150005389e00080130005389600080110005388e000800f00053886000800d0005) (ReplayFast.packedGroup 6 0x31b47c08c6ea35331ec39f8c7ca34f34fc4288d3ca2cf25c46da91371b6d42de4b890b71bbe459c6ee50b7a16e25d27eccdff1f1638028d2ce071f1a38227f0cfdf15d23f848ca8fab15893f7e7ef91a523463f628d2d1951585468e5558969155a419c4b151a196ca16945b3519f98be1c24630519d83a625aa8cdd0791eda1cc440f519992e20d94832519792d6158c35f8666a32b2aec8378abca32732b46608cc3196632d465389d1193d41ee4b585630d7e41ea8c8cf71231f3df47b7518d8ce219bc81d518b8f0e26028c4c8ad143e229a8c3c64312d146166ca83cb1b2d460e7c9906f0cba074a8c0c2e922ff1df44b6517d8bbe45d477e8f70a2f745cc33e9098a2f31f5c4b751778c7625a28bac5db1e2a177a8b9c6810d0a40ea8b8c2eb05c63dba8b7c6cb0aba176a8b6c975120a2894485516b83ba25aa8b4c8a7140a22ba8b3c47112e1459622f8974a2c7259429386c50a6d45864ba893110ca24128afc96702b6100c0c2515d8b6e259a8adc96d055e39344b8839f072e3ae47468f6e9d573aac7b7515987ee0ffc4bf51578d561abc4b18967007e032a8aac7070ff5454e01f8966a2a304c40e9514f8e661ce47b6514d92e20ff41b78396a2970eec1de8f6ea29302bc0588f6aa28f0e141c18f6aa28b1e443cb8f709e0b259429c8f050a6d450e4b98e851d220eba8a0d005055144fe3ec896ea27b11bc1b68464a1171fec84587f0a277204c40a8f70a27311dc1328398a26f103c45e896ca26b0454847513392e20ef408a839aa26325c41de8115073944be2d58187136e0602896c3b313660eb2895c7bb0a56207a894ccd90f8a336a893c6010bfe260283cc7bb20f144962c386250d39448e3948f6ca2431ee43948820a16f37746ef90b7122e25ba88fc811101a3dc288ec70312e5446e443888b130144660188962a22f21a44338f6ca22b2e7c5da51138afe414a888c8531055443e37287dea21b03a44b2510b8b021a92884c7e112dd441e38388df2109433e1b390cea20b1fec4f787f89e531bfc79487f8a20721f45098880a203259411580eaa1ff157c43c50fd92e624c481e887ca1f7371c7c38dc8a1f3259411380eaa1173c2484550f786da118a87acd951b2e223c4488f70a1e72594878c22f01d543be0758964a1db3dc437387e0a1d70d9c4b85097a12e25aa874c965133e0392873c5851155425e4b98563212d41be837850d12c9439666b8ceaa1c7161446d8725115143866a58f851a99437e46d88b0a1a737a486950dd92ca08ac07250db93a6118286cc66912d5435e1b6845aa1ab10ac13950b1a16237ca869d0b11be1431e863896ea1a324b44928980a19f11bc23150cd90fe25ca865c26512e13c6e4b385b71e3616d2859c931216542a6854896aa1931be43fc50a7927e429a863c32713920ca2862c8db1151430e2c086bb0bd2178a860c5b7217f17a42f68980a1773e1c85d50bd9b2a0efc6cb50bb87ea0edc20a8430a173259c2e285cd0b6d42de6ee84771bbd42d63b889eb0edd42ce38387f0a16337b47c48deea15f1ca43dc86e10dbd42b631386251ed942ae81e8904a15324cc853c5630cbd42763da909ca14b25ac3d6905f126a41843328f171ee13c367868f70a0db3e4c0e5906ca1471c8c84050a190961fe284fc585116142763d98f6ca137176c4fe85dca1331ddc3bc8980a12f25ac4b9893311be197c3118621207a3db43808878a12b259c2da89fd0b6541b6836896aa127249c4978980a1231bfc3b3508f873627241ce508d8ff228a43f9508b9e8a3dc2844cbeb03ca2fb2843c133083a064a842c769142e1d9a841c58d0d45404e809896ea1031eb44258828a0ff187c351507d8d8a1a7a83dc96b0c3e24cc32f50798f723db283bc8bb0b0a236c83ac725115141ce39688a8a0e33e2424a506f8112143c4b5506d8c3e417a835c45d12e93f364b5850f1f9941a6147828b1ed5419e04084fb12dd41964b88397073e3a341dd8f6ea0570a4c815502980f640a448a896ea0c7259c26985eb0b7941863f88f370fed417e4b589350cbd41767bb86170a9a151a82dc133075141664ba861720af2454483505592d6049c0ee50538abe176a828cf770a9a16242a3504f8e061fc2826c7f9142a1fda825c9310f3a1fc2824c57f2049411e48988bf12a541164b487770ef218f432289131222260433e90438cf640ea820c76b14261dba81fc91512320c8a81ec86d10de3db281dc77b0eea3dc281cc96d09a61dec3ad503786ee40d62408458a06721144268980a06312144a1896aa05b2004816502f906620b44c05013a0261f74816c8051ee140464b6900f202240ae1488f6aa05301f431e502792d6120404381d2a04b157c4378546a04717944fc85dea04312042418664a03f25ac4ba84591cb6074a80ec4fb12c6034480dc0ed01de3dba80cc91f122a118280bc96b03ba26d40ec5015810e24d44b5501392de1f6479e87dca02325b44b1900f068a3dac12982a6a01f258c1a2807b019140362ae855f12d612044b9500b92c60d1404080c8a0130bd41798f6a9f831e647e0500786a61e64412500585a20b5c7b750039c1e387a7dacfb5189940067da8c4a9fff3ed46244ffd9f6a311a7fdcfb518893eb67d68b629ff33eb45b04ff79f5a2d7a7facfad16b93fce7d68b5a9f2f3e5c5aa4ff19f2e)) (q (ReplayFast.packedGroup 6 0x3f5c8d38d469faf43846aa51a3a346469c6a151a3a1c235427f2cfe52346467c63551a3a35631e27f2d1a9190d3fb67f68fe5233e31a27f2d1ab18ed3fb68d48c849fdf3fbc7f6919f18cd3fb68d58c749fdf46a46414ff79fee3fbc8cf8c649fdf46ac6394ff7a35232027dacfb51fee47946184ff7a35a30fa800d0011fee47946174ff7a35a30f27ffcfff1fee47946164ff7a35a30ea7fecffd1fee47946154ff7a35a30e27facff51fee3f9c5a08fee9feb46845b65195a32a3fd47f68fe5167d46568d08b6a9fb73f6c8ca91a31fae3e647ea91aea60b3e8c4b153039a5e34b49818d2d068e34ba981c83512dd3aae7bc896d055e3934755824ea60325b44b1803f01960324152899b22e14bfe240848522aa25ca97ecf7702c204b408552fb9ef21cc438086dea5f322ec83a52f78d8a475a97ac971123224548e7839ea5e73ddc1b5811102154bc67ba80a7010e01da87bc97508de43da977c93512d624c449b915112e544d64b883bd22694bb67bc825506d2093a975cf7702be04bc0854f8d9f1a255a857cf79215d4ba64988973126a24dc82d896aa5cf3e344ab4fbb9f76259a972c2951f8540967bb9024a0933ddc8245037a06e25d2971c5f3034e2c5c58a853f23d203e44b14fb98a5618447dc52e1904227cc41452df92d219144f68642a5bb3dfc1de8129032a04540a452db92ea118c4df845ca1d343a4886508fa11e25c296ccf7d01494b5e2308974a5ab11644ba52d388c625d2968c3a912e54b3e333896aa59b198c4b552cb8c8225a2964c63f12d14b1e3228968a58b19944b552c38cc225aa960cf830da14afe2de8966a57b0c8c4b752bb9ef21b7a95cc87b12e54ade4418972a56b21f44b94f899f122532959cf810e3d4ac643c8972a55f22044b952ad9f161292955c0cd12c54aa67be851ca54f1f7c4b752a58fb625ba951cf79049d4a863ee896ea53f1d7c4b6529d8eba25b294dc39712e14a667bb810aa52f0c844b75295864a25ba949c32712dd4a46195896ea51f0ca44b7528d9efe15f2945cf7500ed4a260638962a50f03444b152858192258a941c0cb12c54a060678962a4ff0a9c4b6527d9ee600ba93dc2a512d949e67c08288a4ef0e7c4b85275872a25c2939c39b12e149c61cc8970a4df0e744b8526d875625ca935c3b312e549a61d88972a4cf0ebc4b952658316259a931c18512cd49867bd8068a4bf06044b3525d830e259a92dc18912cd49667bb8546a4af075c4b5525583b225aa929c1d512d549467c18240a49f076c4b5524d855e25b2925c2ad12d94926154896ca48f16e44b352458b76259a921c5b512cd49063ab896ca47f3e2c4a9523d8eb625b291dc90b12e948e67c68956a46f24144ba52358c7a25a2919c90d12e948c64848974a45f241c4ba522d81c62592915c0e112c948a622d8974a44f14ec4b252259eea13ca911c53712c9488629c8964a43f3e34256520187820f144bf51b392ce161445d85b89f47010c020896d09aa259a7f3cfe71f462c7c5908b17162a2bbc4b180f512ca2bfc5828af323662b642948ada9f473e8c57f920112c62bbc57991b315b202b456d521d844e082290dcd03223e341290cc69d14061a8290bc18312cd485614b82991ed5412e383904aa427207c50c8824a4232e642f78b9aa41f0dc47b5520d9f1a127c25650879ca6391c843520b81ce25928bacf730e4e137c2674fbd8bce3ef2811d02322ea17ac7b852099ca23dba903c8d5240b22b450d88a4a35f46bc5414fa39f462c2285bd0b71bc5480e85b8de0a4033e8c58551a3a3462aba8cad195157d47fe4b6803d1ca60aa28fec96909f247e28fdc75912d947e64b486710c8147de65982d9196947d65f5867517d947ce4b4866f0a9e19128f8cd03100e34128f7c53501c547b6043884f12c947ae4b682a71d620aa28f4c5f9035e3dc48f3cf811edd479661386c91849478e5fc8bfb17d62fb45ef89c117ad4786659877d1969477e32f896aa3bb0aac4b651db92c603244d180c6a3b31b1434d51d78a4e1a6a8eac6ab0d39474e09983b0a3a325b415789950555473e12f896ea39b25ac0ed919d076239948a551cb82621afc4b551c9922624444c051c792e2245448c896f04be0e5a8e2d02f1049470e40187ff130147063ce87a1206b40d44ba51bf89f646f64b180d1132a03328ddc97104be11bc1cb51b9884205441f951b78b1216447b651b5838206fc7b54faf8a1614da7d3c5630bb53e76199880712dd3eae2d085a31ed93ea64b8836d07f60e5a7d8c3ad12e53f7e7b984ce9fc316742ca8f6c9f3725ac2ad866f0cc53e5e3d387a31ed93eb665982e119693e864118a23103d46c68d88fa11f5a3e5c7f48b471f363f847ef8fb11f523eac7ce8b27162a2ca456c8aef1f4e2b6458a8aab016e258a7d3cab3158e3e9c56d8ad9162e2c5455d8abd01aa14c44b24fa795aa2b0c5698ae915f23e9c5864fdf9fbe2b8c5778af69fc32bbc7f08af9161e3ec45944fa1a3422dc28d8cb85170646c45b98fa116e946c67f48b431fe23fe47d2d1a116dd3fa67f48fa51f462c3c8d88fe115f53e965928fa316122bfc5808b23162e26ac58a4fa3a3622bbc57b51b39fba2b7a8d8cfdd1fbe2b927eecfdd236246cc7d18fa5235e3eba8d9d1a3156146c68ca8ac0a35f29fc2718a80a35b30cc7c18c34a357) (q (ReplayFast.packedGroup 6 0x4572a13c8d51f4d509638388d30ee13e767ce8f6ea8470edc4bf54218ce23dc2a0fc67125515036a068972a83b15fc2c18f6ca8372f245ef5419a82a2844a0bc4d911b61db2a0ac4d911b61daaa09c4f7244950463a090b4a81f1384883540d876e105c934540b8ce2140c962540792ca215ca035409a05a3dc437c87faa80f259428584e12445501626991fb1dfa4572a01c96b0aae19bc9674f259e4a3c6496750ed92de404c81684f921d950061fe91b8a7ff141c91253fd92d6158c285893f23bd4e4648f939112dd3c2e91a8f0b230d4fee3c487851301442e355910aa7f339bc7359280a7ef25b4201803f24fd4fd692b89b124a94fce7b693db1fbd4fc64b592cf258a155c27f903aa7df156c96753ed91ae48e29f5cf4b13023d467a88f5511514fa645988aea7cf1aac9f2c5810d4d4f8e4b1803901fa4a0a9d9c46f276549964b39263135a49929f0c96723d64e5c93153df8b36056c34d53dd8d3627fc35053db8b2e164c7b653d982ae3daa881d10312e54f5e3b3876b1e6a45f29eac58b0b0e3db29e9c4d11fbd4f461b583691ed54f3e43a8975070221ac4b953cd825e4a629e5c59911b622929e4d249138e492a9e3cf930ac2495a9e2cf7120761bec3b853c38d56163435353c1a1b227ec96253bfa72211bc91853bd9c96393c94053bb83664bf29dcc36512e14ede0408962a76b1b2411286a0a7674e44917520f86de483a9d8c973126625aa9d7c96f12da09844608fd326d2230a9d6c2532545433e8678974a7571a7435381b70d8225aa9d4d2d5274f06f40dd8f6aa74b25b401b9394a747095c95153a1829a054c34d539f841a0854350539d84aa3dac088837503764e6e0969298a7330dfc1be8f6aa72f06540cc8f6ea72b25b412f840d24fd4e4e112820d029a0822896d12d12e54e4623b8970a71f00d40b3927ca71b147c912538b869620f44b753898e7a207a9c3d387106a0d1c4b75387907225b29c2c835106225b44b18403007e49227e5cfcb0dd225b29c1c96f106244fa9c0c5810d561a8a9bfc5970a5a1a6a823c5af0b4e1a8a7c5c8371f161ad4823537d92c64a1c4ce9282a6f704c4968537980fe4aaa9bbcd6f1b154dd66b78d84a347357c69991a2a613342468e531199be33e27fdccdf19e53fde65c8ccea35346a46514ffd991e328a8d5cc8f195146b68d691aaa62b2fc4602531797e2302a98cd30717b54c6e5e28bdaa63b2f145f04fe39fc62ed28d0d1a117214c7e5bc8b90a62746845c5532196f22e2a8d3d1a71b324c846c151a7a34e4c846c351a7a34e4c4c98f8d60a34f469c6b85313a626468c98e8d34a6274c4c98d8d1ea6274c4c98c8d0aa6274c4c98b8cf4a6274c4c98a8ce0a62747949898cd0a3cb467c8f28cbaa33f46a48cf8ca4a35346a47fe8ff71ff6315a8d4d1a919213ff69878ffd26223072987d30d261e301a986d30b261a2fca985d30726162f72983d30726122f1a983cfe3260e2eda9b9cf790e021dc43a186de9fc73fac7f18ba0a6e338bc7188f7b12ca406c025910d056a01a27f5d1a11fd62e327c7cf751c4e40247c751a19fe646845bd536f82ca05440b491d512cd4db67118e211ee60144834802ea6d721641aa519185d61e0c3c582e3232147a62f981a723d141b683786c920d94da642e86f0a6cf2174421536591ca1bba9b1c235023d4d8611a808ea6bf0d741ad50b788560bba7ecc42b0235459e245808ca32b128c0f84fe99fd22c148ca916716393fce7f48ff31fb22c1a87dd0fb216d4c9e99390b6a65743ec995535da64e4caa9adcd931b494d666c88da4a6af364c6d153559b22368a9a9cd671af94d466b38d7aa69f34a47cc534d9a02345a9a5ccff1a2d4d266808d14a68f33fc68a534599ae33b29a1ccaf19894d066588cc4a67f32bc663533d9962331a99dcfe519353ed66088fb4a673304c7da533797d22ff299acbe717f94cce5f48bfea6632ef45e851b1a3622eb27eed1b117553fa67f48fdd15c13fa656e8af4a00737dc8014fe79bea400a7f8cdf71bf53fe66fa8dfaa65f4cbc5ca4fa5a65e2e4a8d8d32f23622e5a7facff516f94cbe9978fa51ff23fc47f38fe916894cbe7fa8b80a65b3fd45bf50039bf2400a858cdeb216142de6ed90b6a657376485b52039bae480a994cdd5240543ee6d990faa64f36c487d51af9b5e46ba992cdad235d3f566d58fd4a64736a47ea53219ada469e98f8d5c9f3334ec7cc4fd79a723f5a870cd3721c2469c6a250e1a1c2354a98fd31d263e34c48d38d40a63f43846a7531d9a364c6e683931999e24c5e66e9315999a4c4e65b91e59942467e8d48c8c9fcb31747f24fed98b63fb27f7cc591fdd46ae62a8ff6a3533fec8d491ab18a6467c63151aba35631c28d4d1a918fd3ed66118fb4a00330848004fff983e3ffa8d6cc1b1ff93fee9888ffb235a30648f28c28a35b46b461b531198064c3e5f7930d97b24c2e5e1930997664c1e5ce8fe397123fae8d08b769fe72c6c8ca51a1a2ce46847f98feb167a2c647f151a1a3422da28b3cb031fb32b745784fdb94e23f6a8d2ca6f1fb5400e80191a51fb238128d2d1a51c19400e80191671fb2380a8b3d1a51c1543ee87d8dc522ce36f287dd0fb1b9d46be8d78dc322ce36ea8d7d0fb1b993f567ea8dc122ce36e27ead0fb1b953e667cc91a71a913e668708d569faf) (ReplayFast.packedGroup 6 0x56164ba94610f5a48c2ac1d01b078a55d2a84d509037225aaac0c933246d39a69428e69250555fe5cc8b9b034e06bc7b7557da07e097c4b8557b92da097c1fd927eaaf3485c7449262aaef25b412c924c9f633e4c2b18fb0a4431384910557581e203cc4bf55739d763dbaab8c6c527cd55be39a9562a1af25d423790d6aadb25c41dd825b24e942ae4ba8933215555ae1a2834b105255a6391896c9fe73fa47f994e915fd559e36486bf249d55964b6927b139e492aab1c8530a4e207a7f1d38710b220a283ec52720f94c4e7bf8f70a83f507c7b851b1a19646c495d51a5aa1a2e1c4b191a515de4c4c88a94fd1fc54c9ea2e9326a69f4c0c9a751a39f664c0c8d15323a8ba4c8a870d30321c14cb6a86932ca35b516c8d64fefa8b63fba986d50d28c64c346054feda8b63fb299dd45b26753e96a868fa49feb54347fa51a1a8c654348d0532faa1a4cba8cfd50d28b6518c8cf51a9a8c65434a2d91a8a6335434a319318a6175434a31930aa3cb518ca86945b23ca333aab0d4632a1a4c4a987d50d28c64c3aaafd4632a1a4c34602555daa1a518c7f14febaa1a518c7f54ff3aa1a518c7f94fe9aa1a518c7f45307aa1a518c9838be0a6633f74998535da8ba4d7287dd45d21f54caea2e932aa35f51748d75325a8ba4c929a9cfb326a54d467d993509faf4c0c7eb4f99a60634ac7cc555b9f66358aaaccfb31ac9432e7e590cb12dd555e4b8897f28460fd4937555592c603bc01c9286aaa704c494c55518a421eec40f554f92e23dbc8a5825d24e1553690b8e4b24b5552e0af81631ed555264b88f6f2296096c938554792e65516099924eaa8705ac0b68f6aaa83478c5df8bc8aa7f1a1c3418f70aa7b259c106815b242d54ee36285990d4d54e69408993255554de9528a0f254154d66599191196954ce450869caa6325b401a93c8aa5f138446f8766aa5b25b416b803b2495419e8338968aa5725d430f8935246d54a630f896aa82f236c8be9416aa4f25a427c868522ed54964b589330ac64b3aa91d4632a1a3fac9089114aa434e1c413551fa492547616982d512fd546e425882aaa331cbca8bc831104154568fb8ca71912324aa85d0b12652434ca855513a586281c8ef51b18e421c9c7b655098c1a25a2a88c6ab12d13f76a868fdd2a222e1ca879509236154467d291b0aa1f52345b94fb39ab24f3c6ad550d92e22ce459d950d1f6625a2a86c11712cd517646d8dbea8c746944b1545ba8b6518c4b7530392c64c0ca2e896caa1737f480155099fea4cbaa83c5210a0a4892a82ce631cc24aaaa81c15b2a03106c1f954ff92c602c41068033250953f69088b74a9f7106c96854f98aae17cc2f14f419e6a3d043fc54f7808e446493e4f3d9e7a3ccc3fc54f58852107445454f3a70e4b82a78c93310ca243aa77cf6d1fc253b629284db1fbd53ae37086f7257553a658b80f51629539e4b183bd0776452c80d911926f93ce679c92aea9cb02cc41054e38a4214947b651b392ce17ac2c291b2a9c33db488b856120a1502ea05896aa9bf0144a6854dd9e7a3ccc3fd54db926a250c96954d99e823cd43fd54d786320c5495554d591b61d9aa69c9671eda46dc2a68efaa9a300cc93e4ef19de23bbc9114ef5a44e3bd491154cf92ea24d491854cd883a0fcaa65c8bb213d53263838884a98f44dc4b854c584ae52f2a61c8db09c21d9aa60d1fb1e764902a5fc9670b0a52aaa22cf6d1fc2154ca224f1da46a3c7496554bd84da4a8aa5dc03724f952e675d83391edd3ce679c92b0a96f119c23254b59d1e3dbaa59c5e70aae3efaa58cf931f7d52be16d8f6ea95b120423254ab92ce179c2a78fbb13d24afaa54c3f512fd3e364978f8c9e13179c7b854358fe250d43fd8f091ee1529e6cf8da1217a35fc6c454a58dc64aeaa51c2eb24f54d9e9b388c2a94336246cd549f97d619dc5f6549d92d219c4a4dc4f9292552664b486b30cda4b7aa4bc47525595256a11912ca92725a496489f525953fa65778fe89fb73e8c94251a5a34a3e8c7ed54919926329aa47cb990bfa2e6a724d2ab1c924a12a46cb99033a2e6aa45c9671ede4e5c01c9264a9131deca0c54459f225112a43c559255e3c8c2f15485a8c21204918548392e63ec44e59268a903201428087f6a8ff35cc6c4544d9f4e158ca26547d973217e45cd547b97822f22a3cc96b0aae178c79090d8a8ef25ac2ab92cf1e42178aa3ac0ef12c951ce5f5867917d944ee681913b1a093c0e7848f03254151c69628f1723bd3e3646b8f8ca8df22ec453546d843e08b4a11546b836606d47b55469810a4b62a33c76b14221db2871c8bb21c551965cc85f31735518e62790cb18a15186498848912e5517e80d9280a8bb34b49c58d2ea8b7313c7e58c50a8470ee4a1154598ff63c243f8545797d61a0c5f65455841e082c4bf5453a0364a0aa28c54924b1513e2b188d51f4e513677b85e2a88319b4a2053ef92d619bc9f7544ba0ce4a12a24cb17162a03e407e8f6ea88f49647b65443a8862592a22cf6d0a964962a21c22b245551063398980a87f33ec688543d9dfa3be42f2543b80f24a2aa1cc5091ed945f67738ee31df245f2a1bc26f254550d637c87fb1e821dc2a19d409286340b43fb542fa0763dc4a16c6f90ee150264f7850328113bee9218efb248950ae45a88b9130146ce8d9942993ea)))) (q (q (ReplayFast.packedGroup 6 0x561cad589689d7f3afc4bf55d5a21241bc40b87f8ab5714bc4b787a5122a5664a2fd387227d39264b195b112de10f4227845307c20f7c1ea8e4920ce25c4a2f896320ce14b47bb852b1eda25bc3d2903d2b56201c4b755aba21e56ac9c3881922b63f2c38192baa8bf25ccae3945e9c933924aea95be9c9325b44b788312145571e089811112ce25a435586132aab245491a55ab92de4a8448a8968a21f25bc418910eab9301247b7545fa5320e8c93755dd9ef63dc288ed06f20f556fe7bb852712ca258c297896f100e56fc4b8810f223a4a62adfcf6f203600ec9408969270e14b42958f6d12de1e9448a91091e4e4202ad8c4a1092e10f4227844908a656c4adf95dd07c20f7ca2f89632b9214b47bb852b1eda563cad58e750e524a6c93790cb074625cc81e8e94ab574a64ad5852d1eee14ac7b687290a4e2594297958f28ea55547bb958f0a5a14ac7b687292b8e38bc7bd8e49022225c2724c9672b66392410b8ecd12d2086430995a5232a4e040f786c92a7e4674406906f0dea1fd447e90ae9c93149c4b285812b665652aaad59d2aaa392472189671fc61604ad990e91f6e25ac364907eab5756ac4b395d712d23a2c30995c4abaf3dbc7598ebb24ed57264b683452ba5517eaee83e12b7e128421e844f08a6517c4b492192ba21abc4b395c92bad574e4b6897104be456a74ac70325754476743926eab8f149c4b289630a5e571c88e8fe31d2a574c10895af12d1574e4b495552b5d4476293896512c614bcaef8e4912ce1ac474c85812b2956beae289669d2b51d4293852f1d323a54ace8e431f6d576e9798967270225a2a2fc61312d140fe7e1884b23371cdc8cd55ddab7e56c4250843d089e112422995dd07d640faad9c6ab12d1441e4259106ab4f14bca3a95d8a07f40fc4b487ad12ce569c7bb86130d5656cc4b395a71cea259c35586130f5a3ddc2c095d12b4a4e0483e852f0a5a14ac4b586c912c62594a2f8f6d26f646747b7901b20de3decaec896d2956447c85055b3a53256f4acd95b312ca3dec8dd929b12da0c244b180ef2ba214bc296852b25023db472185812b4a4e04a55896b2bb6447cad790e8ab2b559c351861f2b7325ac927899f24ad56be42c87faa8bf3acc75d9276ab8b559c9c055a792d2184cad395c5253140fe81f89692b56258c30992992b4e4a6cad983092bbe574281fd03f0a5e149c4b189652b564a64ae4929b24de264c1848eb31d0e517a81fd5ab12d2184c94c903f2431577e29794752a715776aee95df12d2259c0ab872d0c2656bc1848eb3219656e43d68f770a5e149c296852b12c654e44b28f6d1f22406c95d95ab2b2a4472adcd219207e575aad7d5af12cd577eaee89672bbe25b412f8970abaf56ac94c55df92c647564b6834527ed5776aee91d50d5625a28eac9690b1a1a8c36491d50a5a3ddc2958f6d12c61eb4aef8e7b02ae39dcad29567233a41bc94d91bb24de3acc4b68e911ede52ac7bd911f1096423482695d6abbf16343518f771eda3e4439d95df1cea4a6c8dd95b912d9577e94c95c50aa225c408895df2ba622ec92285c71161577eaea8f6eabbb184c4b4537b8e061c149bd8972abb71c0c382897323964b42aecc96300760d1494055d78e0a4b42aeaceb31d7649daae9c96d007655ee1a2957aa3ab16344b4861323a9573640f93892b99574630986ab2431573e46a94caab9b1cec85654cb8e5a532aae5c8bb1161572673d8e752b9140fe73d8e7512d21aac35795c9aa9a496c74195b2a76f3e8c84a55bfab62128421e844f0892114c22883d907aa56fc94c93b72b9214b429589690c2640fc4b855c992ce571c4b486ab243140fe3d683fb07220e244b69269126240f4487903f270e428aae3c61312d157160878970ab871b2411795c1aa524f72adfc969276e259c4b883fb12da56e4add90a29f8f237c7e3515590964552adec58120f956ee9c38831257956e63d686ab0c2639d47bb90cb2b72184cad255b992d6554c4b992190a5a14acadbcf6d207a1c0cadac729257556ce73a8f6f1d663aec93855a7824656944b553b787fa25c2acec52f28ea4a1a9d8ce7525fa04bc9d855b187b656c2ad1c52f28ea5662acbc52712c956c6187843d089e56c42509597087a113c22484532b4654444b3815712d21abcaa6811112e1568e18795a32b3a4a6aad1d5a3061e4edc4b8929b022648d447b830f2b4e259aad8c971253649dc0879572ab5f56ac94d55ad8d7e4dfaacdc9351262566aad5c11112e156a6498890ea8eb149ca3a8962ab4f4edc94d897102264b1c73a89691ef63ddc90c93810a5a14acab38f6d2a7e1bcc85755a58d7e4e02acdc9731ca7554c4b5559d822225c2accc9630d561abc4b380392505568e3098968ab2f0c2c18793b7087a113c224896d2b2e0f7c1f589632b4623dc48189692b3256747b7803b24f6394cacf92352b365682ad1d59712da0c2c1878f7712c625a4acc95a3007649ec175828d0e7e4b94296852b1eda212c37f90b4ab47184c7b78ead1d764b9493592f50a5a562aad0c9672b224972acfc6ab0d5e498aacecebb24ed566e2a88fa8ab3325c40878fa8ab2f0c2c187915aab2b04940ab9298ab273edc731922aab23045c4b8558f8a5a41e2ac6c0ad0a522592ac5c931213a243aac4cc9f197a32fc8f08c8b1ff9561e8e585990d45) (q (ReplayFast.packedGroup 6 0x2fd27f9c96315de3fcab0bd38712c639a4b0b803f2c29585e4b789631cd201fc01995391ce2431c7528e5f1ed55856418896cac273e4439d92baa8d3406ca3456118936125ca8e560fa5a23abc934560d8bce155c2f150a7a14e25aab05c96b0a12188c82f56098f561ebc7b656078f5e1424912560585e6580e129828b297958064b180ab01b64df2affc16d1c420a4c01a9472abfb00d493f55fb9eda42b4295869aa40303c40799201203557e629395f4a9530fe4a54543d8182030c8f5901aa3c72fec8f18bd517bd53068fd94c1287a3dc2afbc8310f4a54648908f6cabeb1eb44279212abe721643d69212aa2f1e94a8b55f184a60ac2a39cf6b229249f2a4fd49f28e63dc2af7c58322e942ae30590aaabdb2faca9f8becabd7259c1069262a337466c40f55e992da47744e29248ab5340f4ad455e792da0fec8a055e587f625b2857c96304ae3c9e722937ca9b306a40d6897eab2356442a889669c8b029c0548f6aab7f0d0c4bf507f922a41fa8ffd1eb23fe3dba797d5591aed570635586af1d7f259c0ab95aa9d9b25cc20e92d0ab5f25cc20e9268a32b258c4b8845108a61124227843d0942126c24b91952b5e3b3475f890311fa2404ae0896702ae4a64797921912d2259c1fe86af2a9a496c7418f6f239656fc44f88209d370ff44b355838a5a14ac7b651cb92de0974aeb4f2f92ce055c94c8f9307fa3ddc29785270a5a14ac4b2903d1eda25cc7968f2f226249bcaa991cb22960edcac1896912d64b3ca0195131ef600e4aa68f0720de3dc492e8e9b1c8a508c8868859069e536485a55c1920623f448084a1089e112422989692b8214acae855c1abaa1aac7bb8f6d207a3cb44b995c12b4a4e0479386c92396205cae3919cab831a742c795c0abb7419c9c15557a456268c91655c7a0de1fc29e6c161279955b69c388312525575629695d49e4f1aac7bb92190a5a3db4797884b10513afe4b6890311fa240447b8f771d7e14b42958f271eda40f47968f2f12e20444089956d12d2259c83386ab2b8e555c4b987cb0222259c4b48e751cee576cad286c9215e4672aabc83122121604a5590632059571e949938721013afe75f8970a15f41bc3fa556d92d2044408989670d5648d273dc7e90fc53b36ad784a11d9a39ec75f89709d9b128476695af1206113c229956d215e21944b9556d87de4a6275fc1111d7d39ee296852b1f213b36ad78f770942125c24d843d089e11247668e7b02ae0f641f583e112ce166cab6852b2ba225a2ab6c90325ee259447e89011eda40f47968f2f12e649a49688971237655b41de901b207e25bc4b8914b07724bdcae3906f2b1d571e297803b12e2571c4b2804b26e244348778e97069e555aae3d08110964e1c41890b505d64f22766d5af0942113c2298f91120614ac766886512e5563e42587f09d9b4a648e595c10d423b34ad555af88a246547bb95af2b1e14b42958f6d087a3c9cae355b18c3e578e49a890eab8f1cc437f92ba9e4f14b47bb852b1eda258c8658f272bae25c4ac395c70f9e4202ad7c963094256bc4b495e32ba2259aad7d5af1eee56c483c844f08a6579425095d112d157964b3815712d2184cacd890eabc704444b855e18e62558aaebc96f2522267494a55afa32a128421e844f08a6114447d95af122a25a2ad7c96f2b5e267494a896912e20974ae895d6ab5f25bc948896912e20974ae895d792e2259c0ab83fd0222423c94c8e871ede55347669218ab634654250843d089e114c22895b111f623e4aeb95b1122a25a2aebc96f2bae41fc4b155d792da1cbc4109387252225a4aea897112ce044412e815707fa4a648478e871ede55347669218a0ff25bc83f825f12e156c6250844f08a625a430995d512ce055cad8811112e141fe4b783452521575676d8ed72ba956c63d695b09f971b048ef50afa3964dfaad8d59b121d39269c38820ab1725cc95b89f9256946568ca861312d146564b191952b163924ad8896f0f4a3ddc250843d089e42bca8c8f6d12de20c43d28969122a574427b913f12ce3f2c4b850af894239248ca896d215e57444b44e43809643a2857c96702ae56ac7669218a32b562c72495b112de12844b895c7022225a427b95d512cd3b363578968ab7f20c44b195ab12d9419e83389629f970ff47e5929aab57259c20195aaabab1aac9ea869ca6f7184c48a890eab67187c499890e9d7f25a4ae88966ab834a64aa991cb2b8156ae01f9216ab17392476f8f77207d45064b6828d22813926ad8896f0a5a14ac724903d2b1625a2ac3c6e51f963ea44b6558b9eee184c48a958a9c93392425095b1092e126c21e844f0892114c4b9958707b256ac8e589690c264e044b383fd12e156ae9349299071225c2ac3c9730a4e25944b1852f12de1e944b8958720ce25a430989152b5639d473d8125239649bc75d8ec922960edc9c0901b12ce5534a9c82111d7d56ae4b4897112e625bc934914b1ef656ac089811112ce56cc96f852d1eee14ac7b6896f27025694ae286c912d6201ca9f919d26f61b8caea55ab8a5a3ddc2958f6d12de4a6c94c8fcb02ae259c9c095a50d9225ac403919d26f65752ac3c97112e625bc3d295c724de4a6c8a58fcb1ef6561c73d815712ce25bc4b48613122a57149529493102654faac3cebb0a4e25944b192992aa6049480d896b0c3e) (ReplayFast.packedGroup 6 0x25d43d29056ae9b259402a9442ae9725d43d692369fc33b8476e84e11fc151ee5fc91e323ea51eaba4d137279e4a6aba3d387068a20843d2896eacef1364b3b5745a062120495c5743aa7e25a2a3bc5590be2178aa3cc96b28f227bca3b574192d61afcb248f6d0aba4362b9fcb990c062e6ab9ec6f910024412b9dd45712d15ce6659878b19695cde5fb8bbf2635501ea0386cb12c95cd639b84df0ecd5cce418872310515cc630295a49f5b32cc65a8fad295d5cbe95f89e924895646ac88968ae5b25a427b861924695cae26c85eb0bbd5ca69c3883127ed5c9e76c8ed70a5a40fab92c6132ae15c8e4b5822724aa3a148ce572192e653ec20d8e8724d55c7e81696bb0a064132b8ec9711f520fecb8dce8d24ed5c662839222a9f753ec4b957179cde4952b87c93510963f2481f85092e1e581ab8ac97302663b32753cf932b713a7e179896f1d3e3a947538f792e295c4eac886b32e255c5639a8fc112c616648408831105a20cc9c384410f62560c43988db279622c49fb96ef12ce49fc45a929b12d24dec2a686ab21265c4e2f48f9eae230214b29570f8f861fdab7cc73d2df15c36396883125c15c2e35486bb0d455c2645988c911615c1e30b86191ed95c166b994a0a8331aa435d86a6a28b32cc8a28cb4a51b153c33785e7251945f68be9418ab7f0d34adf57038aba4962b80c56124b15bfe3969516acb344dc2069659114d5bf630594f0adeb5bd44b956fb8e6a4202b7cc52526655bde39a8fc0adeb109c82d56f392ea1edc91b56f1ac5211bc91d56efa26e25c2997cc172d6630529a9d353265e5bb45c7532fa65e2e9ab76cb99173626ec5c356eb8a7e15047b856e98a163bd2b73c6bf0b361a6ab72c26925455b8e03f92891ce24a3ab70c96d07f6095493f56df8e1209b43b3505b92e6120482d56dd82ba537ab6dc963068a00fc8ed56d99c8a3e3ab6bc61512d15b5628f85231ed95b4e0cd819712fd5b463f88a210fe55b3e4578a0111495b362d685af24695b2e8da966525315b265ba931f12ce2e8c5d2948d170e4c82b63c96f106a4a82b62c93b24715b0e78e8f70a1573de476f91b528d625d4855896aad83563483c881e9fc33f842ed56b989c25ae2b5fc7b3209d427e46d909ead7b25cc2b188d525615aee8168f710dfa1feab5cc6cb1f4d4cce3d6884f103d4cde99b933317d62fb45f18bd713822f52889c8df22253fbe28f85231f215566ac6869caa3f25b48ac951eacdb59b44b85391922a4e448e392f512e23a341c792971ce255ca8e6d1cd12e54d3e9a795589f333e64aac53519f324d427ffcfff1fdd3e967d28ba6a6a74cbc5d45559aab24d4a7f2d5591af143868708d091a453fb67f6945b1fca3272b5bcfed1931556e7f68c96a1c34384aad4fd79a4e3f5a7cfd3051f3d5ad64a1848912d55aceb59821512c55ace4b386b712d15ac630a858d0d564eaab3fce292cfd51a671a9468ad5f258c0778e452501521ea438972a7631e949bd566facde25a2b35c79d2cd53f167e28972a0ff58a483f558589025612ae1c22b2b8539f673e93b0aa8f24d44b5893128c2551aa6fc0a929bd5ab61b494c4a3130fec206913712ce16348c4538d8c2213dc9c6538f85264e3ab55c9730902474a7c7ce211f1d5aa6b148920ad170a5cb4554e19dc25382a68c04f29a158161be9604a6271e0c8b8878b262557be26895eea79b0dec9e65537aa6e25ba7c6c8551f195a9e307854d0b0e49629e4d3c912d93f4e8658fd2ad4b432c4ae86eca63f4cb498f5379a6f2258ab51c965010a482ab3dc971226e59eab30c6092cc1544ea89896aad431cf439d8f6cad3f24c4919569d92ca44344d3922cad371024202897ead3324549185697926a48c2b4ac613245d5a4e4ba914724515a464ba84a124515a3e8a392a2ad1b153491a568b86f252f2b44cd251fad41664ba887320b15a1e27085daad0b014c93e568388224ab2b40c963006a4a02b3fd399297959f64b884072cf70edc93b54cfa99e25d2b3cd3a31ed5533e3ce89150c16533ab39c79d2ce559de2f585e0a47f247491f56758dfa513c7b85663927e598c4b956739f2259aab38c55328a159be2a5866f258d59b693892772b2244dc92154ad836e52b2b35c9150c16578ab34d4e11ed9599e94089a5251159961b983751ed5598e4a1893525b60d9c4ba565facbe2592b30c4f72c0d597e0279100a9c33b7476c860729c15636ac68962acbb259490589972219596e9a79350acb31cb44b654d18152053ca6856579fd6557488a948d170d5956201951d2bd1591eb2391f112dd594e4b2920b133243bab28cd0d2c9f556c69090e0ac9b02144b5564bac921a6a86ec96500aa43729fad3f512d53c262f58f08ac93187430d8f6cac8f340c19c8d04ac8b38d4719944912c5590e3d8884b2425590634f8a0d0d3958fe85e90f512e558f678d903a9da33b44767920aac7747844b651a39966274465a5309a612468ab1cc5810d7e1a8ab1bc7b1103d448e3979122ac6b214cb19c4e10ed558c6296852b222d50b6425942cac5f25944299222ac5b168443488a4ac574b144fb92ccac534e444b4562792e60ef40959482ac4b58247b6873b103d3f164698fc4ac4705540ac8f6aaa7354e44b1562191aa3f84452561fa84603dc07d914aac3b3adc7b7561b92d62f548fa961997be))) (q (ReplayFast.packedGroup 6 0x2592c41c8591051541e3049506a4f30b4493c5881b0c6365ac3fd11517955d26ba488a89fef445498d50d3a646480e90190d2af475e8c7fb587d9ffa4c4c7fb587b85463222c3ccc95194d61de98d9314b0eb32f4c008ce2a1a3434448750b197322e6cabf8f7d216161ae7978dd330d561ce67b9650b0e330247ff586fa22a2f2c5ef586d92da00f416b91dcb0d736346cf93252a1561a6b7788acb0cf25d4b839056b0cb3b244bf530fa61e46b2c31c3d107a63dbaa59c6bf29656186ac196f6b0bf4e1cc1e585d8f165052c2dd729307961667609422b0af1e0ca16585589b2177ac29c21124c5614602780a9271d613e04280ed21e561364329848b0971aa496558498b1a572ac23c2231f6d45ee2a585552ee94e6e0dd939aa2e745cc8bd584592e6156c44892b8b087153c96f58419ef2560a9b6c03526d960feac18820b07b212c39a8828b0771aac4b45839adae4f0c4b450b989a242e49e958378abe5a9ac1ac8310e5a20aac19c91d123626029c6c5072719476636291d914121a7ac18c86512624deac17cffd1fed60b63728e94b05725cc49f96752d7960a630386091ed9555eaab8964ad2b25d448a9694b04f406c87457f1a29e5fc2c12cbeb2f6a2fb2828c55f20a160664b986fd3031608e36392389f073e0ca1558218c3e58e2c0fc58d0c261a72c0ec6f329494fee65993fb1969572e39295cab037157492c50239f7a3dc426b9022afbb49dc93996292fb9606644792b8b02f259c2f3854f257d60564948980b02725cc2ac88912ee5604635f86a6b01f163434e580dadae06dc34e541f911e4acac02cb8730095026b9e9409205a507a8d3d1a712e55f8638397e0b00b5584c02580ba35e542ac04d65b26a9601ebda8f6eb00b4454a7e97b2b007216c91c57c782465f1a858c5f30bf23dc27eacbeb17e9469e49f8fc4a8c73df47b8545b913e48ba981c47b296d5fbe88c97eea35346a47fb57f792e65fdc7b64fb388d64ab2a86c7831ee15176338866f28821e047b85329a652434a997c41f2a39595e233846b12fd5e1e37f90b4af675eccbc39656a34b5e1cbd991a4aa475eccbc39522af7b5ef4bd99787265e5174a868fb32606516ca3191a71fa93fdebde8ff6a61b5e1cbd9930ca68b5ef49a250e5af7a43928d0d787234146a6bc397b323514c66bc397b326314c2ebc397b326155586bc39560a61f5e1cbd9930eaabf5e1cbd9955eaabb5e1cbd9955c9fd35e1c7f45115af664452983d7b32f0e4c1a998d7b326613f76bd98fdd177a2f4abdfd7bf2161434ebdf90d2b0035ef466957ffaf662eeabfed7b317715feebde8cd4aff3021492957f7a22e158495857f5a076519abf9d2ed1ed55fc642b84dd0ecd410e38392b6a2f745ec8219098afdf011493e57ed92ea4b4c4de9228afd73c7480957e9ac5248d2bf3d6d7036e4862a10c66f28415f9601b936cafc7044494c57e1927e5af2befd29b2fbb564491a57dbab2245dabecc857298547960919298a33f5eccbde9787233e3fdcbe091e4aa175efc995950aa2175dec88557d790a65f5639a8822afa74c6c98bd3171ffd5f3e4b3803f2f9d5f4631288732de55f3e4b38111081a485a910c96510a64882be6cebb1d223dbabe5c6c10c0a4f0abaac5052f51545ea8b896c9e0b3c14baa57c9824a5f1e0869298af8b25b4206927aaf8725d43d29698af83468c64f57bfaf7e25cc6f289411bcd5efe6f296b51bcd5ef666487b119955eee5f291e2af733e4cb5a887729055ede23789752c524ecc5169230af6b19d40f6896aa73704449cd57b3975e5b5c5d8554192d62f5c5f19540aefb25d4bbe92d4af634e2c4b657af9c9e3dbabd6c03d22815eae7978d8caf531cc439b8f6caf2f223c4b883fb2f2d4c16982927eabfb0d14afe578f92d218a4bc757a78b32481abcdc3452f355e964b8825f1f514f660ae93d8af473ff498ad31523595e864b68f6f0076579abcfc97104be11bc93b579d84be4932bcdc03b05615e667fd93089e6b3cd47a1958aaf2f11bc12f836d24ed5e5612f9274af272fac0f48becaf2307b4bc7cbbf17da2f24b0c578d92c601fc1a295389e8b089c0ad820d015612841044f379e6e3d14ac54febaf0e259458094e91fd55e2e3fa8a270fe55e267b6960925753fce7f9978795b2563456d578597962f7cb9b4f339e663cfcac55783aab632aabc0c46f06da435c4de92d2ab6b1eacada577fadb23daabbec9db22c95dee30786111ed945e64b7917914464a92bbcc96f10624422a84d5092d213bd681687e70fd63bd2bbbd39925d55dd62d09258aee7433450a92aea7fb25ac36593fca53b3e8c01f929caee325c47b7825d20c95dbe4b180ef2ea15db67289750aed7184c90c5769996645c465a57679ffe2fd4604531399664c4c65a56c38e8a258c4b3896d068a00fc12f9579260148ce9199236a3f347e4b61576582224a6abb1d2bd1cda4a42bb0c13125e53ffe9978ffea35b4cbc8d65001a65e400299cd32f26713ed69978fb4a33f4cbc8cf51a9a65e46a28f2d32f23c95d7e4b8846f06ce49daa29c9632af2514a9d7c96f122a44fa919ca0b24653cee7aa8f3b275d5d764b88f6b022225c49e8914b211d5d6e2cc86c50bbd5d6690783fb07e55d5e8188fc4aeab214c9eb575388da4ab2ba8c96300724df2ba7c59325ed578e3d695e2a0af) (q (ReplayFast.packedGroup 6 0x25d2a92c97310ca5492957c96b12e6158ca2691df255e4b3acb1cc9f23c260baa92c96b12e624cc2b190a92a4a5134957cf07255d5d56c5a8211250551763bf945ca2df1afc4b2852709c245bcbaa8f04a28b1afcb5986a29f5b3eb47be9144b2c33b8c89d595f9792586acaec50b0fed651626c994523853c96426893d0d9a48e279cc3bf2ebd4abe9578f391e4a3dc2c3bcbd530ee25aa971c96515fe4b8a7f8cff12005656e39688a8b273505426c9938b2b3470ccabc7f714221fd2c1ac5273069655681e95b2b2a741bcaab5951ab1a02aca03594fab5214ac412594dadae184c96a594b83765d82ca4d629122a5fb2ca3c6131e39500e4b586bf0c0a500aa07c857281d54be38388572a5d463e98b918f26195c668009338adab1b142c993db2daa5c62ca2c5f70bbd44462939110b28734347eb58ad815662b2782c9650d8a214c7825941ad6e32aac9fcd0f1fad4bc60de92f0aea7084cba9540392d6155c3379402b27b40eca1784d928cd511e9ed9446b27727bc86c59399dfa1782c9bc60528424b7ac9ad31d317164c69ed99311ed964ce0dd9036b263137c35f8fa6b25f55e47b74fe78c0a50843234f219e4240b2821c9731262410a7fccff91fcd5e8e88a97a29fab156495c57a3a6365e8abaac9652eaa58baac4d5891fa964b6108937ca80743644f79402b257586cc3856eb962e5bac58a592993ba48a2c56c20d029a62b2c93c0f522ad64967f49320b24732acc90ccc12ffd647e6778ffab23b6234c0097391ffa57b498a587792d22efc8fa9876b23735a49ba590d99126432c8cc84b2e65645e0259260b16b62d44b8591599fa3442c89c5d50d8e45cca3359118e1244b2c01c93d3005643e5cc81ab173564368d591e131195e460de9790aff35ed4bfc896aa7db24f49f658bb81da03c407798baaef320c4bbc990b93da4a9ac84c2112845641e75e936ab20b0214aab5737909e149c4125251834a4942bc8c96b045e409aac4cbd712d65624bc89736b11f623c5cc5903a4023edac80d605201e3daa7f6cbbf233d5b8e4b196e312dd5b2e7158e272d955dde0df8e272eed5b667138e292db1584e76d8edf2c2545ee434860f22f557fe7128e232bfd4ce699c8fec9f6b3ed47f6533ba6724cea9a2cfb526753fc6bdf8ff09ff35efc7fc57fbaff64d12c7fd7fb19d15ffebfd8ce69f4b3e94bff5353a6a65ffa800cc0f20015ff65d297fcb1af635c4b856c3a26e5b0ab36d8b12cd9638ec718974a1573b6c85554efad4253baa22d70728894eaeb6b93aaa84f168ca13584d91a66132be8d7d112e957f6afe896c9e8b06dc7a25781af0225d2c7ec5272e4959fe712967eabbf577c4b154699c6651a28d8cedf1dc246c2c7dc36502a20ff4a664e7dad66085aa83c7a72a0d4e6e1ba939aa6db02a49b65773aee625cab38c57f2ce13e7eac88f9e9cff39fc73e4fd18e123f427e7d5911f9d5f3673997ccafcb0564bf251ad807203bc0cc804924c16366c6c91aca84f137c35f9426a4e749cc4b8521d836e4872a8dc8312a35611e4b29575308e25fac7cc59931cd51264b5861d0a121afc8534e4392ca03bc72154778d7651da7e5c5611f95521e35f9486b1532c5c58a98a92891521e4b9893f290d3f2e4b5850b1f9563de13392a2b1eb406c7db58f3ad66083434e51a792e615848d354a3807a528ababc14f02963daaaafd55f235945ae92a916b1f265d5ac40d8811b2963c639a88a4b1df3004c3858cb92d624fc35f98cab1db1afcc75c6050d4d63a68ce8e65249d608e49c9822afc35f844b958e78d7e181434d58e597ea4c5ac5cd8b92f093ffe6778cf6a61b4c347ff58e388de4024bf6582b90965092bf8c7072fe160d64279834a90f521cc1558e18ef613643b94f239e464ae2c6bc97508de5fb4c6b929ab1bf445498e58dda63642c488a58db90965cd2c6ccbbf2abd635e0889008b1ab20c43968828b1a7201ca9b58d1909e538c41257d9a29e5f62c67c7352fb15af64b9893f0e06219cb5e57d98e0e5f62c66c96b127e142c36598cb8ac6544a92ed25b13264972b64d6c92ff9600665f9800b18f258c01f9157318d632636486a2b18f4a0c10686a2b18b08444bf52c9ab224b22c61c9751f225a52c5ad423316963069e783672d294876b11921cb17703ccc5d58bf92ce08340aa97ceb17b14acb5058bb92e20d9cb2b9064b0231664c0858b9a31e2fd2c5bd0050561530e42994c29fc31b2c7f058b5acae62c2bc8d1151f025e44abf52e3a22a4b8c5cd58b3a6021dc2c58c97124ee26b493857e5816a5f92c57c82d108e20a2c56c22b041162ae0fd869aa40b445c902518fa3ea2f5a971cb7525c6259a87acd951b2e43d41e983d1231d62a67c096eab14f2fac5f6980783d2601a9cdc14b273556265eb8bf52e6e5624af658a587a249dac51cbeb17da57b40f681e923cd475e36091d6b0a7065cc2958a19fca363293ad0b1261549ce93989db24e9627ea329534aa1b32cc65a97392a195626a3e9114a34760048d19588b13b329cc46589bab1a081c34d589990621cb44104fe18aba3f82741ce8329054b8e88a97b325c62e62c4bcc0d200162565d197fca25f069c8975893881a25c2c48c1552ec155de1689576b11f47a45cd550789ee541ac46ccbd3001622e01f95eab1130af416291d0b10f4c8488a5885aaea) (ReplayFast.packedGroup 6 0x491e2f59246a24f200c89359b39f265dca9adc54f326d664ea8e9159249966c64ba861320ad668e4ba861330ef2454cbc569792ea187cb4b526d9d6a49b2cd2d9a512ea1e744b48613122a5a5442598770a5a14ac7c85877a8b63e82893c7ff205a134c893526d9d5249b2b4cc9750c265a629cec70925d141568e187f6a327021ccbf4fb39d6a3aa47d94f419e823dc27d9c9730266499a758d16112e55d663649652aa3f632491556cb821e0484b6559a5b34a1e64146991912d94c0e45a88b0ae730784a8e59ad82ca1a8a8f1c3f302ca603acd2d9a506da25c2cd2c58d334a12844b490cb12e2478c4e3825504b6258ccd697392dae18143078611260625a430886ab33514c0e981896b12ca08bcc28805504b609544e3879921961084a8f8f6b2eb24bf429696a1021e3e8442c8eb0ae731e6425089690d56556435195d52e721a7436489650a5661447d991932eb2415496f854d2a3d3ece25089692e6225aacd6c97123c6096c12a89c7334a1e642508969335a3eccb6b86050c1e18449ce959125fa61dc4b29851045e3914a8f8f6aa73b25a4cd2879912e2478ccd68fb30c22183c302825b04aa271c25086ab08424e7430886ab33514e764b2805530a208bc9ce8965045e1e640b0997f1c8a547a9ced39d014e547a9cec2551ed64e7409699a2acc314acb305303ab1a5bdabaccf6b1eee5a8444b8f6d2f123a5438496f4aa17542ca5091aeb0ef25a430886ab3351668e92285ef03253ece12d8255138e12844b486ab2ab21a8cb9c869d0d922594295985123263eccac8854d2a3e668c7b54fb392ca6144364825b04aa4b7c82a997f273a3ecaa8fc96500aa5c4424b849b010e06f4b29955701e203cc80d98f52a3e049cc3b92f09f671724922505592ca021c0de9653203607a482a5193ae6225a2cd6d9a5094225a4b98896aa3c71e64c8c896c9e434b7c9228efb1e41547e4b580bf0176547c8a081e720a96526bd48fc0b34f213c2939212b34b258c2108971334a271c1f9816518020954cbf8f7504be33648fb858d177e4cc4a008b731fea4d4c5e6933723e233bc4b486ab2196669c64593453292397c72e8e5b1a323fcccd4998712ca2c045e494e917ca478cc4b955b268243949a399ad112e35acb2d8aef2a4664d4c388c9323265ffc67d8d112d123cbc7d99759045e049cb989876b35b25a4355842112e21634cd289c707e6059412a997f1eea6524cd4896500aa500472d8e5d1cbe1e6486599ad2eb208bc093955710b24c0c2a696a11f42560cb989027336225cacd6c3f302ca25a4b98896ab0ef467482a84351d223a2c93753039cb6397ccd5919d20aa10d47488e8b24dd66ae77d99aab2932efc998897128022dcc7fa9353179a4cdc21099a5138e0fcc0b28c0104aa669c645934532fe3dd40b0825f19b247dc2c691f119de25a435590cb3292225c6b58d191fe666a4cc3896516022bbc5e4805529d23914a918be523c664d4c4b98712ab6324c9a0919321ca5ffc9a38cfb2cb63444b448f2f26063ecaca4cbbf266225c4a008b731fea4d4c5e69337084266944e383f302ca300412a99a719164d14cbf8f7502c2097c66c91f70b1a47c467789690d56432c68c8ff3330e2f245f291e3312e556c9a090e5268e66a44b28b0100aa53a472299490a9a35acb2d8aef2a4664d4c388c9323265ffc67d8d112d123cbc9819876b293095421089c707e605844b28e4502ca65fc12f8799280225a48658efb335625acca49759010e06f47bf99ad25153ece1f981650b1a25a4355896b30ee18142a6977525be19243515303810e06f411790f32516555c98180f101e602f405f80bb06a23ecca8f5877ad420fcc0b28c010f3247c467789690d5625acc3b8605332646acaea9583311a59cc6718dd319ee3434b278d731b1e4d6ca53950b235e5284cd8d6311d2952864b98d81217a5282cd7d2a70c724422cd6d02d20ce4a92cd5c9690c0a64dc96f86a31002192c32686f92f1566a642785272e723e8430796a0b34f1e64425999cb34b25b439688310f32212c414568d8c1e5a32c85d0ed205a642acd1c1bb25f965fe0b3997eb3431b249f7599d90626672ccfc9652aea25fc1119652b33b1cb4414599b92d608bccc7590592ca0ad4c829004b3331ae43515997825256baccac1290325664e2c683f302ca5902893d12722b9664696192cd141a25aab17c50b205a1bf449f87fc9e031a84780962eb31f25ac240998d82664672aa2c96b09025512cc5c6ab2ef61a72cc4cbc92c335864c385987a63e4844c4a4faf8d823ebacc2d03d1d2963d6418912331053ac64b28eb131e95d664b2822f00aa4e3c146842104b65d6480d80872ca53ac67548eb1059d5c464b280ed2e21660eb5991bcb223508cc88598192e604a41de9482a8a31554a28575984aa5d64cbfc1611ed565f630986ab2e7164d65df8bc9326a25a2cbdc5272fad65e69188a2d245d527e4b280ed2d455ce634e89f10d4555661039558a67f327c9a1933f196632d4b9c8cab0f06556ca4f997797ea4002cbad3cf114965ce95b89fb21993f2e4b5893f1f95648eaad9922a7834f044b5597192c62bbc7f5553dab2254f2cb7ce2f1c5a38c4a45596d99825feacb5d31523ea25a2cb3c9692632659acb4d1e11915659e8fa9314b117622c4b35749ae922292cb2c4a10f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x258c4b6902b2e5260f2ceed9db2b224532cedc55f288d545e39f82912a2d5f0ebe189749d4f20943e287faae075acc35596db12cd3c86bda9468a92f0d24a4b599fa0e63e5651588a6a6df4dbc3c68f94a2b31cb4411896300fe55b2a3dcbc92a822f94a3d58479f26158c8ce52959cc2399c94a59ab90961cd43838766a3c739cc7359294b3af5accb6b81f30d3967464b1945526f93a3e12f832ca03f04bcbf159ad92ce258c4b6803f1cd24f82ce2cff3265a2e3cc4a8bcb260e62e44b45853b0a6259a8c9c9750f4a48bacd4c96733b31604a55518fa616463a7f7d9352001557e5eb955ea4bb49744b3508da0de48b2ad7c25d272d5ebe4b28b0129d25582cb1cc8932c54e8630297cb2742259acaec84f32b955feabf921112cd56064ba861f2b01499693295792f5d54164ba87ad22c154a64b2805521ba43a4a94546192ea24c4ba5541383464572abdd57b12d9525e2059496a20723d447b9102ab873f24414950b8e62560ac42c9632b1a149cc4291bca94f100ca814fe59fca35cc6c694a72a15659638492d0b2375284c8d8d9ca8634f6420183f2a8e351c4a1858c9b1920a344b6879932314dbea20878f1f29668e29398eaaf87120483558c9b19225d44b497c3279e1e74b4a57c3b19225d44b497c30f3a668abe1d8c912ea25a448a86130d5625c4cd2842112e65f0c9b799652f8625ccc64897512d2184c35589710842258cae198c912d225d4be186132ae1570e4b280552b8657ccaab906f0f3a5a64a0996b53302518405591252bed65964b683fb0b1a0fccc0f955932ca48c40fc945b2d6a20847d0998112c64e1c42c91d1200a5414999974ca8c325944b995931f6e03bc80d922ba29609ac93557c392c656344b998c912ea25a430986ab12e2669421097c32b1a25cc4b486ab319225d44b88421245625ac099879d2d32518497499812c1e56bc384908d319225d44b4879d1fde5a52846c96500aa08bc80d971121d243cc8a599bd10b241bc7bd908d205a22ec2c08fbaaf8725b41fd858d23a20b4429389652f865ad4cc0901b21ba0ad4974522bb19225d44b4891524565a5ac1acf913091546e391951aa45763243ce8974b193258cc64897106da6694210922b306a25a4302896b339a25b4cce83fb23a20fcc24d84a12dee259411780552b1a5c4480299d9339d52be17094aeb06b48acc64897106da10844b486ab0c2260d4250858d335148aec6496d712e20db4cd2922b12da0fec8e882d705a2464cce2896512d21814309860f0c2225ac11799492b1a560ccd697111ef210ec21a8f6f32fe049c80f59adb38a2594c6489690c0a25ac117922b12da66944b883fb23a20b4416b836d2b1a5c44b8e8f6eb38b464cc648527109e58dc4b4860f0c225a828c9d22b12da66944b883fb31925b5c1b6919302ca63242c789690c221aaccd4519392d21814307919308d66534ce286110c1e65228c9c9690c0a25ac308860f0c2625b41fd96d706da41ac914847f092e6714ca4594d8c0a25ac24d847f329948ae41898c9336e259402a89690c0a183c308896b224608bc3cc882110525634ac1885924563de48c958c992c663244b289690d5666b4ac680ab301d66b62c699ad1d1e25a435598c912e20db4cd2842133a225b41fd91d107e60b4416b84a108761a8c36499d6b35b3a3c4b486ab3192259402a8971334a10842c799ad0d92478c4b6999d07f6474416999ab087610d4233846b308e10844b891e312da0fec1b68e8f335611ac2338435087e58a4cd291d105a666744b4936f0b1e05440b287a90d5663244b2885906a24564ccf957520de396ccbf8f792b06153491a8f21237e225c74c97031d4e5dd2c23d21f308d66aec64815102ca478c4b699a512e20fec8e882d705a2163c4b486ab335a1b249b7836d2e3a3ea480299d32b225c44cbf896b1ef266acac192df0c92225cb53504d879a55d28f1ce8f0f526462747c9690d5625c41b68421339a25b41fd858d1d1e5634aac91e29d1f67344b699a512e20fec8e882d705a210841b6858d333a25a435598c91d1e67344b699a512e20fec8e882d305a210841b6858d333a25a435598c912ca01540b299ad0d9241340b282d305ae0b444b2836d06a20ad4951997f33a65c74233846b333e021cb98896aa09b3edc078901b2e3a595c24d921f08fe5cc44b54e8f87e6126c25086a30d92675ccecc2d312ca0154b2b99d9200a3a3c0cf904d24e56766b88973112d5675e4b280550842673c7b797112e6225aaceace871d0249cace9c96520363dbc0419652b3a31e64c8c59cf9d1e49c4744904d9d02064a790c7991e4266ac3fc904d12d61c2482d571bae364a6ace6c79932313a3e7478e870325547e81e9700a887510ca8f4fe78a9e3f9ac64c527319212844b486ab301d6326293897106da10844b4936f306943764b2805521ba63247db59cb84d60ed2af2c0a924f960d63cc83f3306a5792ce4ce653379671e099896ab38b25944b5822f12da5634ac189631ef266748e8971132fe0b4c8028087024e467423d999eb1d71b04c7559c38a4e5f2ace0d0e5268d66761fb82d523a14566a8e9159333a4742cdfc8591f41567601d959cb37b0544cddd397032566e6b6e8f6ab36f1e64cd35405a80a25b2cdac6b923855e2e23f8351243d654eca9978aac2b1cfc14696151051) (q (ReplayFast.packedGroup 6 0x544c1fe906f22625b649459067227e4e0c9c3896d007e579a968d9b9026259cc4b5526da4da49a496887092c2650ecbf5958d21961eb4296852b2c2650ec7138915007e39ec4b882a12196452c12f95db2d5d39ee01f8403287625c4898914b2f420ee480d900500960d0c73d57eb92da20c44b8914b1ef65fac18b93833216419c9789402afd700e47bd8e272d5e568c833807b2fd539eea6c9260ac2766e47bb96131ed9409e80293849d0b1284229844933da3ae44b199032bee25cc4b2861308a24864ae896b32dfe25b4201803f0b321a6cc7386c912d63a14053943b25e2409c043812b2ca602fc8a04e8592d667b4224845327b266e4ad591951cea5b9e042919cabef24543d690cb12624ec44b8886f10da560cafb83fd12ca432c309803f04be096ccf193d927be5b9c05386c912d6021cb29919d24aa3a1480d55f792da20c4afb92131f7213dc73d59e38c264864b5995d1122a5f3ccf18e45203646fca2f9452b207184c2cc92f6b34b4654cdc592d909610840a889631d72128430999ed087a112422984970936277c3d6992d12e666944ef84a10936125c229843d33da3ae44b1884b089264b44b98151320657e44b6825f12e1640ec81901f12e1640e4b2805512e61eb421099030f5a473c72299b92cfa27147f1872d12d9473e4b295f912da097c4b859039c8a66e480a96d920de1fc4384972129f649ac8369902b34b25bc48a99a52c2a473c49a92e912d63aa4b558133286e24d44b5842100aa08bc8ce99c92a8d50de4b285272bf220944b69385080600fc1699853284625c28e7c90f113e21c44399583103d64b63d690cb12e264b43d695f9239e25b2c96c965325a184c4b883fd0f5a3ddc9cd811112d650dc3d692130e5a14b429599852b0550de4b691c729e164b672291cf12da1cb44149387106225bc12e992d2cfa66e2c96ce4500aa184c49887ad08422194c96890f20de50dc39d8e94b25b3914b2e80f312e20ff4498886520364ec408a896f24de5b641e483cf325959f603d96d901b254e28e7d831239d64b6c968f6ab3734854cdc543792ca184ca1b86c9045e544c962896b0ac218bcac186a0a86f25947db959320f6406c09399bca877020ca1d4e3b92e20ff4bb2d76512e13ae675c896f0f4a38eca1b84a11d720fac1eb99ed08a210f422984970936277ccef89630e7e25bc3d2956312ca40ac722967d270e4202b3ec963007e25bc48a86132cfa419c03c97df12c600fc4b898b11f523b140bb817925064134932567d92c64bc4945953912d641bc07986bf2b5a59f484b4e3bb23225b2cefc97102223ea275cd4370e7e258ccf68451087a277c75c943707ae1cfc4b199ed08a210f424b849b13be677c71d8e3f053238f43d699190c26212c7e1912b30b23f0c42589632bae1bfc85a877d1d1a4a6ca3a99f0b0b3560c9ed89632bae25c4c588e8d253651d4ba8959102ee0844812926130b225cacefc7ad33bd3ae64b6803f068a559475c807f33d20cb275cd195205601ec95e87a52ac625944b1834512e262c47d4971d1d72044480d8e45208a40aa80ad0152db1411603d9538b3e35d440bb9260a86f258ca1b99f123a93a8680a928aa86f25bc4b197292df567c63d6896333da114421e89df33be64640ae87232ac625944b180a92fde3a34aeb59df88a210f4ce6884b2ad64af4bb199deb25b258c054803312fe55d4c964e8d92e262c41fe8ebb25363a347b79763270e4202baac97107fa4192b3ec9632cfa62ecbaa57dfab3e184cbef515baec6456acefc07b232a3daacf6d9ed33be114421e99f113be10f422899df12d267b4a1b89731d42212c3d692a30e125b94b45896f12c64754ab587232146484cbb190b5106e20bc3bc877b208a1aa4ad190931ede52f43fd504589423de44ef843d08a2677c4b499ed286e25cc750884b12de258c8ea872322564f6c3d6956b257a419cb4592a30e1242d430986a3229a1b1c82259f1abae258aa5ecf7f223d4116ac890449d4350dc4b989df0936125c224843d08a2677c4b499ed0c263de439f82911d420f7c4b6926b25a23a1c7c994bd1d761eb442597271f864204cd3912b2b1a4e1c4b18965257a5d8c90090671ede56648a69591246a23dca2354bdabae258aa1bc9df0942114c224843d08a2677c4b499ed286e52f4148896d11be1eb442587072e6a67c490954bd93be10f422899df12d267b4a5e586d8a5a45d477788230e8e1daaa5ec96f0f5a212cb9394bd2ec655ac4b154bd92e20ff4cf88fc924264e1c8ad54379c5638a490a9437254663dca5e82cb05921eb442589310fe225c48a698b120de0ff47468f6f30da669c909958d28ea44329e3d1c9121d67ce3098f6d207a56a431b99dab3df14242b196070c5a19aaa5ece291c564854a5e897312621eb4a1b861312de478cbb19295270e67bc19c87fb0fea2134422896323aa67cc4b986131ef214249e3852d2b0640f4cee53c792e624c43d686131042679c3979123207a56a49e392b1256a3d3c8e459f3a4aa1b249bf99f10e5a2082cf8c6131ef2560c295886f33b967beaeb8962b3db677c4b7825712e167aea3481e303d625facf4ce711f865634a9c59e78d521ae435059e18072476acefd9df33c209544b859e58d761b1c8e159e38c264864ae896b32af16786ce6896cb3bf1e947158e293232) (ReplayFast.packedGroup 6 0x57844b38ebf2336114421e845313be46549738f6f2fde3dacb6c80872e6225aa8dfc96300fe12843d695e112ce114421e844908a655ac9498e671ce64ebe355861330424e043649254a5cf67ccaeb8ebb24ed67ce12e8970b13757844b384a112d21aac3099218adab25a435586130a4e603a729c3fb12e15526af08967094225a4355861312ca149cc074e8188923a0425095e112ce25a42298e8b0c265712cf1c97104be5c72a1cc9352e4e212c3d68f77232a0ce488287f70dfe50e2a1ed01b2bc2259c25091951ede3dac88c8045250e43a4b59943c9d7f3afc30989689d7f3afccf1543db04225aa9efd0672aab55544b44ebf8dfe1eb439892bb0fa24202cf1d5e112ce1284cf185810d3a1aac4b459e3a33657844b3844908a6128424b85270a56560c4b1896527aa3ddc92c8f9312d21aac48a93b10d46405432b8f6b12d656e4745863d230e3f3c83381e51fb2086c73e99e3339a25b2cf1c963068a00d48ed519b92c6466ccf1861312d1678e25095e112ce1604cf18e2b1ef238a43d686a30d3a14b429594470b7e4afc9228f9f1096531c4f4956b12da40ac93f519babc254444b359e384ae25c2cf6c25725355786af08968af5b25b42018e2d1c5e5eb2c8cc9632af2646275cc4e30ecd5706296852b25f5646680d937ca5f740f47b6907925f55d3e4b18195272e406cc96c07f2a71578642587ad0942184caf0992d0f5a212c250974f2b86258cc8c896d007e100c30995c127025c9c75c90cb33da114421e845313be678c3d6884b09425d3cae1938712c664644b6803f0c2657049c099ed0892114cac689a31c8a4e7c8cd9289232a3afc8338e6b1cea581cadc59e3b3c64e1c4b1896d007e100c30993df270e258c201884b0f5a432c309958310321bfc95d90b512e250f489888f71e96097ca9c9157318e25bc8338f1d246a4b2c2cd8833254a40b48c895911ef613643c393852a921d9c149943b11c23daca208e52a7bf4e7c97293df23d6514acf1c97312e2096c12f896f122a56a47ba852b27b2678aaf0c96525ee578427096d4ae9f64644b684032b8212844b197270f5a3ae48658613087a277c76e8ee12e9e164c4b2989b0d465acccf9897325ce4e1c4e2896f275e50f48df52e792e6184c2c9989b12c625b4201943d318d6466ae084a1325a5c9c42587ad1d72184c21e89df334e64648518723242620dc4b2896f270e44acac692e71dc2164c35196b333e64b444b952e7ab1a1c8c4b1884b2196184cac193830dfe56d44b990b511ee23f44b883fd04ba44c480d953920ce01fcbb895a325cd4b464b1843d13be25c41fe825d2262406c9bc92d0a5cf4b2c8b988e125cd57064b1992d2e4e212c3d68eb92196184ccf6843d13be1b243628a030d8e1afc4b295c11c8a4e44c8c90a30e46484c41b882f12de4e1c895868b2bee1b144b289630c2625c41fe825d320623dc4378f0f12e644c480d953920ce48d2c81ca030c261aec363872332065c248e459038e461eb44879709212557deac193830dfe56d44b990b511ee25c48b983fd04ba44c480d953920ce4b2a9c8c4a10d92280c35f86c512ca57044b1992d2e4e3ae4cf6896d27223b74afb990312e624c438388df207a43faafbc963007e1b144b28e450f5a57dc9c3983cabef280c3d690cb0c26455c940869d20ce25c412f896f275e24544198819254a3c74cf2902d119e1364afb53918942258c4b699ed0d8a25943648a030d7e5704722896b0d8e1aecc96972710961eb475c90cb0c26114421e89df2b864e1c9c890672316277c21e8eb90d8a25944b6840312c61124229897104b6406c08a926f1d0e3a44ab3518ba2ae1a74ac188190dfe42d495d8f4b12e223dc12f92a51e3a25bc401902d1066462a9e3d093278d57de3c39466b20725b42018eb9087a277ca1ec9712262096c80d5391a70e258c4b6803f080639143d6861325e254e494296af20564e44a1e98f30a5656a48988972ab8325ac4b1884b0f5a184c228843d0892114c7bb91952b8603b4042938724aa46747398e6b1cea55b4a9c896d2b825562c96ceb92196128430999ed08a210f42248453092e126c4ef8963325a640c4b295f712de49b47c9961333da01ec03f99a4ac2725c41fe825f12da584c9ec99b91eee465473a959b24de582cbb0808512e64dfc3d686132b5a1afc0e797112b1a4864cf795b6a6ff4dfc3648a032e224954aac8e732d661aac94980b9242d4dfe309937f27063b7c2cc95faac172594076896d2196184c4b597312b5a1afc92e9513259e582c762906f0cea448c96c83091d920cbca9c897f2b1a5b041088e9703564864af98845109a485c91686ad26de3e8c2719441247a3d342ee526dabee25bc4ef84a1320625944b199ed08a211242298497093649b49ec99b92fc625c29c1c7ad2b6d584eb6c92f120de25ac35f905ea5a3406ccf691951ede3914ba8526d9c4e029ca1d807b2db24bc4837907b12e6520c4b8914b007203bcba896af04223a161a09422abef277c2508eb9320625943d689632196184ccf68451087a1124229849709362454afb897308363a14296958d0a5649b42508e850a5614b4229844933da3ae44b189df320657dc4b989652196114421e92d11f26563448a87ad2876584c09592f120ce01ec89f9383102e25b4b0a9026ac2725ac49a86bf12e2))) (q (ReplayFast.packedGroup 6 0x405425095e112ce626c228807b25e225ac30f86bf27b940564b4989b08a2258c03d92f112d6187c229958d1f1e41bc80a852d1eea1eb4af089670892277ccf68e812b6215343198f6d259a3e4c425904f0fe21c2476659ed8a5a3e42c4dd5e112ce1284c4d919512c603b4cf6852d2b1a149c295929912d214ac2968e7f2b223e449c84e7f8a5614b43d6845313be4bf49e6896b12e640f4caa86391d014a664b486130d564a64ac8939111ee48d294cc613232a05843d6845313be4bf49e6929912d625cc7c98e7f207a655474093b10c664b34837965d10b246facf6d5d112d1626eaf08967087a112425089df3136419ca8894f312c623dc481807f292655244b495910a9a57547c599ed12e2160490c93812ab214acac185d7207a448c7bc991312e666047b592152a9e4464b42589bb1361284af089670f5a258c228843d0892114c24b849b13be1c8cab190b32ada23f442597271f8644acac6903d12e625c4c418f6b009e57144b5822f2e2a5aacaa287091d2243f2ab6c4a12bc2259c3d690b33136114421e844908a6277cae2896b045e1c8c4b1884b21463f0cab5956d257a432c74e884b0e46237c38389312b8263848aa86252ce2447a74ec9732e2a5aacaa2998f1d3a3a44732920aa1fb4804ae350b38f5a57844b3844908a6128420e818f032225ccae2919d20de212c859589b8f5a212cb9951b184ae4a52ccbc9731ede452cccb588392de095cab592bcab8f571c87754f3ac9a25b474095910f5a57844b3843d0942277ca88896300f601fc4b491950c261534aea872329e62164c4192132256560c7bc8f6b12e2184c4b3858127021bfc8d892bb253649c43a7874d3136618c8a5915d0b7e43f2a79c4a12bc2259c3d6964d12da258c4b4861329e63a042a6807f232a01eca889591087a277cae8927d2b061c8c42590a30dfe504495d50919096424293ed21512e2184caea89630b026084ae8955912d614acac18e431ef23dac02890e9017649f41ec926f2536452c865938312e54f7e687964eac9b3a04ac8843d2f493a06af089670b1a1284af089671d022594cbe89689d034e443d695e112ce114421e844908a612844ef89631d0225b4b2690672a2201fc03d919512d2184c4b895492baa53cc9ef92c711ea1604c10906327025744a55955912d61b2429594471ed667cc4b888e307c20f7c1ea97ef24de618c8a59042b3e767cc83081e92b2a3e4c0958e872d4e25cc89c9382ad473e8c94059ed92e20f64cf6997ea9e7149c909853527b959364b187ad2bc2259c228843d09425934ae2896b29e616040f680ed1ce625a430986ab31fa4e04aac92df0d925a8c9689292a9e753cc4b8896308a2128421e95e112ce4e44ae2896b25e259342c084970936277c8ca89690c261aac9c095d12baa556436386bb0a56511c7b58e9912e225ac4b394c731364914aa785ed03d2079c0f0918729523e148e44e99a4de452ca738e991d0953ceb268e8112da258c3d695e112ce114421e8453094225cca798e732ada42b47708edf1db61ca49c1982d2196478a856d0ad0a5a1cbc41054f3a9e65b64978911ca9e7128421e84512bc2259c3d693911d0225b44b8897329e63de412b90ad0a5a54643979048a9e759344ef91951ed653cc7b98e91215a49c47708edf21964e0aa79d19512e61284af089671d0225b49c88f6b1ee642b449891951ed6258c72287ad087a277c39494f312e625c4718825d24e2618c381958aa9e73dbc80d9119250253ccb6a544792e2259c2c08f7904ae511c94d85bf298e4912742c97112c63dac88c989b2d5e3a1493755c5ae6225a2824ce49257942b62c090ad2092560ccc58968ac9b1284af089670b023a044b6896327221eb4228843d0892114c4ef8969275e593430995d50d5663f4b9895d120de5564ae2896b0a563e4c97894471ef21ca4783896308a21284af089672722114c21e89692e6225ac97884492c9a465430995d52b8a3e4cae8852b288e3de47b58e8112da1ca42c086ab2ab263f43d689df126225cc095954f1c6203bc88c919b28793c1e9d8890f12e23c1c4b1845125e246543d6843d13be04acaa7920b1c625b52783c973330a413c865913910b2575c7438ebb28795b567f1943ca3373f8c940589ba23201141ec83d72bc95526833951124693afe4b1825304b239147b7901b2bb13a0621e97a52723258c9c88e8113be112421e84512bc2259c3d68ebf12d212843099549313667cc7b78f7b2036466c8ca8e451f9e3f6410d96d50d56125c783834500765764729928320ce40a473e9235258e3dac8158e9311ea574ccec90609e0f25b4aa4919b2722465472284a1087a1144af089670f5a3afcb6a8e8112d21aac309858130424e04a55906312d61b24783938721453c1e9059067205248d49638f6b11ea25c48308f8123963dc488f8f071e1967cecf995d71d5a0ccc75d926b12624552786c84b0fed41867b7901b008a3edc877885920de1fdc8308f0ca4174bc494992bd1ed63acc7b791192d5d4e46250843d08a257844b387ad1d7e5524b6a89690d56184c9c88e731cca39bc735929312c616049c095590d924b4490553918942114c22495e112ce59344b452d190b255aa973c22f2e21593635598212c9a4ebac4dcebf12d2212c8df84a13136258cac683d507be0f84aa48e8112d2) (q (ReplayFast.packedGroup 6 0x259c80a85810f5a5fcc46f964d2b0e1a3c7de972b29e5561e29595e112ce1604bf995871d025ea4ae0964d0a5a1eb4ad487cd21013a063129024ab0f593480a97f311be14b4295903d2bc2259c2c087ad087a5644ac3862528a2157cb3b94f390961c1c498902d0ff5561eac195872b815936296852b2fe640f44b7964d12da53cc3919387210153ce21e95e112ce14b429597f3207a25bca798e8108a24af486595c10a9a25a2bf9d7f312de25cc25089630a56149cac687ad2bc2259c21e8449092e126c4ef884b2ad64a4c8ca89690c261aacb98904b12d61b2436393af20ce53cc03d88f711fa25c491a92cb33da56442a6896d2b065ea47c591731ef21bfc85a8f6b0836589c93e8051059243f493553af894257844b3973112d64a4c8ca896f12e6258c228843d0892114c4ef92bd275e482c09595b91d2249a41ea8e8aa75f095c4b8529392de12844b195e112ce114421e844908a601fc9498e731cce4ebc4b4595592e23dbc12d9064afe71284af089670a5614b42c087ad12d2412c35d86c71f221cd446d93b1315e22c4b68c92728553a2e4b8896b077a04ac9378e8b2b71412e30993809d1f258c01d80ef250562e6c5c8968a24b6714c3856e79f2222ec84f5015a02a25bcb7399cd12d95b9e80a896f2dce5bda766c84b22095b9e4ef896330a2114422484532b1a5b9ca1d8ecd0e124492766d1250e0e25cc766812f1d1d44968929067094240544b795e112ce56344b196e701da46f4b59904b0c3e1eb44258935220a5b443e487c32b62570c78785870d46192c8c356e78942412c30f852b2b1a14b48929067202a25bc4ef95e112ce258cc2887ad08a21124229849709364654b7386c92fe61c244258935220a5b444b887c90f8641bccaa95c3251625cc2c38f6b04d21a8cccb96b331095fce4ef84a10936125c229844908a257844b387ad202a25bc892904b232a5b9c11186c90c3e14acac6852d20ce258cc2889712fe6258caf089670892128424b849b13be1c1c37f8973225a4f54b0f99830d45621607791bcadcf419cb7387090e0e25cc896897107720edcc4296b330415b9e295958d0a5a258cc2897f30a56149cac6852d20ce614442589350ff61fc44b887c920de655494589731ed609a4ccb80ef009243babf9c971126a212c83387fb0fe21f243e1906f32aa420494589730e7e5fca747cf6b20563a3a825c4a1224a419c825901512de277caf0896330a2114421e8497093625ac97896e71ed63de47d4939d2b063ddc4b1896b25e240acc288f6b2b22149cac68967319225c41fd825524ee4a8cb8e8eaf203646f4b5989691f9e4b7c08e8fd91e424d7c10d8f6f1cfa012476a936b21d15b9e4b5822f0892114c8ca812d2dcd4496250901512de57844b3843d224a4a627d4c6270c4a560c81f5299a02a25bcaf08967253210f47d4901512de57844b3896330a24a6422884531cda44fc4b1904b08a25ed483f8968af6b128480a896f2bc2259c73690cb25321124229896929261aacaea97b5246a153497d95c11f724f74837972ca27f25cc4b486ab122a48d4ac893cd1ed63914a1d4fa99f5256444b486ab2aa939b686584a1202a277caf0896712c6614494c904b0f5a114422491951ed63dd4736913f12c641fc4b4513f92d21aacaea92350a9a4bea736c963219639b44b1897104b6665c01d90cb227e41fc4b4513f92c603bc7bd8e4512de44fc9c392832d663c748164e6da2f241fc4b4504b894240544b789df2bc2259c4b198510f5a10f4224904b20ce39b48ca90292096419c250901512de57844b3843d224940a694c8f6b1eea25a435590292baa24544b88f1d2b2215347d490cb1d664a9497d881510265774ccb51259ef225a489286130d56560c2a69554a097128480a896f2bc2259c4b187ad08a210f4229904b1d424494825901512de258cc2892990f5a11242298f6b1eee46547398e672e1e4fd2b96c64b27e944967bc89690c261aacaea8915224a3db4b969591273b25c412a8fa89d43029c75052998c2625a2825d04b0c2625a2825d01512de412c48a8968a097114c22887ad202a25bc4ef95e112ce1284ac68ea10a5614b44b198510892412cac6896301da39cc73391bd27ea5accc10504ba32a56a44b9884b1ed6412c94c999aa09741bc825880712e61fdc850841d27393a3e74792a29d434a2c750906f100e3c3294cd2991d1f09544b852999ed640ac9518709100e441280ad5e112ce114421e844908a6126c4ef901512da593447b8903253214b4ac685270a5640f44b18973068a67b44b897a533c6569c12f83fb1d1e4af4bb88e731ce20cbc73398c927ea59749b59439209d4a6680a896d2c9a240c47b95e112ce10f4cf69299232a40544b68963068a6144b2688fd0f5a114421e89df31363dd47b5902b04a64a8c95e870910963a9ac4dd299232a40544b68963068a5934228843d13be626c80a896d2c9a240caf08967094257544b4589ba07a25cc4b899e304be0fecc4d92bd2ee2545c01d96aea09f0d647ec8fceb3db5524ac897a4a53340544b68963068a114421e929912c601fc80a896d30a2593447e87ad08a2112422989df1f921f14cf68e731cce4fd4b6c943925ca212c7b587fb209e25c294cd76304be25c2827c709274567b61a28451087a3a3c4b8589b92da0fecae9501592c6) (ReplayFast.packedGroup 6 0x404681e9460b3bf25c423783fd12da0d1401f825f33be4e94808505d8d2e2194a3052af92d624fc95750258abe409482e953cab2b11bc4ba57d392d62f548fa97d2a23b56344b1820d28ea5d428f1c975236a435a74cce9912d625c48f1896f223a4034aca8973215a63ec39f83fd06ca5634293896512c60834bb7951912ca258c106976f1c663a12a7fd4ff2011546689a8e7ca01b58a42379696a23b478c4b789712b2a25cc85698fb0e7e0ff41b28e990d2e1a44296881b0f5a58243d8897521ae43dc7bb911d038225a48dc92d1281640344b6511dad6a28a487b51e39d3225ac4b8959512e642b44b494cf06ca149c4b18965315a06fc0e092d1339a25b2856c4a112ea1eb4296852b094225d474c896b1f2254aa742ce3510965a127d9d6b5277d4036b5a9403201a40eca8987ef216964a64ba91b532514b46201902b209d3a66aca869702b6089474c81b712d225d4295852d25a2149c296852b2b1a25c44b9896512c6469c4ba83fd06ca3e4491d87ad2c5244c47d952d192de3e44cd84e99ab2a25cc11286972b1a056c74c89750a4e25944b191a712e20ff41b292d112d214b42958e9912ea3e44cd852d192de44d43d68fb392c625944b9841d1f663dbcc9692d1293d469e0cc804901de00e484392609d335634250939312c55656ac6959509423a640db939312c53a6629389712b2a3a640e081bf12d624fc34b8691094225a49f7940b07fa0db48dc870711a6469c39f902b1d0a25b28d3d59509423a644b5896512d258c4c7d91a70a5a560cb04896329a242aa8dcd21523713a1681d884b0ee13a66aca84a112ca62b44b151399ed6483cbf152cf92d61584b808633259d565634b852b12ea14b481e9460a0c3065408a818ca29b25c412b914ca08725b4201803f23d567ce4ba846f06ce5f0aa23d2a520ce4a12a08c97309020d9cb1350df8e6a437ab38d6ef1f2a0fec4b84e9d9d4254d281fc52d1db23b5c81f571590ca48de46988a4ad3f24c4b4f8a0b246d5716c46991d0f0632cac41d64f323f647c6874ef18a163bc2ab6c6c90456482a9e9c58b27a564a64ba992922c942ce4b883671cf95a1640f88292b1a4e1cc964e7d92e23dbc8a58e7caa9f11bc4b859139f2604cc8ef555989c2237c82951bf845e01540c9539192e20ff489a592d92c6406cc968f6e9f6738d44b981331f66583cac296292ea94e964b6829327495e668cf97989cff259c08a819524b9545e4ba909d22c13a9e27a84fd2449626e0dd81bd2429413e0a894ccb00b3fccc025523aa465ecc4b356b5ad6a25044b956c7ad8e432c93f56eb9dd63ba4a7496eb12c950e67b684db27e54c164b6828d26093c3672289629f4b3e945cc93531fea2dd45b989b917354fd64b6877d05d967164b7896312da0d1441f513792e244dc4604fd9877a3f62cc9c28d3325449e8938966a7431b049d056e78e4a5b9a8c7d18f12d1676e76c99dab20b0adcc82530daaba4c328b5d01722d55576aae99c4aa3f3b64a8f5125aaba4492a02d40512cd661676f9984b26f64dc4b457f19dae5fc2973d2e712c96676146999caa371e64a8d56cb9c465b2a7d7cfaf12c95d4e1a49752b26764cc4ba582391ba608ac16c79b305960c63ce9830aaa70dfc0dd9552a1b725d486d92d4a47725d491d8a29245d58aeb15896aa5e30bd4978527d851649f2740c5931d0150ee053943aa92f084ca4b593b92d664ec96756dd85325b72c01c6cf30054e363cf938caeef388cbbb4f9d9f3a340acc3d9872d915a7eb4f8974ae1f38c4716957e9d4338dc719957eabbb322c3a58c88af2b58a448a91c712de275cbca50d1adde3e529f4c8c527d14ed67d19284ab2f08bcacb93b4aef35de44b754b5a4de52d492d51c9a3924342759c96301da01e4a9c5029a39248c2b96d7a712e56436c86896c9c9b0fec7264fd79fae343468791f119b63fea818d6d7206223fc96a53dd919a470acc5c58d33153ee67bf921ab00b6014c435979b2f225d297dc9310ff541fe9ea998aaf6b259c4b68403007e0d148a0828d2af2475412993d8a27f366c6e8980ab21325cc93589b524cd3f664b183bb20363f6410999089f1b1b1c7c64e6dabc20db4a0052999cd639849294ed59ce6399c9294e7d84ba62c27cecd052c8e3e7287fd0ff12e552d6aa694b4a6bf25c4833807f22965f72790c38f022a0e34aeb97632ae53f66ba8937922953abe4b883652846423a9cec6ab12cd3ea60769378afeb236cbfa56e584a25b92c10c5030fe5504e0cc9412afe3234cbf855e9880657a2cc1c25724e167b6cf68972ac3f39cc73381deb10b00ec93d529390ca4a4a945d01b03ce55d2745c52710a63e82748c8d32c6263c2905c69f14121a6a7cacf95115143f691180f50a79622e4b3840331155a3eb478f6aa5e301ec978554b9ed6552c0298192af3b25b41fd979ca4fb09b49764f8b92e64e64cf6c26b2de94f064b594410c0a4f02a37c58d28dd4ebe67e934d2cb64d549ae8ff126524c946cf8d8d1e5e5a248cacfff1a254a4e46987352d9d53cec4a92112d91621e5c3896716e64844c435587a1de3edc8378859126a1eb43f850ff90d2235487f50159016203c4c055e1abc2259c250901512ca149c4b486ab303d593646a886529955fce8f88cdaa45725cc9158f6ea02b1284af08967202a57444b45015abc2)))) (q (q (ReplayFast.packedGroup 6 0x4116b0d98eeafa725a45df993530e25f4c0db8c00b3d35a8488b959aa5470a4495153e58d7e4f92cf8c96d052657f2a23c6c3288144264b79109106a511a746c52b0a5a542ca9255699c6a38dc718920992e211bc85951eba50647ac90458598576492277fc1c7038a064a9ffc7af27fe419c77f884f2d66258cc2c90fd270e46f4ab4882ab0b3258c87e92aaa95b0d9ca564e3d90ca5e9a71fc9310f3a243a84bc21d045225fa932d2831cd24992726ce4d12d94136348881eafbf560c7e152b592e64ad451592b8b23b236c39a88a89de3212c37f87f0ad830a34b60518ba356462a76dcedb12ca1b2ca77884f1de14366365850b21b1515e5f18bf8a51b155c94658b99fe64cb45c38b8f29e6258c5fa98b928ae5e4cc5491a4b13b327c8f0989ca317462cc8e554792ea06dcc8559c997322e6c2fa85fb1301518eb9f9462a5ab436c96a896f0f525ccaa1bcf4d12e13aa6026819903255a7eb4f8974acfb5bbc20188aca39f3be43b8501f9ee25084281866aa8bf419c963590b92ea120486d55dbac9260428c3c9690c26461ac7bc25131ed39ee68183311a095fae39a93caa75f374c9d755179046289c4104eada79e51847565027977e463a732d19d249e39949cb4f4d9e9a409c4ba837306ea45244b14eb1af263cfaae6d0151a09409e81387ad1e9a563442796f92b9a3ac47bb836b06ea545c4b94eb19e9a1eb4758914912c5409e81389649d630dcc1b48eb0a04f02ac4b157158e6a5c528f3d79323ce57b2856c973215a49da7a6cf4d12ca02ac4b156159222249c918559b8b3223544524f4d9e9a566c39f958d26653d36ac681ff040e566c39f8f4d109e58da782c4e11e093d364ba922908de25bc4278fa09cdf22ec737522d8e8e1d149214e97ac6e3e8486b896eab37566c4b280ab12c55b061fd9500abf73e44ba55725adde0fec456559bab3625bc103820303fe56340fb972512ea11bc91487b1109e669c40f873b0e7a57ecb60896d12d2258cab897cead8307fc103959b12de5c944ba846f24520bcc8a48962abf75dec4b455b7ac5211bc91d5725abf25c92944c0f900fe4a22b92c96912c6566c4b7939512ce5634b92539592da0d1401f9394b3df0fec21083f2a6ff0e24933530da07a5a7aacdd59b12c54146307886920a14c5ea918bbf26363fcccc3993512d24c5c98698252bda3e04abf568dad1a25a28e6c96b02664732b05d0bf0bc5566e05589651d171cd474551e5821e47927efc73d1fbd562e1bb958aa40348041e183c72ae9669676b8ed92f52212c3b3581b9e26606a9d4d6b512624ea44ba561397362e645f58bed304a1a1c8f4526d977e2f2446f993517ea4b8c5ef94e917ae6014b5c8b00b14b25c42379863314a423c08a8f6eb14b25c412e98a4abd73dbc9cb80392bd5606e78b9186a83b5074c0d515392c65acc35591532509559e0959268a3175f04c465903a0924c52afbd46112e53ab69dc8972b3b3329cae2d88d2b8a32d2824d82520913a4e39f95629ca7166497b543d92c6259c7168e3100724994ba8519ba26a5464961ce35325940c6ac6881e9f5f259442b8faeac971afcb2554bb82ba0a4ca5d50d9a1b240c49614f07ad6a24c4bbe56d592e20d9ca11926ea09347d4af6896b1ef65e4c7b74e859dae448c9e950ad91223f52c16c867305939be3968e6eaa7b140c40287fca70725cc49f8707257140963559631302139be2c68f94a36f55548db8e6f0e7a3e52aaac8670e7622ba737d1b7222e22b2913c9650a16213c3608527244d398e7318e6f24a5518ea4794632afd619e39d873d30cd65cecb98972a41339a490493c89d0f06dccafc969177e657a956c20f2559439e20696ef21ce259aa92cf6d0dfe5e22854c96b0aba1afca10993aa53b258c076978c9e87236cb954f3fa4363dec7ce538b9096521e3cc98d4a14f40b437c87991d995f8e0df97e2a0bb14b482e511d92e209741dd97dca0bb51e44ba905d223a1a5cac685270a561eb4425896512c655ac4b9897107fa0d9489a992d1c6a54647c893b2a8f351e44b18f450a4e2592cefd40b2075562e201958a9d5f20bca205479a0ba25cc1bb84a1223a56340ad897127220ff423795191c6a258c106949728f254042938297053225948da992d04120d04116821f28da3abcbaf811105f650eccdc54799d321a5c348869911b651e482e897306ee25c4237911d07fa54647be88db041a56344258735327a677a82ec97120ba25d41b6846f07fa1a64348958d0d2e3a644b1852b0a5a149c4b28f45222e25ac8538503127e158c106911d02b6677c39688d52b9e521ca2794792a3244d47b896751c6a64b4442991927163cfc7a1929cab170a34a80505d8d2e4174250852b0a5a404282ec963041a447474c86972b1a1a4434c905d12e20ff4237836d33be562cafc87ad0e5a25947f18f4511aa25ac85495251f4e41bca8c84e301da4432ac5c97120ba0db423783fd223a56340ad958b037e5f8c0889765211e0974743992d0a4e2592ac5d58d12c6083482e99df12e221941fe911d0d2e1a3434c815b2b16432c12b89692aaa3dcc01990250a564e0aaaad0091ed646d47c78209227a41bc0e898caab1725c41b6846f07fa24c494d98b112d25644740958b00664024790937b0f7a5552ac5c97106da56349428e6926be618cac587032b05) (q (ReplayFast.packedGroup 6 0x487ab6cd6d912de1e744988f750a5a40f49bd8968adb35b644b496bf12621eb4978896b10ca56cc296957d2b1a4b3c978896b3062553c03d8e211c4e402484e90cb257a0d144b691ed10ca1eb4ad989131222187c7148e21236a166483d51eda3da3e3a967d2cf2b055b662938964a0f741ec81986a90d721a8ab5fd2f112d63884713957d10ca01ec80489312d7e41bcb6c844312d260c429687ad2b664b3cac1909d219647a495e56bfa5e23dd449896bf1f5625ac30f88650f5a560cad985612a3e4b343198968a3d34e1c41452cf92d6187c43285a10d7e4b3aabec86500f6388471390091eea24c43d6872d2d4225b43128345121e55f44b452d3a05e40cc41453c18d724f02ad7c96712e204440a597652b5e497282fce7f203543661118233295147ee4b6923d23f6432cadd4f5f8b26496431586a2a2734f640989138b263237cc985063a7b244e2cc1d98312e166164b280ab044e5c42c33c89f30cd4276770909d33093c9e4b18e351c66406c79354ab92ce3c242c086ab29563dc4269906322ba5644a63929ab25f259c12c8403325d51c67d1803f2485482690489749ca3258c722901b00fe5a02c8fccdb2622647a8e7d1cf0ecd64f6391993ca55313e433888052551415e4ba8f9120ad468e8d1988c9c8f391c72890e8a1f32594055901b21f150767b6854d283947163cc983c9ffb4594af0837708c96006c4698012f823ff2b41c34d04265a0a8bcc3510846487a7c2c97304da5bd2b25cedf1dae3b742cc95832c9559fe88f8f7b297160ee4b3959130764afa7d8d03b2082237c26c93c4aec300fc807546ba8d65d847b55803ae5627dcb3b58efad6a24c486d54df92e2097c1fd83652e364194802979ab21f5634a1b869aa0f7231445988b0a3db41bc8f6907ab07f21cc438889f307d5d0e7769742a41b089c20d8351090e4832b4cc9750f3a5a62904c377321538ae12d8f6ea2a325ac2409150a9db167439e94eca9871cd4a6153fd970e48447a759f5a8f6625aceecbbf28f54116117822b208945968b289df20d5428683790a0a06b4e9c81a59b592d664ec36199b4b1535104a2393ecae77105420c897eb31325c41b29132aaa3214caa85805b00a4c6acd2c59911aa22c2bc4c7032f113ee67dc8f9ca34b2c044b2896329d24692b9ac70711be5cd2ae6d5cd1a053bbe77799a4ab1f1c1cac75407881a16344b357d392e609ac1dd9908a6833f8ca9c533da67a4d04be08caaadcb5b9457f8fe92d925f4c4b1896516ea501c4b599892e765e4cc5499dca80f5b944b28527280e5b965ba89672dca2c047f496c92fa667d4a469971222967d6b728b011fd25b24be9896329d24692b72d6d72dca06dccfa56e5adca25ccb6b93fca123138446f859327b64bde42987012f521d9ab5cc8df2d715b964b194e92dca2dd44b396d70b3e2bbc7f996c92fa65ecc0fe92f716014ac67f99320adcb3fccb6497d32dca4ac4580896329d24692958d6c92fa62dd4b728b87264244544b389692c26662446d92b121225c3c4b4961333123a84715884f241238acb878ea128fa25a4b099989109e149c35f8b99173617ec0d8990f2dae16648eb981133ae258c10081b703fe1ab4a6f98ef0a16600c7d8847d08f2112c810967f284218b4317944121963e047c2880912fe45e41a4992c9f63600c2858f790a4e604435685990d7e2e645cd85fb0bea51f47d887b1201258dc4b7873d2a0e4714a388f5f2e813ec6c01850b04da258c5cc8b9b0bf651f4b3f90cb1f62170486c905f0ce25084316862f28824b4c8f4880901da535c8bc4fb1a8fa176c7d88eb52afe3df485292d3071625c2848c4e10a4e5b5c2cc87351fc2475cceb81ff2122258c29398110e6a214c27086bf0a164ffc87e94ef1f464df4941896f270e1e6488852098a4e5b5c2cc91d733ae07fc9044e2b9c4638acc7756e5adca1cfc5ba96c92fa6259ca46911512c62bbc7f599f712d61afc46d96d70b32149c8eb939f037e07040ff96c32d925b5ccfb896b2fa62dd44b3948d222a258c5778feb0a4e25a42cc91d703fe07040df86bf273e5b9446d9633242a656cb7789711cfe65bc4279208ac67149c39f88532c66166446d986cad8725b4834902b2c6a22a442997d51d1625c4b61896ea41325c439f88231f42585c904896eac6758cc4b586bf231a4fc427090850a161bfca0187ed2e823a9cc9e56e596ea5b24be98967291a44544b18aef1fd667dc4b586bf11b64ac4b6b94d131de5b9427096df12da214c39190852c6625a48c693f10fda55bab6fc9670b32258c01f84e11c5638a4b6b85270e6a214c8eb96332dbe08040f981ff25a222a4b77874b12e255e48f592ed0f625482b72d6c912ce258ca6898ef16ea5f4ca46911515de3facb7296050a4e214c39a8fa112dd5b964b692b12d925f4ccfb896712c65344c778b75291a44545778feb12d6109c02a88530a4e5b5c2cc91d72faa3a2c0f981fb03fe590c9c3896f2dca5dbcba79995325967e6392942eb3ef06dcb6497d312ce523488a8b752dae258c57799f51fd53f2e7e59608b0d323542cc9868b3eb166497b598992d62f5c0db8bbf18026622ac4d58930e14ac639a92b0b1df46d4c7793a732bd3d3e5c79894a5634ac41b68970a5634f3c4b883672b3625caceecaef2a4552f63a290b49d0f625c8008e871801) (ReplayFast.packedGroup 6 0x60d4c9a9718b10f448ca8b53218eaa1d4c92151a592ce1b1429393e69e632bbc7da8ff31e625b24355858120f93cc67f9932d26a6300479886050b32475a7dacc011fe64cb49a9896516025144a7494f31e3e3cc47da8605312e60d4a9195a516e94b8e7f9932d26a62e1c5c794f31e3e2f3c9718ff3265a4d4c5c38b8f29e63c7c8d28ff3265a4d4c5c38b8f29e63c7ccee8975209e322c745896f2642160483b84a1310e67744ba904f19164c8483b84a10b021aaca1b8e8b12de3fcc9969353170e2e3ca798bcf1e3e00fc106815b28f22efc9d598eb179251ec104896b17ae5c64b008bdf15fe62e2c43d887306a2f2c99c97191d0e586cbc2920917ae5ae44b951a5a34a60d4c9a9718a5c730047da9897177e51ea990ce8b12de3fcc9969353170e2e3ca798bcf1e3e2efca3d9719326a2bbc7f98b8716ea4c844b3820d068a4cb49a98b8f29e62f3c78f99dd12ea4b8c88a80ab1d1e3a84b098bbf325a1664a3d97192ad249b44b9555fa03243b2798cf1f1e6162de396912aacef2e3c8f39894a90b58a4a4250e39daa51a2ceed9dd0c26438c2c08ff3265a4d4c6008aef32fa5694a28967729e63cc2871d9dd18022dd47fa93531fba2efc5e693371f6a625ca3d8ff32d916776cee8965209e322c871872d316e413c645872d21c667744b2955f068a572c4b3803f041a41e4cee95cb12ce083401f955f068a25940ad840322be55e4727904f19165634afa4e4f8c261b142cc8e4ea0f345a44b88753317e41e4ac694e5229244843db87bb24fa58844b950798e5a25c412f896722d2104cacd907931fa258cbb08966a0f339a44b9906905620b448029265226a05649e858b7b16e58d42ca859d0e9241e497055cbb3ba63f44b2555fa09e322c39699dd12ca25bc3d2883125c158d646d9634b16f322c39690df09c2214c46d95dd0ed567d699b99f49c9f0a344b38403318e39a4727992f316d3cc67da8f31312d5ece46d87252fae1d24b1a50e390e221cccee8965209e322ca7195f4b3bb67748278c8b21c65ecaceed9dd03f2557cae597b3209e322c9f2803f1d321aac0558865113e5bfc4b9974712de50e494253e5a7ca14b42958f90a7cb5ecc7f9932d26a62dcccc38f1f31fa1aac309921127ca2f5c798933920025e14cb89114aabf2e1c7d297b331fa2c047f4932d27fa3c7c8d298352e3263f45808fe9265a4ff4c9a59dda09e322cbd995cb33ba557c39685810c261aac43988711176560c9f385d50b92175c9e9915d32b641e43aa983eaabf62b430986ab0b024f3c432887310e222ec4b9958327ce4f942eb896b32b606cc0da92d0b3bb2e1c7d297b331fa2c047f4932d27fa3c7c5e799dd267246947f75103b12e3ed2ae5d7b3209e322c2c088db2b9567d6cfa8fb4a87325c412f834507f6184c05593b91d1e4d7a798cbcf2a815ece8278c8b2bf22c04a7497b2a68b41644389582af672dd47fa93531fd25b2478f896715de5eccc9a98352e31413e827933b268a2dd47fa9353177e2f34a3d8ff32d91413e9a28b751fea4d4c7ee9337177e2f329a2d34526a63fcc99653459fba2efc5e69337268a4ceca3d8c0112d24e8c8278975036e2bbc7f9932d330e53cc9fe945116e616041128527041a0534a1b8209094255c4bf5991d0c22183c39a956f1e6216c4a1c504f92d2413c4b498fd1601413e7f4932d29e663f45779450a4b33fa49965835979e2f2cbdd53a392d62f548fa9456a71f03b403f80d2a3cf6094b87973f23cd3a6e12d91d0acef3f7499b8bbf17993c7e7ee8bcf266d41862069060ab032194ac0545192ca2c04a7491a0a83b3e44a0e56f192e60d94be952fb8e0e4beaa85d6a1116161eec3d8c8aaab3164c3629558a5e704bc979596ba61665aacb1d96312d94aae64f8ca72345655e83796b532ad607e355981eae5f5cbc4b357b192c646f4bd892aaa50f05c40b79286adb32764740920ea6cb45c4be2584da132260446587709f8f3f1c4b14e958e663a52ad4c3fd27b20fcaa6ed14d3371570629595832d423a52779ce3b337167be146997f33dd3f1e4988fc71de65c9c29587ad10964554ae095c329ba1efc7a489690c2656a4489984d1fa73f4cce2936510813bce3d6896712e23bcc7e3836d0e0e5b6449885270a5614b442591552b06542cae08965207a3de486588d32de2184c4b456f1ade256a43e38e3b12de3daccdc956b274a1dc43a090a29f8f3bcc4b8836d0e0e5b64498958d1dba3b84312886f0a4e1eb442596f11f8e1eb4ac7906f0c4a3b6476e95a922aa212c4378f770e0e1cd484087c128a240ac90a896d11a61dc43a285a111613f1e46f93db33b6157c7e3959129920efc78f908b24de59dc74d54518c4a3b6476e95a912ca3ddc1b687072bc251444699435280201544b38587271e259402a896f1d3e4e8c164951128854e3e7b5938f306a25b2a1ad1cf2869514631285a10aaa21bc1b695e128a249644b38f1f07fa413c8814e3f91be5cac7de8f70ab8f3edc42c95c6ade358a4b788e3f12dd51be39f906928de25b2cb5d96b2abd3a064b6825f2bf93bce43296d92b365e9c46a85990e7e3bcc4b688ad2dde14ac3d696a1103a20643128e81329e56444b891c72cca56cc1c395fd12de60c44b455b3a4e6097c4b7983112d1471e4b691c712d15afe4b793952a22259a90fc351083e))) (q (ReplayFast.packedGroup 6 0x327ca448ca7311a338c8ca8cf72d123cbc6c68d9f301652846b9964f1a1a486c9e98968a3d3484460089692e622f5c7c7cbdf2b953f96ac8972ea35705740b3816d232638e472099cd23e22dcc7fa896727fa50749088b8715de4ac4c3f97bb1fba4cdc60098972672322caad896312e255ec66c90e519de4d1c6e98973217a36046b58d191d16596c4b28b01329e4d54a749125192a46ac8d194f32ffe338c67d8cf71a223434b44964f1fc93d6ec178815262546ce26991b29ec71e6487656d1af265da28c9c15d02da38e4720859b12ce464c4b38f7310965b44391912b2dcd5b4635d86c70f5a258c4b88f732af625bc4b486ab2ed614acc1e882d1f22437cb6893b0a327412c4b4516d909655aa8f6c47d08f225fa84ec16d0b3642744ba91ed0d3a05744b389630a561a8c35d86c71c7239047b9897122da05b42cd909d12ea47b434e815d12ce14ac7b996e6a2db55ec4b787a51f22437c39a916d232622d47b198af1eb6260283dc709216938a612f82b0a3db25d43098968ade325cc20d96f0a13b05744b386ab12d157de9e783652bed389e38091cea3b3149c8ec4e219f8e65e2aa7c96707fa39facd5c8d333554b3e29393872fad55f639f8859103d56ce0cc804d24c1471e9d18bc128f5661e6499986af1f138cbc7594f92c62594a748aef160230044b3921116e625a4c6c973117ad5c067b68fab2e015c5e36486bf2e2e594a91cc8d1127248e2c1fc693103d4f4e9e98966a9671604a5953d38d5666a2a1cce23274e4bf2b7fd31523ce63629f2cc9523554b8602793a6add3259442785270d825ba2c47d31b1fee5914c4759d192c655d405599d0ac7753a48d09601312e65dc7438c0117be62b45b9931eaed35da4b1d5761b2da5f04bfd56219fe64ff45ba4f1f970e3c7a890d4631fed4526c9097ff2f835f0465354e599b21f4c66d50f192ca021c02a901b014e43c2999c5272665483e7b5920f1c7557d64b683fb23b93a6e4b682d11d3547764b682d104b64772727c16d29ed457ec4b9782a0f312841b683f2b3234b142e99990addb56444b8846f2f4959664b896592a314f2e7c893cab1575b5c36498aa9fe73fccc4a97fd2dda4ac2954d13132a9572e5df95cb12d1649e4b4860523fa649c95455cbaece61c48fa8bd71fed49b6a9f867f0d121dfc4c056b98c0a5692811c84b28695206a409022af0b3f1cbb5561ba00a00ec9e458b9a62a55fc7fb5601b12a543c7f458eb9fee543c98d53aba72e3dbc0d0972ea8f30de413694fab117622c74495aab10f25ac9d3999aaf1f01542ed51a5af9a56e28a8c1bb22a164d64ba989b33e5458ea0e9540b33f08840f1808524a941ce4ba84a12a8d51462cb91d8a8bb5174a104fef90961ebc3fe58358f5e563ab8cc84b0f5e207ac9ec84b3279477e4b586bf23bd5ece83785070a1225944b58227036e4672cafc41d3379413e12d9278a4df49bc4e39270aae75e7cb8d95729e632f7ccbb5619991625b4c9097ff2a6a329c7509793192661fcb0c54d58e6a5352782c9650a4e3c1288acc0112ce2dccb9892111fea3d3cb644fe99fd26254bfe96ed32493c7e92c8b8f2ffa4ff45ba9924b3eb4c7cc3f921116e94cc699899f4a2074c74a0e93372746440ab64d31d283a4cdcaa09102a39b47344b951a1a4b24682bffccc32ffd63fe66198feaff7330cbfd533d998263fab5bd6b7267953ceb5b8cacaab7556c99e5987aab632b2800cbf7200161c65fb98709f4b3e945e650279f4a2f3a7eecfa51fb94d4e9a98bcca83b4d4c5e7531da6a63f72a91d52326394c6ea91931aa63f548c5e54ff39fe64c7a996cff326593fa67f4931eb327664c4b65707ae0e5072a6fc28d29bd57ae0a695eaaabb557481350258c0a4092957d2af12e540d681a8974a8d7588ca35530da61a25d297bcee125ed40468088974aa4b5ea4a9250a98c1e42a2bcad79512e1463eaae918eb3b73b84ced4e9590ce3a52b2cc3fd2cb160ee08a983a9de31eac7785577aaee25b27d4cfa912c55f8e1ba97e2a14f3bb485350e787f6439a742ced91d095606ac08974a5e7052c9795667acce258a919d23312e94aa628192a8a2cb45944ba582d8e5660b2bf8ced92fe16676cce896cad97057cb6557439dca5d0a782cf0512c94b8e7f9932d26a64b8ccc3948d29e62dd4b648f1f222a3cc4a1b92e31e62661ca79814d041a67744ba904f1916657c0db9393093a1264250872d0a4e25d42cc97b31f2a1d4ca8b57b38a4e5ecc01f8973084e25c420683672fa6614cb5592650686508acafd4f31fe64cb49a996c9179e3c7c9d1995f2e314456cb89115306a3fbc99c54f3a9e65144cc38f3133ba25d48278c8b20e63d1445d858d11b6656a839d9c312d553cea2892e31e62661ccee8975209e322c29394f3036e0894be588bb0b1a1cb4a1b9393094241ccccf8973331e1764837884f22c553cea2899c312d55146cc38f3115de3fcc996935333ba25d48278c8b12ca5144a798bcf326a4e8c7a29076b26b67744ba92e31e62661c4b28aef1fe64cb49a9945129e63c7c11580ab029a08348278c8b26723a1c10484a111761634c8e598795de3fcc996935316e6661c78f993512ce413c64586ab234a18145eb8ff316e6661c99693531e3e2f3caa097192f1e3cc434a86110c1e1a5c9909886b26b259458094e92a46) (q (ReplayFast.packedGroup 6 0x1aac39299a90d7e522446d940b33f146868d09894a7f34a649fc90e2a0771c9481d9a54b35b43949a44faf92d613847d74f8592e60df47c24e29881a38a280bcb751fe5397e0438e5f202d410682085d90ee1469e0a8822f234d5fd6a0197f4b3bf25ac49f93ef33bd3c8e4b586051e4541fe742907ea72712849c956af8a4e5634b8852d1b13a338aae4d9a70f5e669c3d58fab23ad63eec7d896f08de0ff41bb98512b92097c14d91ad22960e8408892d1337740248c651bf92e60ddc7c2813308424bc4cbf91bea73301540b382992bc93e2e02a896b045e25cc7c5979192d604ccbc84f8b9f1625ac4b9939902661204213814b037666ea9ccc97327323e147b555c980fe4a74b81974eb48725ac11784810266054420e9887274e021404399bb3486572275fc96d12de0d141488403007e40ac7228ebf00f65aba9f0c84b2d664f844b78799307a40c49c386ab33593afe4b6803f12de0d1494e900900f664b475f927b1d6e4a3aae0c52d2c1257029f0c6ab2d6625b41a2970300fe4f82d2ec527109e168445185a32c12207ad2dc33925fd523ea478e40b4b355cc94853c1a78225aa728ce5112e1695e0df92f29e6325ac5ea91f51e61695646d9466b4a75d5c8df59f192da097ccf85a51b2ee47d4a775a45b48a25b2731ce6326f1693e7ee9337177e3e92a1cc3852871648e644896d193e4784c915345ad2a4d14c0f5a4d99165242d25d5d5349544868909314b4971c8cc07852b33f95d4e2009752b49320ec91f5a478c0a1b049cf5a45a0564e52cfec58d117667f2d21cf6b228e043497e5739ae724012d20c59923b15f06424882f10454cf699e97c131fd68fe16b91acab37566cb1898f8b47b2efc8c757c986fe5f22862c59921894d6e2c688b91f293b963558ee51dda4d6ad1dc971081a4a74a8c5a39993e6504d1254a3a94625b2d1bc73f0e4a4e529b2c96712da0d149b253018e924c02d1ac735315d68ce2cc98ecb46318b496251a3992a329c8d15061841a00fc83051a9b2d246a2cccc6a933315cfeb9f955c9eeb3dd4b505a2f97da5d0c5f55a2d9c6e38d4bb44ee39dc63b94a865a2b9dd63bb4a865a299c5a38bcbb4573fae7e4c5ad13c97324624ee4b5a960eb44b6484cb49148a7ff4ffc64a5a2392d647d45ea987f17be63945df8ff6b4336864cb85a21adae56340ff980ea6cb00fc73f825f26c959167fb96452ac14a269448962b43f649c7b855a5a63e56945ba5a1d92da00fc1a2825f272a2734be25a1b883a05440c95a1996ea1aac2ea85cf0d45685e837962ab42b25ac30285030ce26642d09cbd512d64c6cb988b74b06b24fc2849834b4233914c9652c18d521ae433692c0ae3314acb8c551bab06546a7f3cee51dda3f9acddd8e93375683ec6f95cab41b60046715601971e58029f7c96b127e4fba791d44132753c5678a8f22b41705340a9920aa72706dca1b9392b4134bc4cdc4fc58c2625d27c7cbd71f1d3c664b9870711a64adc78c8fc4b40f1a5445253ffa7fe4c52d02cfbb1ee1680e2c6920ab40340048fa9976b02b219cbbd5001b0fe40027b3cf6730293aee75d98b0a40b234c90259ffb11a63facfec8d3222e22c2cfdc2972d595d3eac694370d395486bb195189ce339c486353038b1a4c0ab6fd98124553a9e5df947aa10b58cc98f8bdea0032f5c5ef93ff20014fc612f846f2ec546364b7834500f6602aa8ad9412a2961b668183371a0958cebb391e72b956766b14959124dd506e5eb941b12d53a766458e9ca293324c852561997ae25ac64597832c324524a4795cb19253a7674e99d9291e3fda74ecc8b12da329ccec988d1d3a3fdab61c79b1d2958764b7896d04be4a44bce8e4d2ec658727c7d87f1f1d67dec3f98dea2230cccabf50a5a9e64522a0dcbbf28364292a77cbd717be25accbb900123ce4ffe5df8ff6a14b572c8f397669d6b231c45a88a8a9af234cb16520f92e225b412f93a5241d4b363b08763104539461ba9764aa2356849634f13a0560fca948c96f04be11bc948580b92de097c23792bc9c473d34ac6980eae4706dcb914f9792ca021407690ee9c4b25c4b329276a3574e1c41455e9abd225b274bd3cf0b3e0fa44525075881a5bbc83a896c9c834c6c98a8c8b12da60bc74e919ea80f0feca639407114d38e6a6383fd22d166364b5822f331954ce4b895331c72390474b896f12d246ac0ae89671ee638943d38f97222e60da712c96912de390471c815d12ce25c48d5953312da0fecb7b983d2c624e1c93f90cb306e570274bd57b12c5547ec179793304a5da28c9d02d214154ce0b6815d12ce46ac7b989690d56573c84e96310c2254ca84ed1172b9d5ffeaa0947b2e622f02a8ad9212a2a5ffa8f4d21130fe47a28d5d1ab19b605b4600815d16e63fd44b3816727fa50749088b87256261fcbdd98971fba4cdc99c91e92d6e439472089631c7225c44b7957b213a464c6e98973217a36046b5859b1a320fbc1ee872d19de547c3628527109e60e474b551f92ca653c64a94f323c2648467d934d2cb64d54a8f897312e233bc23789631ba642f46c0836d1ad63894711980b1e261afc4b594111e7e4f4c4b44f139a0a340c406896710223c247a18fbf24363c4ca88972eb0173444b448f2f1b1a367cc0594a11ae6593c6868cf719c664341a299e32f3e537c1dd8e50aa3f) (ReplayFast.packedGroup 6 0x25d49478e6f12da0d149ad92e127e14d6e947858d25c225949ad896b12ea25bc978928f1cde25b41a2858d12e24a44c4295fd2dde1cd47ca51fb8b1a388c8fd90eeabfb25c44b6825f068a11bcafe588592e225b412f834508de1c1c469873510961dc4cba96712e3655cc8b89884a6b74a3c2c6897525c25384302897112de39bc4b6825f068a1634237980b25224634833935b2a923e54a6395fca6b718142c686ab0e0e234c39a884b2d8a5d248e7877126b65644a2e92c69d0f3e8cb3652e18e6a212c7489636abfb57f4ab9964180760b5c93d55fd92da097c9e783752cca51bea3795fcaa9362f4b0396a0a51f25942c68d1912e225bc4ba846f0d5625cc94782f32a9204cc240822f20ee25b41a2825f2bb201fc0768085252e590487792e12c3d57664b692e30f62369caec974f0c1e1844b50884b206157664b8896f12da097c1a28c8b12ea25cc24083672bb2109ca0896f5245654b41608e42abb325c44b7825f068a25d4677897306ce42f46c08b0124b22594a74846f19b635ac64f873515de4684a0e924b345203bcaec8e8f26860be48728bbf1a064d1ca3d965b26aa4d747f897fd264a367cbd59689287e6484bc198971d0e30040fc990aa49725c44b9836722964194b5596ef29e95906054958d1e9a5904c43503b80fe3df47168965203608bc9738f97325a4a042718fa31e3640ead28da51177e637aaa4c9650b1a25c44b7897508de1aac4b586051c46552402a907712da0d1412f924b00fe03b488f524b92e225d44b7896b0c0a25b41a2825f08de492a88fd11f252d55264b886ab12d61814711896f12ea4a3c3d8896508de1cd442596372ad641dc4b6825f2a9201fc07692972d020ce48048ecd1eee4d4aaa4c97112de41dc4b6825f12ea4a3c3d8884b2ad61cd4355896b0c0a388c4b9836712ca11bcaa494c723764194b8d95911ef600ec07795d924f6419c8b892c72842236ca1655498b1a64729a9c6ff2b054a3e4ba897112e60d9c4b7907712da0d1412f93f1231a4a3c24099f303764d4caa496dea6a7336c83b896d25c6322c4ba8971160249645df935312e62594a74896f251e67ccb6b858d036e2bbc8d08ea71d0e556c872834525224fc43559a2119de1a8c600980d3016419c12f83671b4e34642378c9f0e6a3bc4a0d8feb34322dccd2a88db20ea528cd1d5549a0d254b2778c6ab0cb2193c32d8ef1258e1534ac1528f92e241dc4b6896b0d5625d44b783453016419c30291f327e24a4412f897306ce11bc94788b9298e5e7c8dd95732e360efcb3f95911ef600ecaa492c724f63d84b54942122e2248c37c92b326d23b343d596a4a4972594925952d01de0b0c86e524b92da25c44b9836712ca5b7c8a5906508f211f4b36840508123e8caba90dd05860aec925528f8b1a6472771ccf71dc661d28d0cfe92a1e468275bc96500aa25bc03f80ed218e447e73391fb2ca53b6e4b8830f1db6447ac35d3552d1261aa871c4d32cd9472e4b8896f08de0d1412f929127e20a7414d829f237655ccac880ef009246b493081a324895e8e8d797fcb3b7259407780492b8e47ee88086c90d455a8e03f80ed2d4647ea76dcf7b09a6452cb364ed99e5e61aa9e0c30305fe5d92d13d3591e5e5efe85e8d7ea00735cc8015357993e4d0ccb4955aa1c334348705375a6ea3672797cf2f26ad400e7978d8ea40733f4689534b99f64d2a99accfb1a254c7698e93349fbb3f7499a5337a63a4cda995cdd126554ca66e89328a6bb374c9ae564f9ba64caabfecdd326513d1e40f8f47104147be42c86c923dd48968339224af7b5ef47d28ff5171e4ac4bfe8bc92f76625cbc1992119f63444b448f2f1b1a2f7cbb38c93194e62346718cf71a1a593c6b98d891b4246bc9018fdd266e4cecaad90e5268e596c9ac90fb20065efc6fe5521aa4225bacbcd979344d3ae6b888eb89ed33da49e057178d8a5c5abc4d7891ed95c0688b9700a8df4854a3755ebabd6259a72fce5f12d566663029998a0c3053483053f1a7e225ba7f3c6ab1fcd5b1636196c4ae475c8c4b555f786da57da83ac3fd20e94bde76f92f69daf3b5c76c8edaad830d94b604edd9dba676a983d31f260d5d4e24b97529dcb3b944b44e4f8532393accfd99f12d549be9378970a8f351e44b95151a2a225aaa91d31f2a455f8e0aa97e2a14f3b9c8534e858a5a3a12a8ad51534714c7e7f9931eade7531c8474ed592ea184c76a89352de53b564b7897104be25d430995b72de6647c8c496b522964d7c76a9296b23f25d4309923b23124bd2b79d6f3232945fe175917e9d73527c7cb88591d714c8e42c949ea10b2c045b98fe912ce2bbccb89084a32b25bc4b8825f2b6e4624bb19064a69b68744b34e9d8e4a52247dc5a4991761aacd2459d98c0a6762b0cc6ad116e48faae3c96501de0124ae359d9b3b213e4a86523990aa1b1c91c59d992e23b8cd159535326e47e41de99d8a8cf25944b8846f0e4a55a4cf991312336406c2cc96d7235a5664351877d0baa519ab6fc973084e5b7aa0dcbbf17922f5c5ef897112e642f46c08c8b12da336c4b78d6b283658646498cfb1d3a4d34671965b232a33dc9aa96891e5e36346cf932521f63fc49019323294235ccb27991f1a1a3414406881106664124a3193132f453aee75d91caa5f3163446d92f8b12b095c9d359a992ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57f43d8897312ca25c41b6846f109655ac8ac884b12de57f43d8956b251e25d44b5860512e6259435589711c4622ec8f9825f05fe0974c42901b1ede54e49408fa32232490c80495912eee5cc28f9cb0124b225c44ba928f12ca53a44b9872323e650749d195fd0f62212c414896f15de33bc5ea896b23ea4c7430290bd1b020db468c846f19b635ac909924109423a64b1d98fb177e2dcc99c93571912648c98d952321ca4d2cc72965b19264d54c4e8ce319ee480cb4497ab1b3e593c7fc97fd235e52846b996511a063414408880d29554906b98896aa2b325b41fd825f33c66144ae9906520121cfc01d881f2e323ddcab2852d1eda45c437f90b49d6f2f545ef896b23ea2594a748b0131ca2efcc7558fba51e25d4355896f12e25bb4c7d9320b0d74d2c67b965b240661aa8f9caef234157f64b5860512ca4a3c4b8896f12ea11bc3558e232bfa01548f9807f01da3adcc0590dd23f64e1c4b6885901064a5473388bb0e5a46ac865825722b21eac92095831f463ddc9cc8f6aa3e72594afe805512e225ac30286ab1c4625cc947896f12ea11bca6f896d11761cb48f993872a2e14b486c90cb04ba4a7c9208fa3295e0d041a4897312e211bca6f896d12ca25ac302841d06da1aac7179981272204a41de96b508f211f493391df056a3f8cb04854d275642ecce89730a95f406c7b794af21ba56cc9308fe303464914b0450d9868225c44b586050d56388c4b9896512ea0db423790d92d160ff48e590b2ad1725d44b8846f12ca0d0486c89732d164e1ca6f896d0e5a22ec4b586050d56388c1b694051db652a4d024edbae6225aa8f9d28f2bfa25cc4b8896f12ea11bca6f896b12da1aac3028e2323e6095c12e96cb1ede52a4b9851f3a51e57f44b9897112de25d423794df19122f54580925912d647d498e896529d225b457791a1283a3a9c99d86ab0c0a33bc71190bd1b020db468c8cdb1ad6575c95e968b177e419c03d8ef3179247cc5b98f3117be3b6c98d955b1a0a6394872934719264524b2d943f26aa5a24bd58d9f2c9e3fc4bfe91af294235ccb288cf719c6643498a8c0109425a448f181f32732539c74352458a9a4912d02c9712dbe3dbcb5a8f81342a681286cc05512e610744b8836d33025c6c23c83dd21b2673aa54c9750942393cc9456cb9176259402a897112d618143558e2312e610741b69981272204a41de96b508f211f493391df069e0b0415a96cb00f652a4ac88e89248642ec7ed94552e6152a684783dd21b252a40cf8192ad9704a420e997f0d7e1a8c11596cb20f2552c0cf94a8a3bf259402a897121ba510c07980f120de52a484795912e5e170c8ef55fd92e225ac30286ab1c4625944b7897508de1cd442595fd00fe602c4b688bb2d464e1c8d595170f56560cbfa90cb20724a7c3ba90a8afeb25c44ba896f00fe602c4b6896b12ca03b47be87350c0a11bc355929523f6138cbfa55fd90961cd44b2928f0d5625bc4b895fd068a4e1c8d5896d2a2e1eac45d95830a9a5ac4865825d24824a7c7d1877d310a406c7b78049235a3b2493056b192e225944b795fd068a25b44b98735270e545c42591ab0f56560c2a68f7711760d044b586050d56388c4ba928f06da11bcb58975501de012471883fd239538c6718896d109625ac302972f2486068c7d192611f9e0f6ca6d99a89f9f25c493b929b076e4fd47e7936305e15d564b889732d6225d41b6896f08de5d547b78efb1f0242a2b51c96d01da01fc7be92812a725a8c7d1963cb01725bc1a2980a9d93068cb975885b10a25b28e5d76f02fa4a6ab58c96d1c6e6212afec97512e24a3c1b6896f08de57f44b886ab12ea4a3c4b9896b0c0a33bc39a8c9f1c462f54580925923ea4c7485e8d8112ca53a41b68d1912de11bc66d8d6b1176478457791a1283a3a9cb5888bb12d618144b2897512e24a3c1b6896f08de1aacb7683fb04be678cc059291231a472ca3890652f3e419c8f982b11c6203bc0248ec92cfe3b0419d91fb26c20cfab58cc8926764d0c87296b12196097481c957f310a3dbc80d804923f63c6c03d830f177e3f346818bc922ce4d1c7988bdf06ae596cc919355287e5a24bd58d9f2c9e3fc4bfe91af294235ccb288cf719c66274649992b208a63946008fb726364b6c769936b16e63af48d64f1b99b6327c8f08b0124b250744b98ea717aa25ac8fa931d19124cec9a190e515de22ec30286ab1c4642f46c0896529d254e49408b731f4665c498f8f1b34a2486cc919347287e596cb4493552f56367cb278ff12ffa46bca508d732ca233dc671989d3446324aafec96d07f6097cbd2918d22b60fb48158e7921ad62164b5884b0c0a25c44b9897506da25bc7179391332e5ad4cd456b199b6327c8f0897116024964a0e89731d4e2f544b591f5263a322499d934321ca2bbc30290bd1b022594a74897506da25bc23786ab1ad6575c95e8bbf20ce2f248f98f3117be3b6cc918d05269650fcb2d968926aa5eac6cf964f1fe25ff48d794a11ae6594467b8ce3313a324cc9598e518024c6cb488b7303e64e44bb790b2a6c34d847e6528f92e225bc2c6928f2d624b844b8896f251e5ac4737896d068a149c2c6897525224fc48c698852bfa5bbc7ca873d0e765decab856b1b38625ac4ba85272d62213c4b999f32c6e1cf439d977b2ae14a3e2c6897112de) (ReplayFast.packedGroup 6 0x573cc6d911727263a142e59438aa133dcc308897112de25d494795fd06da11bca8498daaaef25b41a283fb04be5e94cf19851051a55dcb0e95d320360bd4179900900fe67bc73a8e79252e11147398e6723f61814adc58dbab9e636c4339a030baa41fa7b9c97512ca25bccd2928f349657f47b9858112e21aac1b688bb31b6603c9e193930b925cbc8ae95911f464eec9cc90089ee725c44b786ab12ea4a3ccd295fd06da11bcbf684a131b64862a1cc2f32e5e5644a1c900911764e647d1915cb1b758c4ae759a592d657f445d872d204a6692d25c965251e25c44b7897508de212cd25822f31b61ec4179956b1ee625b412f985120124e9c09699db00fe587cd2d9296b3b74a3c4b8896f12ea11bc42598db0f6255ac4b29a4b05e63dcc4b69851274e0db41fd979f33c6097cced95fd0e0e574c39f904122e2559401d98632c6e5c6429688d307da445cc7792b69ee725bc4ba928f12ca57f4d2598db0e4625c497882f30d563dccb8c99fcb1b725d44b7884b2bfa1c1c4b8928f06da11bcc6d896d068a0fec12f99e325224fc48ad95730e7e00ecab291712081636e391971931b657f27b9cf73245a3dacac89438ab4b4964a0e91632f761814ad2522d8e46212c3838f730a5a162c7b59517273648b482058db8e461c1c46998db33f9692eced884b2bfa1c1c4b2897512e24a3c1b6896f12d624fcd2587b10fe21424c2295fd34961c1c425896b0e461814b1b9a050d22677c820584592da0fecc28979f20123ddcbd488d3308a50d2d25c96b12ea4a3cd2584a12e61692e42595fd12ea25c4947896f08de435c39a9a4b12da0d1412f97633015543ea878f4eb49725c44ba928f06da1cd44b799db2bfa11bcd258f7904ae575cb8c93d52e3225ac49f860510961c1c35599ab11a65094cfe8ef92d8a677c3bc852d1dde1ae4bea966d106e611480a982133f1692e94795fd12e225bc39a9a4b23c63dccb8c99fcb49757f44b58605349568164b586053495602e4b8896f08de5e9473c980ab4971aacd25580b92e20db44b7846f068a0fec12f9291231a40acab9942505d65e6acedc84b2bfa25944ba8971251e0db44b7846f0d56676c83992f1045e04cc240980b0f620bccab5997f340a5b5c9d3985112da1604caf9106b40b6814cbf8481026608bc20e884b0e0e1aac391904110521d143a385812e62441c2e5998d249e138c8ae8eff2ad23992d02c96d07f6097ccf1961f210e6552c05c97533b625bc947897106da41ccafe86ab33e65b5c42587070b1a456435150878076421cab2561f92de01fcb0f9296b2bf175435159db92e257f44ba928f06da25bc355896b0c0a24fcced995ea98f5ff47f859db90961c1c3d887f120de25944b8846f0b1a1cd471199ab11a6676cb1b84e3204658c48fd8f7f116203b4a639770b2bf25c4afe928f12de25d4caf807f301625b4391896b0c0a25d44b8836d08de5c64cfe9a0525b65752cafd28f2bfa25bc4b58605109625d44b8836d08de1cd4a709719340a4b6c87b95d507da0f6ccfe96092ad6574ad02c97106da0e94d0288d312d64094c245a0592da0fecbcf55fd8b1a57f2c4ac96f12ea11bccf998952ec546fe671986aa63b5ff47fc54c5852e5312afec97312ca25d44b8928f06da25bc23786ab2bfa41cc98e8f85237e5cc42f79a0532be259404292e70152621acafd4df12da46fc02a8f8512e61074099836d0902583c11796df32be392cb9793992b2250e48045a0592ea4bc47c2997f12e61204117836d33e664d4b6b980d274e5d3cb579a04a63b25c44b9928f083a25d41b695fd02661204b07896f20b62594117846f10964c743d882f31fa243541ac9907251e25d44b2896f2bfa4bc498e82f332fe1ec442589710d561c8c4148723109655ac4b9841d06da5aac1de905b0e1204cc240960f12ca08bc45d90312076665c02490b52826064ac83c96d30a24e9cc85849b12e225b41fd956b0e6a0fb4818979d2ba6641ca4f54138e8e504a98ec97512e257f44b9928f12de0db483999f32dae1aac20e905b0d461c2442591598baa5352afec96512ea25c44b7846f0d5625ac30295fd22b201fc076931d00aa3bf43d8860524793bf64b6834504be47ec7339296a47b259402a80ed12de01fc7be897112ea11bc3558e2323f622ec39690dd20de399c42c93411fc64a5c9408fbb2196097c7d1923d22ba3bf47a0531d909625bcafe87b12ad625948ac80ed00fe591c71a8e331c5a25d46778bd5160249644b591f5263a18144b88973217a3604a74928f06da346423786ab19b635ac71187352d0a207c577928116e646847f5931f1f46507475b97bb1e6268e499c9357287e4394b4493472f564d3c7978d9f2c9e3fc4bfe91af294235ccb288cf719c64d4c45d989d2486324cb768c88a6a725b41fd825f30a25e7c94b900929723ddc9a99104a2b34a3c4b9897112de25d4237915929be25b44b280552bfa0bcc17a997f12d6181420e86ab1c4647cc17d82ff04ba5b2c80d8f6f23f6437494093bd01be44640c9812f201147ce947897312e225bc4ba846f22b2537c4b5896512da18143558e2300aa57f417982f532fe10741b68ef323e608acce790e301de393c86e9009236a0b0c164812f25d64dfc83c51f3ae6225aad02d7ef2dbd438e45d89730d5625c48a590e334094566947897512de)) (q (ReplayFast.packedGroup 6 0x88c119965d28460b0c164926b088e5002ccdc973084e5b5c302999b12d63e2c4cf81330902053c75491ccb42325948998055251e259c4b7897112e6109c4ba956908de68447a6814d041a08acd2b996f332a38cc07699d322024df40198f6b201246c2d08da11226625949478967235a0b7c16e896f12e201544ba82bb05660ae4a688f8b292a5634c7c5a1192ca44cc02a897512e625c44259a11270e5f54ac68cef27fe08bc2408f972dbd6846947896712de25c4899897312ea55a44b28cef27fe50447c2939b342166569cb99951edd52564b280ef12e65d447db8211042608cc8f69494a7ff4a3c5ba8ff516023fa4a0e896529d2259c4b7897122662bbc98f97bb1802625c7da99711a32369c02a8973084e25d423790bd1b02523466d8d6b12d62f54c9591f52d6e4ffc87290a52696596c9aa935d1fe25ff49928d9f2f565a24a1f8d031a0a591c7ce8331066e5b7ca8c92dd22865ad423e8407081619d4164897f2aea58ac111908cb42f25944b9956912e211bcb6f95191ede5ad423c840725ba55d433a9a172cb944ce947896712de25cc4ba956912e2259442591332dae183c3088a090c0a4bccccd97a912d65e444cf8085026667ccaa293970f620bcc8048d19103e570cc1f9757009e560c77f9a1b0dfe53d4a5e95d8a26725c44b7897508de4a3c4b3913307fa66ec4b8928f12ce44cc0a8896f12e625d4ab4896507fa417c9c8884b2bfa3d34106905d2bd601fcbd897d4abfb1c8c4b8928f12ce44cc0a8896f12e625d4ab4896507fa417c42597192a224e1c8d597d50f5656347d595fd234e65bc8a2896aabfb25d44b9897107fa1074425846f12ca54647be95fd045e416c04290ef0e12138ca6a55fda80657f2cddc96d272a67c412f82911c7666ec7b555fd91b664f2a88d28f12ce05444b883fd0e465c644259a431ef6469c01c819912d6567cc7c95df20ce5444337867111b650bad21c96f251e259c4b883fd272255a423796852a32466c3d887ab2ec602a4ac68fab04ae482c35f9a42a26725c44b7897508de25944b9928f12ce369c8998f4d029a0834cb795fd251e259c0a68971041a65bc4b7897319de25d44b28f4d193e11bc5ba8ff516023fa4a0e933729d242f46c0948d19b635ac8f08e9d1a322bbccb89a3b263e3224bdd933b268643949a3965b26aa4d747f897fd264a367cbd59689287e648cd008bbf2a4557f6d1d896ca2671cd46d3884b193e4a3c4b3896f12e625d4ab4897108de2dd47fa8b011fd2507499b8965217a3604a468cdb1ad63004cb8987f2f76625c99c935721ca34648998d1919b64a3c5ba8ff516023fa4a0e8967291a65c4c3f97bb266e3004c4b933926ae43946d3897512e225cc85e8d8112de35acafe92d10f6267ccb729a3924e20d146448c93275d49c639a971912de336c947896718022dd4cb8948d16023fa4c3f8ff5283a5eecc4b933726724d5c8728d6b1b0225c44b990bd12ca369c68c95fd25a21eac7d587b133e625d42408133281a4e6c42592711c5a236c8d6803901de41d4454877d0ee21f94857958d28cd42be4b7956912e211bcbea99d7215e1d4cc5895d707723b0419d93f5216e0cf2938c97512de25c4947896727361cd4237897324e202a4786989504ae492a899c96d19160d1412f840d177e44ccc6f95cb3472324c6538cef30d6338cc469a292d0a1ec4a9052d192e2346439a8da712e642f46c0948d1ad660f42cc88db115233bc5df8753341e3224c918c9325a261aa938c97108de466cb77991cabfb25ac5ea992b23ea4ffcd1c93afb13a338c9d7528fa51e63f4afe4fe5b1623f949385029a12640a2afed28f2bfa3dcc3d6896f12e2184cbdb896d04be0d144259293207e57dc1fd930d24ee5c6c9728e4d2ba601fc94b94b925f53dce4b78971251e184c42597271ee644acadb4f73a51e3dccafe896d12e64d7c4b89727109625bc12f834512ca08ac0b29991210e44ac4258973332204cc9af841d2bfa25b44b2985112e20fec94786132bee3dcc1158f4d12de097c1a287ad0d5646648ca8ed5010a115c80492ef2cbd44ae39a912b1f21421e843896cb32325c44b995fd12da4a3c309935f2bee0fec20e9990a6bf1cd494797192e4e4f2acc8c96512e225cc4b795fd12da097c94787ad12d6403493b83bb2e36406c39a884b126a3dcc7a683450c261aaccc8935f20ca4a5c95e83392cbe5f44abb87faacbf25bc4b9906526be4a5c19c92bd2cbe04bc22699650ff566464b58965045625c47a686ab1ef60124ae391fb0df241bca109990acbf25944b8927707765c6c80d896f26be419494b92bd1cce597c8045597ae325426b938f909ee725cc4b8896f2bfa25b412f8345251e184c3d686ab1ee657dc20e95092b2e692c14697d324323934b5794df1f66665ad25c84b12e6542494786130d563dcc20e89712bee420cd2598db12e6107482d870922b1636eba592e90e124562a84d73112d53dce9479a4b2fd54c363d6852b261957f694787232e325c9cb7359a5ae32207c986cfc7261955de37f97dea5eb0fec97a5a4b8c265754c0f852b1f214a3e9479a4b2aee25d435599a5094256f2cd2c96f12e2213c29397810e6a58daabbd9c312d5692e4ba8971251e0db44b7846f0d562594d2580552aee25bc4ba928f12ca692ccd295fd1ee61844a8485810d56) (q (ReplayFast.packedGroup 6 0x683c87290f51f7268e49a3943f2cb65a249aa97ab1b3e593c7f897fd235e366c6c48d732ca233dc671989d192632241a2825f007e40ac1584f519d2a417c38387351096234c8e7896b127e5c647a8852d2c625fdc78c99730f56422a7a8c7352e3224fc383884b11a6207c3d597352fed555638387351096234c3b899ab2aaa3d4274ad05f1d2a1cd4a974fcba0be5fc44b586050a1624fc7e5958e9d2b417c39a884b1d2a1eb481f99a49d2b259482f99ab09c61c1c425928f12ce25bc4ba95691d2a10749b2813320e608bccde8f970b324564ac6920aa6cb417ccd5897512de4a3c4b3939112e20ff40a8841d2ad21c1c39a884b11a61dc49b28f4d041a695c82e84a12bd641e496696372c2e435a9b2c73520be5c644b8928f12ce0ff40a887071096234c3b8896f26ca417c4b5893f342a181442587070e6a234c8e7896f278a54448bd938726e655aa9b2c96d26ca0d147169a42a6e7545c29696089d2b417c38387351096234c3b899ab251e3d44aaac7352e32234cb16870710961dc42d18fab2c12445caaa8e9510525bbc9b98f651e753d467488f951ea24b347b28f4b0e8a67149b39136a0bf417c293897312e24b3c1b389750e6a3f0a967d28f12ce25bc4b892cf343a417cafc928f12ce25bc4b892cf343a1cb482f884f0a4e25cc4ba846f348e25ac24093a12c6e4b6a9d0da4120bd691e947896712de25cc4ba956912e211bc9679a1d0e5a417c42785270c0a1b042859a47274257247a696372a2e4b6c9c390210cea4b74738948aab93417c967928f12ce18144b789712b926872967d05f259e1eb4ab74e719ce225ba967c97120be4b3c7a69a40a59f1cd44b7905f259e4a3c4b3897312ea53344b8846f109e149c913873520be4a3c4b391ad22fe58d2913d22712d61204b1b92db3481489e2939227348e4f8aa66d4cd12e625bc4b8928f12ce4e4420e905f1f5e3d34d204faf92de417c967928f12ce25cc4ba9569325a3ebaa66c97120be53347a69a40a99b533439a896f20be4b3c4b8897508de213c2938973251e259c7d788e32ac65c64b1b87ab1f5641d4a8c8e7180fe39c4a9c4faf8e6a25bc82f92cf12e225d4237884f0a4e25ccab197192c6e1eac7d58faf02661204b5599f325b6452cb6b99d73156475c73154cd92de25c44ba846f12de417c9678973251e259c4b894cd1e9a690282fc97312e2417c9e783652fd5417e947896712de25c482f9a1d0e5a44cccc1958d1f85660e947896712de25c482f9a1d12ca660c8d68973084e44cc309976d2d6654a442c95f3056a62dc29692e933064a3c4b3905f12de25c44b291ad05be0b7402a82bb05725252974d2e92bf554a64b280ef0b3254a2cc1d28f12ce25bc4b8905f343a1cb489999832b1a3f0acc1d28f12ce25bc4b8905f343a1cb44b280552266184c3d6998306920d0472491ab1fc614b42958845109a3e44ba591330f5a25c4309896f2766259482f8055251e259c4b984272cb203b497395932cba25ac111823320de41b449a95e3284658ac934891328823e1c8f656598b325962ba5d74b2a565ad44b5984f2dbd660e82f91330c261eb44b28973251e259c4b78971330625944b9928f12ce25bc4b8846f2ad2466cc968407081638cc4b9905f084e4a3c4b3897112de44cc3d686132dbe5ad49df8e7d25ba450c3848ec712ca0154240847d12d6685caba9587069e088c8f65983a5865b7cb5a93bf330638da961ce33258538de02a8973084e184c4b896df1cfa5ad471b974b332a166443888732b0655b2cc1c971233626b40b981751f52476c8a5807b33065d5a82fd1330c264a3c4b2897112e6259c4b7905f323e05441fe900d00720664acf9750b23f212c4b791330f5a55ac3098965251e259c39a9031323e03bcacc9750b23f44cc4b2905f323d40364b287ad10964a3c4b3995f12de55ac309939112e20ff420e919b325a58a480699c732f1657e39a9030aea346b48bf80ef0f5a212c39a90312ea2083446d876b0b32657ac8fc7ad10961cd44b78973251e259c4b89a112296647c4b7928f12ce25cc42587ad2ad61cd481889713422452c30991d311c6105c212917312e6184c8e988e312e2466c2cc9074b23f25b4c8f9727225545ceb14847508e656dc9df957510e221ccb5a892f124e54e4ac1912d20ce20ac38488370ee242648b9984aa3a71eb44258735342225cc4b8914b23a65332d08ce331c6a5a12a66d19b2dde1664c8e51d3a01a4efc4b596b523a5417e425896f22661eb4ab5861312ca25cc947896712e211bcab4905f083a05441fe93912bc25334d088e2d2b5e57aca8893a51d7d417e899884b2e4e44acbf55a118f5a212c39a896712de25ccab496850e6a25cc4b88f7f02524b741de914324d21c24b5a88db204544ce4b28973251e259c4b7897112ea11bc8998427333668440a883fd2ea65b7482f8e2d235a00e40cc95af05ba0b7cc29900923da531487b91651c8a66e424d8e5928464dc4935505f92e625bc947896712e225944ba9133333668449c883fd02a2109cab4905f1e9a08acd2b907933a64852bd1d4a12f45417e4b7897312e24a3c4b3896512ea44ccccd9a1107fa11bca8c9a1d02a21cb4ab4905f2722212cb8c9a4312e625942139a1d0e5a212cb4287b1298a1eacba98341270e545cac695831eee66e4ce980832876) (ReplayFast.packedGroup 6 0x574abc4c7991f4220a429696312b065e2438187bf2209492e9258ebb0f3225c44b998c124ce5bd4a0899ed1ede212c39a82c92062390a933c97112ce1aac4b2924b12e6109c4b586050b1a5d3c75d87993182212c39a8eb528860d441a78fe305760b2416199cd346a60f49e4896d106600ecc5496df229611e49338f93025264eccda8f6f0d92655c74d965301e25a6aa21c58d0e6a3ad442586ab12d61814ba78973084e3aec4b887993182259402a90dd288603bc83796df22965ad43f887f70e121d943ff926711523e4cc8988b9288e66d2925c9670b1a3aec39a924b1d223f02925cb0124b22dcc7f4941d12ca53a475d8aef263e5eeccb887350f32212c4b3858d1d6a327c6d391f11ad625c44b98d81217a63049258cd91a325bdcce69719307a14b44b68c8b106a20cc97192cb1ef633bc9478bd729de4d5cbc190e5268e596c9aa96d1287e5a24bd58d9f264a43ec7f893cb2ff94b2e75d99cd12da4b8cb7b852d0e6a5c6468c924b19b225c44b990bd1b022c0492c8b731fd250744b294e915de4c7cbdd8da723e235ac4b58bd51e6247d4b39935721ca4b2c9a4965b26aa4d747f897fd264a367cbd5968919de50fab68d9212da24b2a947cebb2ce63aec4b8879912e6630439a884b2062163435590a720aa4a3cb148ee5343d4a3e0db8973090225c496b81f91d1e452c9379591326d4156302879933321a8c36186590cb64152965d31f17be68e4c728bbf26353dee4b984811ef6452cb55912d11c61c248e7524b9d7625c43cc89650e6a212c81889670b1a3ad4355846f339a68d4c1e896d0f8a20cc3e987d504be492c425860531524b2a925c96b2496012407790f321425a3437f98609d7725c475d928f2bee0db47e2528fa51e3aec4b8905f279e259c4b795552f4e687275dd05f1cda3aec94789671d2a25bc4b89a1d21a24fa49c999a70f5e1eac9ed91d89d7743444278527251e259c4b789711d2a687439696371d76545c9c38e711e9a690275dd28f12ce25c44b7905f1cda11bc8688527109e3a54d0e872d2c6e3aeccd387af0f563eac7ca96ef2bd643449478967029a6902af5ce7f2bd66902868d3e9251e259c4b789711d2a687482f896521a20ff4b6e872d2a9e25941178055343a0214b5795572be625d49cd959aaa9f553cad78e6caa9f3a54947896721a205444b8954f27d243c44b296dd08420ff4117805520be25bccde948b1ede04b41088213235a66e48dc82dd05be095c736846f2012126c71298652bad434694793e91d2a259c4b78971343a417c3968e6d08de4e6cacd90d11d76590cb1897a6a1a325bc82f8971251e259c74a9a1d21a258c4bd350d192de4a3c82f8e9512ce25c4d0e872d1cda4344947896712ca25bc4b88e95343a1cb4a8b905f02a63e543a896ef3416052c0a793e908de4bc480497571ef2095cb8d95bb20363f7c307861129e13f7e39695171f2a1d4402a97a70baa21a47ef93f32c1248948f79212a1a3545c868948b2d660834bd38599243221a44338f95241618443a894f0ab3711bc4b2822f00fe4b9cb57959aa1a3434473f4e6d92ea184ca8254f18baa4fca8f7d06f23dd43462cc90d0ab3702a472295172012095cadd53e9a0be63349f4928f12ce3a544b78971343a0ff439689652dba417cacd896b0c0a1eb4bdb958110ca53c47e38e6d2ea656bc48989112be6544c72482971ed238b496188c5014e3914863811108ae423c9e69063111266ca9f4d05f12de566c4b8896b0c0a1eb494789671d2a6874396958110ca53c47e393e912262444af98f6992d6181440f8f4720663da4cf3906f1e9a5d32acdd28f1d2a25944b3897112ea566c1fe96dd342a56be4b8896f08de259c71a8ebb2b5e4022d0ac97512e24a3c4b38e952b3625bcd0e815107fa1cb482f896b127e259402a9a152ea6553c2378605203653ac296852b2b1a58c4ad08e2d25864a544b38971343a05441fe872d1c5a4b0c1a0807f06a24d043d596092e023ddcac894dd211e497494d80832da60c2476592d8a52b443494a808305e60bec77954eba51e25c4acd896b2a2625c494789671d2a25944b5896f343a1cb47169517270e4b0c7a698f8ab43417c4b5893f0c0a4a3c4b38f6f272e3dec01c95a12e021eac38194eb2b8e66847b850c792de01fc4b383fd02a2259402a9763218e095c7338335065e66e4088925d2da60d441199556aa27259c0a8954f07fa57acc7c559b92e225bc94789671d2a687482f959b2c625e9a94ad6312b1a25ac49f8fb7221a1b2483792952a26432c2b095c0ab374a3c4b3896f12e23a54d0e897508de566c947896712de25c474a9a1d0e5a5fc482f8e7f2dde16647ca559bab36590c75d559ba51e259c4b78971343a1cb44b2805512d6417c80d98cb2b3641bc7a69100afe34a3c4b5896712de25c474a9a1d0e5a417c0a6959a9d7725bc4b8825d1d753a5639a8e952666417c74a97f10a4e1c1c39a884b11a61dc4947896712de25c47e5997b2e325554b1b911734ba5e0445883ed0e8a4e5274ace9520be1cd446987071ea21eb449888651e32408a7a8d28f16ea3fd474a8aef1fe650744b294e916024c7cbdd99711afe417c38387351096234c3b891cf193e259ca468cdb12de35ac4b889751ea24e6c9788d192aaa0ff49c99a4519de30047da91e10efa2efcc4b9343235a)))) (q (q (ReplayFast.packedGroup 6 0x4fb636193eca4973aec7458ebb0f3225c44b2924b1c6638d49a280551c464b9ccc28085045e43c4ac680a92aae6264cdf90072afa25b439d873d106a5deccc58967081a00fc93f82551ed65d5cbe796b32431388e4b589711c4656347a698f89c473aec4b88e23268a492c730c96501da1e649c5983d12da20d4206803f2a723984b2e82c330b1388e4b58605268a259492580ed1d7625c44b386ab0b1a388c86e885923f659a4bc451fba68a3aec4b386ab12ca492c076897112d61814711858d21ba216402a91fb069e0d44730906f12e61e64c60948712da25ac30286ab1c46163439a8eb5346a60f48de883331524b4c826820b041e64ec96294232f714b4e30287990d46666436192d3238624ac3fb534592ca492c07698251c6638b4a748b011d761e644b8884b0e6a40c457791a1268a684466c8fc1271660f4b8c852d12da20d4c6192e3007e455c75995391cd2419c730820d177e3004ad28bc9312e4d5c8729a13045e4e6c87984e3009e66ac7b5897334aa3de412a813309026184bbd97c5253259bc8c85a1398022efc9c58c8b0e6a3f0429697190f3260f468c8aef1096369c8f88d6b12d6684cc9586052ce64c54d1c8c9325564d24671965b322a5a2476c870711a6535cb1891cf30c25494a5287cd23f13b666b5897112e6360485e8ed8a68b3aec4b3858d268a3a44b7b534592ce163439a8eb50d56259475d8799109640c492580ed12e225cc9a2931b010a08bc099848121e6013c735998f24a6621cb6b81ed1ef24b7c2a69860a6373aec4b2924b0e6a1e644b38973271625b49718c8b1f8214b4b8c8d1912e2630485e8d8116024964a748aef234250745b9931f2f761aac64f98251b4e47c46b5896b17aa3cc4b398bdf26ae5e0c5df8ee533b24c6ccb698e51926329cc46933d2692596c9aa935d1fe25ff49928d9f2f565a24677943e9cd725cc9a28481026608bc0428799307a20cc9c5896d346a63042c686ab10961814c549055036e077c96f8e6b0a9a46f4c3081f90dfe406488287c329254d162c686ab0f3225d4a6799b12d3241643098871268a25acb5a96f52a3604ccc74929912da07cc8de524b9d76492c3cc99b112ea21c482c95832ded492e75d924b0e6a535cb7b97190a5a67a2830d82d2a35492e92589651d761e644b8897331824184117813309024b042138f85282267b491590f12eae3aa2960c97320c2120475d89710f326304925896510961cd4818938b307a25b441a92c1235a236c747917f05ca655c10882130ee21094c8852c19d762bbc58092c116ea2594a748971271625b45df924b20c2212c39a879912e66304818983d1fd23aec41a897110961e644b998c10e6a3dec81884810266503430290a7284244b48d680ef11b63a3cacc82e532ae084410992df084a595ca1196dea25b181475d883512e225cc2408133281a1e648a592a92d5644b4b14846b08ce109438499272aea44147b89157347d3fa65eb931b1916327c92c8fe9283a4c7cbdd9971291a548cd00978325c64d5c20688351a323dec2408133281a08bc6c08da723e2452cc5192a92d5644b4bcf98e52c5211ac23388e3084a1c2466c8c932aea1d9c8728ca722ae54e427195c520ce43bcccd994723255b7eac8926eb47f1f0c78e5061a0c225b4ce68ebaa0c32f5458092c116ea3fa44b88bbf17922f7c92c941d27463cc4925840d25c625ac8fa8ebb0f3225ccc6090bd1b022594a748da71ad62bbc98d98e52d6e4184d1f96df22964aa467790a7086e10cc21c979f315a33646008d192716439498a8c8b192a462c8a491bea0c32c0492c92c116ea3fa4a0e93a312e22efc5e48f3125c62f545ef896b23ea2594a748ebb15de4c6cc7296b72cc225cc6c0924b1b4e47c464f99411a324e2cb7b8c8b0a5a324cb398ca72ec2666cae2d88d2b8a5da48308c00b33725c485e8d6b31fe4d24b2d935526ba3fc4bfe93251b3e5eacb448cef287d4b0675d89710f3225ccc60924b12ca4b04213999b1f0a5044cf68133272e43c4d29599b92e21aac4b292c100aa492c75d879912e66304ccd858d2dea5d3c4b59a49249600fc4b892c11d761e6439a9443336a0b0c7f182bb279169264b6883111761cb4d24995b290e2164422884d2aae3edc83780ef01e203ccb6f914b2d6a11f4b15944126de3e1c7a9929f2cae432c7f252a992e2103495452c1a4962594960915912e2259496092f912da212c39a8ebb0f3225ccc608f7b0b1a3ad4b308fc1307a14b441a8833251d456675d879912e225cc97c8133307a20d4b7b852d12da212c39a98c11ef61204117858d0d5664742d691592dae5deccc795b90dfe464c85097430f821f0c8bb515992e625c475d87993182212c39a88db32ae10940998481281a40c42c69159235a03bc8bf98c70baa69528acc971081a212c75d87990e6a40c42c689733182452c896870922b2411cc63906101e203ccb2b9954b2af25ccb55905b22961c248d6917f0ee14b064b2884b1d761e6439a858d1d6a492c4b599b512da68d4c1e8835106662a401f860510961e6439a90310b1a3ad435597310d7e647446d820d318e16ac2d68f25289603d496098330c8d66d642594871d755bd6364822b0d45492e4258735249559a639e873b2cc259a2925c96724963aec2c68e911f415e267d0852b29c25e22933c97108de) (q (ReplayFast.packedGroup 6 0x5e82b34c4a12cd1458e8b1896ab087610c4b452c39c5a4b0ac75d8eb300962460d99890a47f22e491f51a1a34267d299cd33926ad4cc6c4b933126ad473e46c8f24ad4f212cbd4881ea80f4f64ac5531d92e2097c237840d1ca25f94804591b9b0235d46c48da132364c72b34c3772cd142fe85f85dea94f0ddca53548f993e523a8a7d14f213d5856b0a8974ae4b1664b9294070ba25a9cb50555faabe6362a8fcc9f31b2547c8d4548fa91e46a2aa1d5432d815916bf2946aad8f5b1c95258a797ae25acc538f6f2c8a4c52c01d803251a3dc28d0d1a12c4159a614694a6b13f25c420691349d433a84c4f53ed90aa4fb2bd1c9731b0242f49aa97ab19de5e8ac64c8e33279548ebc99766aa070ff41b29502a8fb4c5ca3e955caabf68b4d159462a46725d47c89232b0a364848a49a2d345642c47c7541da65a3fcca0e931f2f76625c8a4992130a24492c41d31f17bd52864b98d81217a4d54a5057f3aca25fccc4152a192de470c9505613a62a584cc6c51c192de0d9c24091c12abd683ed0792112c262dd4a91541f92d6140c338962aa03f24fc2b186bf203d4a86c1992a09e6b11a423d9164b1074c44c414fff9ffe480a799c96b1eda59242ae993ab2bb1eb449a995cb397452cce58f6ea49b25b41fd828d04b60b44926572d86ce5cb2736c2d71cd9481e88b92069e6f3cdc79989730dfa3cd4a0f4e6d807a38a2cadc59911662324cad58ddb45a6372c28da2d345642c273fcc9f312e5e0cd1299212ece68bca9a542792e65f84a139116a347468c671519f91b61614c0154a192e235ac85e94a0a27f367c89f51a9993e46a48cf54b584ba52d2c3ed65127be591cc3e8ffaa6535eac9945621a65a5882995c975126a4caab2ac96d007e5952aa0d0272a814ca66cf8d731b1244fa995c79d246144fe797913eaf370b5cbcd54a19ae6367ca50932b235e4ca47f8523392ea24d49198974a243412489052338f5a48caa2bc25f12e15a7e4ba87ad10ca5a7ac84d42305926422956c46b255958be42787992c5d548ea919766aa1f543c7f953259b4e4c9291bc735246d59de6cf91aeac8359044b6516397ae458cb3b9456a71314949c451898f5a1ec4cf9531da35e4c72925c2ff31614c76b27931caf47367c67b964f2ca23fe46b997a2a8bb5174a165733adf23e4275dc36712e148fe41986b5247d432640090c8b08719bcc2158b999b625bcb2893df1a063414b238ffb066662e4cb14e619cc23a2c75d4e6192ca3984117973324963aec3cc897110961cd438388d32dee4e2cc1e90311d7258c44b68835231239fc92589651d764e2c4b698510f3260f441997332dee58c4425873520623984117870711a63ae473686ab319259a4981982b3356473c27194a50c1e15348bd96a7205a464c7c992ff24a6455496f893924d952969c5896d12e25bdcb1891890f3260f446987070e6a212c4b2822f1cda6184ae08f79294a432c3df87cd0f9e4e9c97f90a1331e45ac8ce90f32a7e3e4ca3a90cd30c65f6c9394e7f92ce054401f8e7f2bce60ac8b891ad1c565f12876d17b21d939864b8924b1d765ccc4b5966912ce0ff40a88e7f0f32212c39a938b307a40c44b68835007e398475d973312d61e64c1e8833127e212c383873527da234c302982b239e51748cb5669927e1e64c64966929c260accd5986110961c1cc1e8ef92d86219ca52953d0f9a1f3c7f38f70ae672594b998967220a4fe44b2897124965ccc4b383fd02a239fc4b98ebb0f326304882841d299e5aac1dd901b20b61c248d3914b272608bc4258735271660f4caf8eb912da20d4419889d118e455c82a53f992e6492c8d38133045e25c420e8ebb0f32630442587352dee4e2cc1e971932be14b44b68835318600fcb55848127f2452a882c97124965ccc4b383fd02a239fc75d879910964e2cc1e995f12da20d401f910512e225cc75d973312ce492cb7b8e99271625944b594cf12da00fcb30852d2ce61e64c1e883502a20ff4425995f0e6a18147bb85a123f25acc9f0915722a6567ca2983ed2056066c12d8e551cae62ec23e977ca3f31afc35151059cc225c475d973312ce492cb7b938b12ca25ac4b6803f0f3260f441a815107fa212ccaf87350c0a39fcc3086ff220a47e43df96b31d1a514c44d825b316547e639a884b0f325cf488287bf0f821f0c74691f91136473a730ce6122815cce9258973083a3aec4b8879931822594c64884b0e6a40c4b7b9733307a5c64296896d106a630cc288eb7045e04ccb55848120b6583c1de870920365e444b287990e6a5c64b7b852d318660f44258973318244143e087c31fce40b47bd91cf118e39aabc8d79132fe1c244b683fb0b1a1aac7bc829104aa3a8cc3096e11d561534a3888931d7165fe9d3997f1ed6473497e838f210d3ade9258ebb2dee1aac4b586051d6e3a64b1c4eb79d761cd4b8c96f70a5a25ac3cc9a351d6e1534770884b27da18143cc86ab29324b7c339942b29a65cf4c9b4eb7a4963aecc6498610dfe327c42589710f3225ccc60973319162bbc39a97192dee14b44b294e916022dcc98f99711d6e324c653896d25c649648d0941d27463cc49ab99412ec225acb39983d1a321aac85e8d8123e235ac77299d9311a4cf49a4965b26aa33bca1f96892f56367cb278ff12ffa46bca508d732ca233dc67191292209) (ReplayFast.packedGroup 6 0x14ac28496073462576a724d0d712e6543c4b6896b12e21cb4afc89651c9255a48e7995b126a1afc10694372ede0d9c23786130f5a3e448b48e392b6222dcc37913512224df4b429033006621143368f232c563ccc7c9906f1ef25f8c8da977e9c930834a1b976f0e5a0d9c23787ad20ba0ff4724919aa1af543c4b689672dcf5c9c39697192dcd4c8e1de89652ede45d4991914aa40b589c9155175aede5a12c37c0ef01da5462923d24712cd543e4b6950f30de5e9ebd396310e5a545c2cc8f950ea25c648ba9204a43b25d40db943724521ec417982f5334e48744b2586f92da25d4250986f036e25c486b87b1334e25947a289672a1e573cb189642aa1f25d4c3781b7286e25b44b990730b3225c4237918933e60d9ca8799a705e60bd40fc89651fba6244a35976f00663c9c75795189fbb25b4c37897320e641dc4b34eafadde6472c37c96d30de1cb44b5893f0c0a465cc1185991d5e39844b5986f28061afc2cc944f203e632c281967511aa25b44b88fdd0e5a24fc30291970cda158cc11905d27ce6044a8b92b90d5a20bc88d4eafb2b65e9c7ca9631116e3abca8b4fdd92da61bc4b58967204a573ac37c97312d61afc302897512da1cb42cc91cf30de25c423793e732b63f74cd385270a16668cbe087b10d5a5104b3192c49fbb25ccc37897127ce33bc6448e61170e25ac8fa8bd51fba2bbc9969621238e4cec4b28b012f5e53a4c4799772ab667d4c728bbf31d567d64b6940323c23224cc38d6b12e625d41b390bd08de16646c08d19339a236c83a8cdb2262648479f99f4a7cf25d4237820d12da1cb44b586bf0c0a500ca1b84a120ba0ff40ad93e72a2e50f49c3940b2a063be4961914b02b60ff44ba84a106ce11bca8196dd052e64a48da90092f920444c96825d07413be614c829712ca64a43d899a6a8171cb44b594891096236cb21942f2cc6502ac37c96d12ce41dc4258975094239844b68967117646cc4b88cef1ad625ac8fa8aef170e2dcc958962117aa4844c3799c316022594a74931931ca32247ee932d238e4cecd00955b2806486c68c948719b64524ce0943f2cb65a24bd19863177e4c3a8afd15f32d953f6b108b872ac253f2715d0fd2505584e425872310621e6441456eb970e5bacb09507392ea0ddc83954cba7ce532cbd0c52b2c7f14b47c854a1b0ea5a2467b97ab2ca25282c47cb011e3e2e1cbd794fdb10653f4c3756eb970e6494c0296eb311d491e26992469ec720c47b15903b3fe640cc00550d9ad625c4a86963f2f4146ce8d989669f373e6c81651e3b0ea640cc3154ad88de4024a5659fb92ea05b40b5900933f6478a8d6cf1f170e259c5b99211324a61ba81ed1f1322940fe81f903cb0ef25d43d29876b21325cc1a79908b2d30ef41df928d1e7d532613699b8a15b0db423790d72a1e1ec485690229cff327cb1994912241518e9a1955b345a68aca319000a54b25bc97f9019254959de81696c6af7f5ff4bdf91aeb1ff327cca098feb41f5bfc67b5121a34661d4d169a2b2241479e64591e6adff2f5c4b596ff2a3e683aa91d8972a4563768d1987531ba4c52cb0ccd9234633dccb05705affa5944b829676aa4768e4a918e7ea65b4cb48135601ac02409aae5cd9b2f7967decfb95cab40f33bc7eb5253a87e3ffc8f892529faf62347ff8cf71fad658666c9960b0472134c115273b06e67a27bad9751eea59927c4cf89111a49cac0ad815340d59e6b329069201259e279cc9710ac6235449f97e11e725322b9ac84b2e6963fe64f98ff268e65a4a48598f993e61e4cc75171ac0a64a2bedd87932d93e3e39f96709e6f4d54b449110b027604c79b8f70a2235eac9ae934b291f5ff47f8555f97ae67fcaaf998ea3cf547c8f3948eaa1f0d9cc854f199e3250d2cb6d9ff32da49b4b2d8cdb26aa47c4a875645836e67ccb0282f52c89591e87299c12292340c682964722223e3ac31d3e534194336b4493249eb747c4bdd593f993e33644b79943327e340cb238f5b1ff5389e7138f70af7f366cbdf9374a8eb212c4b587991efe464c81692ff2e456586cb08ee930f94c968019a2726ba4c947f85873b0e6468e64f91a2b2c333644b7965132c261f664f987ca1e722b4454873d222d4c96bfe934b264a42f46bf947ea1d743ac80c4ea1aa3e3a84c175903b45a68acc8157018d8a5dec9e14ff9af065244cff996d1ff2596c66d935523e25c028ceccef19ed45aebc1916a9ff361d4bfd8fff1ff145aea48926cb31f67fccb49800b41f6234cb49a0ea4db67fcc3a97fb1ffe531a929ccdb30e952966cd91aeaff733bcbfd4ff9acb64d547fc57a1b2425e82cfad9c1287e531eb2d9689298d543ea1f935d2d12543c7f854c7af563cbcd08934b298d5e869aa9701a87e3fe69ae96891ff2543ebd5934b2ff958be7738eed2c5d4cb6996950f2c41580678f92592c01593e6d0964ea64b368499251af9b4246bad08cd9f2c9d4d2e6cf9324a6ef35cc9bb54f3992a53ca869cda721a54d766d3935ca64f369c993596db2da4d2abfdd7fb26954396872934aa68f65b49a358ffaff64d1a9a4d96d26915eeebfd9348a63f4c7cbdd587fb0fe5eeac00d80131fd683ec008ce4b11b623467253b5a76a258a8d0d1a1341d407e302901e9c5b38b4d0856c7aa6e5b1aa50d4a112e15706b1895c0ac935924b80524da49a))) (q (ReplayFast.packedGroup 6 0x50fc67b96892ca25cf28cfc97112de5bdc9c494c312ea06dc250903706ee583424095f90d22560cc5e8f79233e106ccc295432d82481472b81f52b39467e46d8d6b271242f4b068d8112de47c47308b011e3e2e1c4b294c312ea3d145b999252c02259c908987f29d20ddc0db84a115de4c1cd0095f925c61aaca148c8b2ab633645df918f229266b468c965b26aa089c0558599193e45f437f94911d7233bc8cf943f28ea5a24bb497ab30ea684467b97051fe158364b785992c1a3e9a939c52d0a5658c493957018a4e2354ab897010e766052b06d38912ea25bcafc84a10f32583474998cf2a76529c9ce560d92e225bca61938912ea0ddc0db84a10f3225947a289672c5e120496b90372bf24ab4b0684671f7a6614b7b920d2bf20a341fd82272c6260dcae0958321963de48e895432e72397a7ded38912ea0ddc25088d50b3225bc7de86912ded4e269c4896f12e616647d35389a712259c4ba94c312de3d147458964a71325cc9c4896f0b323e9abadc5a92eb53e9e74896f6a7131aac4b78799271225bc35587992a763e9c34896f69f4f25bc73094c312ea1e644b98fa712e25834cc28599307a1c1cce68f43270e51d4926538992ca54ee293953b109e4e3430793892c4958beae7963131313e9e4ba89711f4e0db44b9873512de23542cc8975094258343cc884b209a3ef27d3c96f12e6166474896f6ac1b39842c086bf298625bc3cc88d52c1a3e9ca2684e32c5e40b449f901f12ca5c7c37e822710b2654a956c34d0812126495653c38d7e18149e1852b0a5a5384cf454c3a986259c4b7972b91b65caab9ed8a1291f51fcd0894a5291d5cae425879912d6598473094b30b021afcb95902d2e7a50cc76690a9125624f437f97a91eda20a426f8833105a42faa61c96f29862594a1b896b0c0a149ca9d95072bf200fc10686bf12e21034a0187992dd23b5c4279737205a58947d093871dc21cfca258f33225f18bcb6354c392e225d44b794c31eae0d9cafc840d015625ac7308599007e083435f86050e6a236c86294030f323f04c1e868d270e4a0ca258e691d1e452c95497dd2c52432c12d83932212406c816912f30a93d5e730859912d61afc30289730ac623542f19661239e4abcc9d90f32c62225433686731eae40bca8b54c3abf200fc106896b12de25d473089710f32530c4b58e610b321e64a018f4d2bf225d401f820d0d7e5af4b34873511b6212cc1e917d270e4a0ca2580f528115af673085990f32500c0ad820d12d61afcafc89732d7a632c2b1893f319a2354a27901f20de5e3c2f1971f1f02409442c988b20365a72a61c965319a530cb348972a04b23542cc86bf0c0a4f0ca7090250b5614aca855955ac826552740c97108de574c7409664aa5b54b47c796409c5325c4206825f201e41a471482d1200a499474b971ab273236c8be89f7327145c64ba897108de5f9498e9170a9ff01fca7f9762a1cf236c4b8825f21cd60d646d873512e2097cb9a9835222e439e8738f38b00725c41b3858508de097c1a288db2c26647485396ef2c825e7c83283bf1efa600a75ac7990e6a3ad48e19154a54b13e495251b3917646cc7b1563392e6360485e94bea19b33dc6b5897121ca480cb2d90cca35b2f5c4b58b8712ce2dcc8d699252c653cde68c93432a2a3cdaa61c50b109e1b2ca6188db1fc21384ca886ff31a2538c9c38e2a9e6f4394a1f8f369ec73d8c4b756bd92e624fcb5e973533565f843839117305213642848f9b1fdd4706b008bbf28f552fe68c99ad322a3cdac8bc0ef322d4a3668c96b7251950a62c2896f117620c4a1494bf23814a36ce0965b26aa4d747f897fd26965eacb44943f251a4522bc9cd1929e66484cd6965b26aa4d747f897fd26965eacb44991530c64a3683b8c8a9e6f596c79b591780760b5cc8b59fb851a0feccfd596992ea11bc1fd89731ad65e7ccf1965b077e65a4946943f2a6a5a24c3a97a2a1134224bc998252b7e4932a40c965160253a498c562f927e1e64365884f2c5e52027dece612e5625ac0db884b12de1e643838fbd205a4bfc3fc91552032444c83789291272089cb91984721365a1c2f184e30bda17a487c902f1f023c0c71f519fa33e236c4b7923f239e1614853884b0f32404c355984328663dc4b5a8653203247f2c21c6bd0b0a610c7dd86510ca622d4cac501392de429c42587992c1a50cc7b896b5125613e480c9013293a20b432a960aa2272594270909b1f26212cb9a911325ee3db4a7197b3244542b6839897311be25d40db84a107f60db412f90db2d6a1c1c85659fb92ea0db425099fb2a013b8e01d901ca98f5614902533599b2452499a90e5298d4cd666c9149292233644b7943f266a3b8c89d55f992da57e4b09896ea853259c26985eb2852491aafcd5f912da543c30987ad2c2a45744b6950f0f5a41744259212ac2b656c39685992c2a5064396852d0a564f2aa0cd2132a2e20dca0c9032a2bb25b4a8796e712cd60ee4b889670b02486c79f84d30bd660ec8ae83bd2de557e64b6950f2bf225943d690d7126238f42cc91971e8a59344b351979f8e184c4b5919731da18bcb7e50d792da543cafc8965286e1eb44b990d7041a25c423783670e5a39247a2822725e255a499198b104ae51ac019937d30de5bbc8624e49aa1e5c9ca87896b126a1afc3098e491dbe) (q (ReplayFast.packedGroup 6 0x4a8a776c96f1dda3b9c89d9a2b19b26454c3a8f633499460e0db8227230643229c4d5f912ea4e241a299e92e5641ccce18967041a50dcbeb99a72bf225d49c4972b068a67a483999c312ce0834a1b97d72c0a213c01f85990d8a149c302850b318e402c80790fd2c0e588c27184db2c4a3ddca3959a792d606dc4b89189334e6872bebc5990a4e5f5c46d8735323a65d4b1a8971313e5bbc12f9300b3875caccf486c50a4e4e24ce198392ae225ac30786112d42213cb1b99f312e141ceb958e610b3267a436285272bf24e241a2897520e625ac30297cb12ce59a42708853286e236c39a93d7318e13fc87e572bb3d24e244ba95f91cc225cc46a972b319e5c044b3803f041a50dc1a2897104be11bcc5f9a1d0e5a66dca7f8e28ae03235429395712e021844a7684db2eb646dab95c97333d24e244ba84a12e566334427921d0a4e4144ab886112d4267ea90ec96712e208344ba84a108de0db490e9a1cb3f725c4b1b9780ae57633ccf4d5f927122594cf4972b0b3225d4b0280ab068a25c4237836733f606dc97899850902551ccf99645040a07e44b3936d0d563dac09891e512e2097c747914b33963dbcb3689cb24f20be49da59fbb3d225d44b883672bf24ab49c4846f04be67ec4b2972b0b3202ac1a2896b32ee08140fc936d1f523a3c83292a922965bbc202896724de1aac9e1959128e24df4c8080f301e239d48f69482b2ef39845c38b012c024e8c4b591f517aa2594a7495f9271267a4b958aef311e65dc35f8971280633bc4ba836708de097c6b599fb0b320d149718d1922e2259c5b9921127864c646c098e52d6e600c7a1991d20ee336c90d96ef19165904ce0998720ca596c7be950cb3f757e49c499e92e5667ec4b8572bb3d2259405595f927120d144ba859911b61cd4b95991d32ea25c4b77825f08de60d4aa381f91d1e63fac1ad38933d239842cc972b12e2212c4b289752bf21cd446d9975323a5bbcbcf83bb04be11bcb8d901b19de42f46b58c9f170e2c04b0080ab29d20d149718d1912d62f549d1940323ea181435f9835327254d457798c71b024d0cc47896716e62efccbb9211262e4c3cca097dab1ff3ea4832572babf24b8c7308b8716025804cf4938920e64e8c4b591f517aa2594a748aef311e65dc9ab86bf0c0a25d41bb84a10e6a166464f80ab068a34644b8825f08de0fecbaf971d19de0eec80d98352806212cc9c98c71e7e259c5b98bbf262e4844b95930f31fe650466d9879331e65a2cf4c965271225d4cf4979725e2089cafc834512e2097c23796792bf24e244b8825f2bfe25944ba99e92f2e4bc44b988d50b3239bc8289229279e0dd47ba986928dd48a6aff89731cde57e49718e61278648445808f1f170e5504cf4938912e268745b9992520022594bcb99850b320d145eb92730d56608c677897525e206dc6bf9229040a59944b888d5068a097ca969881343a2dcc4ba846f1ad6259497894e916022e1c39f89cd20d259c4ba48f952a2e49ec8f28aef2b2222d47d18f9f2e263dbc7ce973f302e17ac7c0928d1ee2336ca729527205d599674096ef323948a64b8897508de4b84914567992ce62fc01f97e5081a41a4b3c82b12cca5c6cc8255ffb3d22594bcb9985271225d497885992bf257fc7a2914712ce1aacb76828d068a25c412f846f07f6678cae99005117651c4158579792e602acafc9389068a25d44b597972786259c106803f2fca4a74bb7900f12e23d5c98e825f08de59942069a58af2f39844b586bf12e61664a27856312ea500c49f901f2f2e1bf495a55ff80a257facf4c973271225d4afc88df33d225c439a88692c5a439c856896ab3d339844b988df12ca4e244ba95f90e6a5cd4425870733565c64b0484e333d2445c7b695ff0942632c78c90ab25e2451cc7758cb909625cc46f896b28065124c65856327065ea4c9885032f2e389a9c4d3891d1625baa39d06928e55cde3cc9736a713236c4b8938912ea0d9ca61860f2bf23aec4b3803f041a25bc3cc919f12ca02ac9c497eb307a5bdc78793870d1a3a3ca258e692fd24aa2a61cebb12ce57e4206938912ea0d9c01f820d12de1e648cf94c312ca089c055960d1cc2166439a97eb307a212cb7b98610dfe3cac9c3904d0d1a1a5c75c8e8f2506512c8a592a92fba58a412d91091e3a406c816941122f93aee9c489751d7625c439a88db12de5bdc7308f2d233e5b3c7888599115225bc3cc9389217a183ca618965044e02ac34885db09c63e5c67791c1270e60f2796c97527123aec4b888db12de5bdc4b794c3271233bc85e8799233e259411380ab0b321a5cac198bd11525b3c7968eb923824e1cc1e51c19176322c6b58e61170e57e458092111e3e25bc9c48aef23825ebc8f8919f12ca53a4b068d8119b24b8c68c96cd16e64c1cd00955b3382596c9aa935d1fe25ff49a597ab2d1250fc8a48bbf231d5b36055820d007e3a3ca2592a92c525b328cfc97112ca530c4ba8f4512ce467c2a6860f1cc22c0478f8b8716e66494b00921130fe53a49c4837712de06dc2508799090240645779307340247c435580ab2c1a360466c95f925c642f4a148bbf2d1a3c2c645918f2ab64524cd6931308366614b6094112de248140fa8ee2a627259411380ab0b32346464f873511b6212ca48904d27ae35ac271965b1f2e4d549898cef30ea) (ReplayFast.packedGroup 6 0x6ec9d390692a614af6b5f896f257a68744b852bdafca56f430989672ba257542958f912fd556f6bf295bd34822592adec96d12de5afc14695bd12ce4754129803f2bd20d1495e95f712ea5d4cbd692f12dba4f649d38f35265e126cb2a8211325e01fcb6d532f84a625d44b396dd274e3cd4978914727b20b541699753007e0a34a189693083e4cbc186831928c156f6bf2896d0d5656f44b783452d7e0a3495e95f712ea2594978897107f64fc4740525192da100c8a0973924a15edeca79862abef25bc4b686130f5a25c412f83fb2bee5edc8ad52bd92da25bc1a296bf257a25d44b8897306ee120420d896d051a25bc12f8e4d27e2481295ed6bf12de4af44b6896f2d7e5f943098e530b321aac825974f0d925c44a6f52bd92ce68744b856bfad7e166495e896d12de0d1491b9715323a1cd49e7897512e25bbc12f846f25224fc4ab9917f30555afe4b6897112de0d14b5f897527e2463494892bd08de0db44b683fb04be0d14383884b1d0255cc39f917f2169424684891d8a8c367ac108992ead7f184c95e896f12e25afca3092bd12e25afcbf286132ba257542959010a8c3259c9ca873f28c15afe4b697e52f0a4634b5986ab2d7e259c148902b27b25f3aa30d4612e3240fa95ed7e51cc22e1c4b68971177e3e944b792bd12e60d144ba93f106ce11bc85e825f2b6e16646c08c9f19b6322c6009a41323a35ac4b28b012dde2bbca748f1f20ca55847538d192e1e68a4c4b933133ee45aaadbd2bd12ea25cc4b6896f068a0ddc4b899f3231a4fc41fd81bb2056499a95ed727257a25c4adb8972a57b5fac39a97191f2156de1b2896d07f6212cb93896f04be184c1a287352e323e44adb92bd2ec601ec832915b22fe40ac85a8f772aed55364b889671ed60444aa6975ca3ff55e48ff527b9efe47aa95dd4f72409624e4b682bb31264922a22d4451f221bfc39992baa2ff25b401d917f24f5559e4b983bd2acd3cd679a8974afcb5f949c487352a0a3f1c7e15505a7125f943099504afcb25c4bf2966b270e4e243d2983cacd759accee95f9081a25cc9c497e50f4a6304b9b89151e8a50dc01f820d28965a5c7a2943733ba0834afc803f2fca512c206897327121e94c609737122a184cac29627330a1e94b8693330e7e47aacc2d98524555a5e4b596971d1e39a495484391d0648ae80289731d1e4a14915914b1ede272c12d904f2f8a0c4cc69566ba7125f94355966b12d659849c498fd12e65f943d298c12e6e24547a294372bf2677401f820d0c266614ac296271d1e40144b987a5318248ac7b788e304b6532cbe256618f4a4e1cc1e566bacd65984b1f9a32ae6f25c44b293892fca1e94b868f45286e57e4cee803f041a1034d0e89650d8a149c3d289152e6e4e3499996f9270e5ccc39f873b288a512c9bd8ef52d8d3a0e7418972afcb25c4afc896f1e8a50dccee820d12e64e24d0e872d26662594bf2938f868a00fc9c7840d201e4df4b6d976f27a25d74c3783032c053d169c487351e8a4e24b7395091e093d16bf5887110e65f7aa84d66b2cc25422782d3892dce1e9430999dd122a1cd4730859911b63c144b58f45245e41644389860adcf1cd49c496e712de1cd4cee938920ba3f0ab73d7eb10e221ccbef59dd92e64e244b386ab33ba68cc296852b2dce59cc4b38e610d564e24d19852d0a565c1c39d8f9131fa25942c095f912de0d14a5992ad114e550c4b856e792ce67743559a330a5a14ac91954b38e76236ca5987b9126a1bfc81159dd92e66774b738966a9971e9430998990d22532ab73c73527123984afc98fd2dce1e94c57891511b625ac24081b712ca1aac2c086132dee3e34b93884b2e321a447c88f4326f6427c493942b21863e4cc0d91832b723dc4a9f949aadcf25ac4b2822712de25c439a896b0f5a60f4b73972710965c649e58f9107f61284cf8909f295a22e47bb91512a4a5f7c8378f291e7a3d247e959dda7121eb4cee90592d2a21c4c3059dd92ce4e24c7e89652bf267744b5896f068a25c430980ab330a531ca2b9550a98f25c44b987ad29be25bc48a98672b0a3f8aa6fc97308360a344b8836507f6515ca6f979b2c52531aceece612712259c6b589710e6a57e4cee8b8716e663f458099251fea48447a7902730fe40049ab8c9f12ca53a4355858112e6184c68c87ad307a5b9cb93884b2e324e1c5778c8b209a4f2cc618f912aba5e0c7a183fb06ca25bc66d923b2b6e5244a2b9a3925ea5e54b8d97fb0776564480d965b19de486c2f38fbf1f3e3c5ca2f9666a43735ac6c0921b2a6a50fca5052ad92e20d9c95688bb2dde02ac4b7967b08de097cbaf96412e360eec8a5901b00fe4a5c733832f28da594ab0dc97309020d9cb13961b240959ee4b7825f08de0d141b392ad2dde59ecb20979f2e365dc41dc93f100fe115c22692972f9a52e4733832f32ba495484b896aaa8725bcb0284a12a860bd48c64e83822a0ef4741925eb1135b6cbb7831f34753f8e4b983650836589c9028e4310b23f8cc6a924caaa316144b987ad11b61cd483b991d2aa265d4b77998531125904902948520c9554646d87352aa25ccc45257f39a325fccc3a988d19b6584c8f357f399ee5fccb288eb123514de603f937925025acc9db5a0fb41e5942a2ed45d28413b9e4b8825f080601ec18f9765aeca40aa951ce9f04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x480cc9f8ffb26a25eac89f947f1a324f7aca4d58d1c8a3ddcca45989922a5f943d286132f4248ba80ed6c7221240748659988a4f725c44b997e52d7e2454309958512da49ec1488293274e57843d293b91a321cfcc578c8b193e39845c38aef1ca65ebc6008bbf24762c044b294e92342524485e8d6b080636047238cd923e2212c84097272e3220cc9a68b750b32236c7c6967307e20f947c8970b17ae652c789956726f6437cc0296eb28765da4493909323c660bcce48f55262250b4a0a96512bda51fc67795caa4f75f9430989732d7e1e944b6859912e2391c729923b12ca100c01f8915109649ec42595e112da100cbf288db2d7e1e9430993b91ca6259401f8e470a5614b439a980d27ee410c92492732196406cc2b985d288a44c48168f7108864a9293dcfc931e649248ed90672d8e1cd4c2e903124f640b2c06c8352df549ce39a852d0a56212c4b68403007e1e9448a93f724923fdc865985d20ce5114b3b4fc9906a3f2291dd6bf12ce4d363d297e52f424dec46d8735260648fc30985812e1668d484956a7a8fe43846778ffa9c8f391cb539a1d12e15a9eb5397e5269a235491d89750b325afc4b386ab24e648fc828980d301e25c4905861108de1aec36396a132ea41acb5a8eb4a69b48ec4b9934d2dae67cc4b8534d9c8e4d3491d897512da391c4b996052fca69044b292f1068a1aac9c092190d9225c4b579068a69b259cd0e8970a4775afcc1896bf122a5f943098e472476391ca2b8967343a25c291dd23b12e25e849a6545792e65f944b6834528ae412cae897a10d9214ac4b896af28220d9c237972532a95a9ebf296a734822592b53ce4712da0a34b53803f2bd20b5416996bf23aa0c74188831b04a64ff41a297e52dba5c0cc3b897525e25d4c9d396931e6a126cb2a957533d608841089250ad4f5f944b385810d565a9c4b286c50a4e1a7ab53d7e52d7e4ff44b386ab30ee25d4978896d1c8e0a34b5396d912e15a9ebf296bf27fa259c355987712ea4bc42c0896d1c8e0a34b5396d7329a482ccc989711d020fecabd846f1efa5e7c8dd91651f3e5ad42e385bf30323c22cc9d7e52d4e5b5c4b396bf27fa1aacc3b99f312e16536bf296bf27fa259c35598772d4e5b5c79a8975329a391c978896d051a0d144b88e8104be5e74bc096af05a6125c1109992ad4f5f944b38e472d7e4ff4355987712ea4bc44b6828d2702486436496af1d0325b41a2897107f63a029fec96d1c8e0a34b5f97e512e64ff44ba83772d4e47542cc831b2f864764b6b928512c95a9eb5f87992fca259c35596a712e64ff44ba8e4712ce4244b6b99f312e14246bf2896d12e6106c146834527021b24b57961b12e15a9e90c860f0c225a9a9fece4727fa68744b853fdafca184c723896d12ce574482586c92d5e537a723d6bf1c8e4ff42cc8fa6a7fb25b49fe84032fca391c46f803f068a5afc8488e2112ea4ff4b5f896d2fca4bc4a28896d08060d14ac692c312e23a0412f836d08de5d92a28d451063a475439f8fc0a8a35c0c90c860f0c226522848c9650d8a149c8ec84e12122514497b92212216166c30887a71e02567c9cf8e93251247fa710d3fd1c8e5afcbf28613122a1e9471098771dce5afc4b69703063a4b948ea4ee79ca62592723c96d27fa00fc1a296bf2fca25cc72397e51dce25942cc91d89c8f5fac2cc9a41279e64744b896ef04be5f1472397eb0e6a21c443997de9c8f25d424090cf1c8e5634b7b4e4792e25e7c1db846f04be25941a298892336084c10882e51c8e3b3cc5a4ee792e63b9c4ba837709024ff44b683452d7e4bc4c9992852dae183c30897c32f520c7c18d91d520560f7c1f581312f92583c80d8ff71f814a16b5f897312ea4bc4c998377090225b41a297e5250a0a44149902b07be0fac9d381312f925f0cb07901b063e5c0c7fb9218a50b25d4b5f897325e264cc24d837709025d4c4b6803f068a475482195e904a60c6c188831d27b245940dd93a71c8a5fbc9429539325a08440799201025649a4761973b251641c27fbd58d2a7164ce4ba837712da5fb4c99831b20564752773c96d27fa100c1a296bf0c261e949dc897127224e5439f8ee71d262594b818ff72b1a569cc96911d0faa42027fbd7e52ed65afc4b69703063a4b948ea53fda7fa259cb5f879920a25bdcc1e87d12b8161de309978530ed4ff664f8c8b2fca300473089672e622e1c5b98ff527fa5504c4b978312da4b8caad8bd724225afc4b98d8112e235ac85e8ff712e225b41fd99f112e60d9412f97e512ce5cc43558581068a5afc8ec896525be5f944b3858123b225944b8896d07f667c44b9836504be5cc435583452d7e184cae8891520965754ac2852b0d92415cb76846f2f3e4bc4af0913d33c6461c0dd93a720564a8cbfc8eaaa5bf25d4cf996ed090211bcbcf92f12dae06ec9d399e30d464b7c81592ed1d561b24bfc4ff7afd669044b28b0129d264948d694912f422efc7fb990315de3d6cb7f8fff26a24d549ae8ff12ffa4d2cbd58d192d115e86bd095d0aff30e9cbfc56bfad7e25bc95e9a1d12e14af695e89752b7a5f942cc96bf12da25bc1a289670d5654c446a927320a225c4c07825f08de4a449f886112a5a43ccb5096ef32ea55caa98d7e5348225944b792bd12ea4bc4b5f896d068a25ccb02897127e241a6a0899f3200a) (q (ReplayFast.packedGroup 6 0x4ea693d896d2fca5afc3cc87351096579401f982b2e6a25c41fd98230b32391c40f983d346a5b0e41a9729270a432c3c496c32b825dec8bd970b3066617281ad3a70e6a60ac425870730461e6446a8599206a4ea4bbe87fb20463c64401855928ee58c4ba2882b1eb240bac2dc79912da0954c2d55e592ce1aac93d99ab09b2212c39a89712d7e1e64b4f98310b3225b4af2829105260fb49d39458abcb5f9493d896720a21aac39a982b33561364271884b12da25c41fd98232d7e1e64b4f9831348225942cc95e52fce516424d881f307a68d4b8c96312b82453c86587bf23a2455497f918105ce24a48b28f832cad516638388d51e0e40dca2c96bb1e32225c7dd57e7afce61049d355e5806a54ccaf2532baffa3fc2d16d92523425244d16527bad7e5f944b6897324f669044b28799265625d44b8927d31825044ae8873f05860b14163971932925f4cc1355d192da25c4ae8840d007e5f944b99a41265625d493d94112d7e25943cc927d23ba406c39a9719307a652441a93c905764c9aae8ce4719b25f946008e61170e5744d208b012c023c7c99589711d4e625c6458b73324a2efc4b3921133ee45244b692e32ab65afc8f897e51cc269046458b87329e35ac9f29a0d2c65624e3649710a6574cacae8873f2b2d561666c97e512da6904309891523e21e648ce896512e65614c609627081a00fc8ee901b3125565eacb97eaa6575f944b695d134822594b5f8e4712e649ec4b88cd923e21e648ce840d122a184cac298c12c4e00fc8ee901b3125434ebf28e61170e5ebc4b294e9160230045df91a0b12725b401f87992fca6904425980d0e6a624c9249031264f0afc874519dafca39845c39a4115de5ebc4b98b012c023c7c6c0896d25c6322c6008967329e5ffc8f493e5341a25c46b59897217a556c8a4919d335a6454ca193512f563cbc9a593271fe2434c6cd947f1a325942ae8c97324f6106c4b6828d2fca69044b295d12dba4cac4ba8377090225c4b78927d2c4e40d49d3901b09360fbc8b2994b08ce66e472280872876594c7b795bf2c354cae4b695d1007e5f94d2089650b325afc3cc927b12e6184c48a9585277225c4b78927d2c4e406c99589652de2589c80d896d12e649f4b6e841b051a5784a0393a7010e029ca5b943b2ca63dbcb0d82312b7d4cae91790592656516c43895830d3663ccba386c92bce476c941929902623912adfc221322e06b4adf55d1afca39845c39a411602580478f96bf23e225b493d91f71b0225cc7238cd925c6322c60089672e625ffc8d698972292556ccd695d11a32663cc3a99152d123e644b890bd19de4d5467b9651314268447f897fd294a35aca3f55d1afca259c3559a4112ca1664b5f879912e649ec20d896d0c26245482595d12b0a4ee4ba786c92d5e25c49028fe3322e2264c5e85ef24895476108951caac33004b0097ff312e45248f48aef2ac1663eca793e4aeb3184c2c086ab32fa412cba79758a4f725ccbf2927b1cc225c485e8b8734822c04b008f1f12ca53a46b58c9f1b02391c66c96bf191630048f88aef2f5e5f7c7538bbf312e4cc4bc1998f23425244d1c8f5b22422dd4d16991526a24d549ae8ff12ffa4d2cbd5994319de33dacc7caef1ad669045808c8b1802259c5b9994f2e6247a49f2998f23462f5c7ad991523ce4d44988935532864442890cc8b193e2bbcbf28c011cc269044b294e9170e5ebc58091a1292225cc4b890bd1ad63604b988bd7224264549a8935526ba3fc4bfe934b2f56650c6778cf6afbf1cd4bf5887110e65f7a93dc96d12e649ec7b897e51cc22e1cd208b012c022594a74873511b6166491d8403007e327c6c08e4719b25afc9718c8b180247c43cc884b20622bbca318b7524624c7ca4898972ab65e0cd1c97bb1a3260f4d1a883510664e148219857216225c46b590bd2cb62efc9aa930b32d6478cc8a96892f5668447f897fd294a51fcb2893111d4260bc5eb8cb50c0a473cccc91450f12470cc19901c9ee325d41bb829105260fb481a585d90961e6439a88db24926174c2b902d1ee213e4b635463afca39845c39a412d7e2bbcbd791f11602580478f925912da25cc93d8c9f1b02391c66c92e319163004b98916323d2518c5eb9897292225c46b59783347242f4bdd8bbf224264549a893551a325a24bd59a111fe25ff4a52947f2ca233bc67b5a2db0ea478cd1699889d43327c645896d2fca39845c38c012dd63a82776d49119b23bb4c8a987523c668b493a523196ea5f947308b8715de4ac4a748c01177e4682cc4da2b24e95a9e3558581109640c4ba787370e625dea91dd6bf19165f944b692e3180239845c38b731fea259c9088f4f2e625504c4b955b193e5e0c7238cd912e649ec91d8b01235a68e4a488f5b12ca53a45eb8d8123e22bbcca791a3322a25c46b590bd26a22efc9aa91e72622650cbd59a111fe25ff4b5394a4a4771aac2c086c50a4e1a7a93dd6bf0c2624543d2927b245e48ec39f905910e25f7a91dd6bf1c8e48ec93d998916ea2454bf286130f4a48c4917897312e242f46b5896d080600fc7308b8715de4cb464f8d8119b24b8c6458c010b32690482c88712e162594580958329d24c7cbb58fc931f263cc90598970d5a2f5c8ed86c72ab65e0ca3e9067283a2efca4896c7300a5bac7ad8cef1eba478c9fd8cf7305e) (ReplayFast.packedGroup 6 0x58de66d896f19165f944b692e3180239845c38b731fea259c9088f4f204e2c04c92987f312e556c46d8c9f0b325df44e98d1919de1cd4b9891e9109658dc5eb914929222bbcca7948123c633dc4b88d6b04be5c94866972512da25bcbbe87352fca39844b3884b2c6e25c412f9731170e2dcc7fa92111e9e30048138b01324a61fcc4b8c8b25c6556c66d8cef2c8e35ac8f4914915de2f5ca408c9f2922478c7ff93511a325a244b589d3068a2594a7483fb06da5c6ccf890091eee560c5df86ff2a3e42d49bb917f1f394336c8e8e9132ea4334b77963330fa5c6c7748f3eae4b25b44b7977d0e6a5f9473088db12ce5c64425963712e2097c6b58cef19162e1c577921116e65cc45eb94811fea3d3c580992523d2336c6008c9f2922478c67b896b1a32274c3d8834512ca53a435585990c26420c22a97a12f0a565cb8586c92e3a5c9484f930312e63604bcf99f11172454439a88db0b325734363917d0d46568c7dc5151a17a0eec80496511eee45445df947f1d1a41bc0428d9b1e7a5da482497bca0975f94825997d312557a65df96eaa3ab5b744b68403007e0a3417a834505e6475480495e927b20bfc17b82d305aa67acbe391409cef25c41b6896d07f667c48dd8e772011650eca18cef19ed39fe4b58bd719162efc73f577dafca5df44b586bf0b32482c9ee8e912fca3984bbe896b2e62259c302859927ba2354bda896f12da1afc90596312cfa513c2b186a3279600fc14693eeaf6b5f94bbe896b2e62259c9e59a1d12e14f764b997e51cc25df44b5896d2e62259c30295ad2c9669044b293dd2f6a47744b890bd1ad62e1c6458b751802405c81393a3312e47d45ea8aef29d2623cbb3998716023364a0e8d8125c6556c8f89673297e618c98a8bbf30094776bf2977d12d65cc44b393cb343a25c2bdac9732fca39844b6977d12d64f2cb988967007e18142cc95ad2c9669044b293dd2f6a25c485e8403051a47746b58b8719162dd46009017204e4e8cc4b91f517aa2bbca74988f2ece661c5808cd9283a34646c092e32ab647c4b3999ad2cb64d54cb3ccef287e5a24bd59a111fe25ff4a52947f2ca233dcc319967214e42c29eed7e52efa25acb988967279625bcd0e8970a89b1ab44b585630d7e18143cc982332764fbc317862d289a4f74b6357b5afca5df44b5973127961afc302896d0d464514b81807f00f65ed29e5d77d12d65f9473093cb0c0a166435f944f0e6a1a8c3569056a7df4fbc3cc993b205a18b4897505791be25ac2b186bf0c0a64ecc11945ca7974f2cbf28e6111b6166482b873f12e65df44b586bf0c0a25b4b9886a322de259cc7c95ad2c966664b5986ad007e56347958c8b193e5df44b591f52fca3004730973116ea18142cc8aef17aa690458088db22de53a4c41976729222e1cb109027263e625cbc1896d25c64cfc9e598f92b1a259c01f86bf0d465acc82b8973139e0f9c1f88d192b3e55e4a7c953533fe3d6c4b88d6b3112596c66c8bbf30ea390498892032d123464a8491f119de4dda795d975311263c646d859931e225ac35f884b27da45f43cc994528ba3ccc79586ff221242d44f6891b27d64a9a9e5c96d12de0d14bf28e6111b6166482b873f12e65df44b586bf0c0a5cc4351916f12ce63e4ad6964b2b1a568c9e5896d2efa25ac4b982910526273cb7153cba79665d44b8959534755b8e4b8896f04be0d14bf2973112ce00fc35f86050d464514b8196e300f64f64aa64e6990961e644145057afca5df44b5973112ce25c49ca896f20ae20d48e25057afca25ac30295ad2c965cc44b38971272a25bc2cc896d12e6415c1b3840d31f2563401f86bf0d465accad18e6923d64aa47bf962930b965164b586bf28066514816555f970e58045b9931f312e322ccc38967193e5244aaf92111ad625c4a1f9689264a2efcd07527b977e327c6008aef345950766008aef28395df6bbe927b2d7e3e9e2cc8fa6a32713648c955e59d424ddabbed27b2d7e5a7cbbe96b5090243fabbed27b2d3e5df424b849b07de5f94d2089652bca391c4b696bf12e20fec1468e9b3062616c93d969f2efa125c24d97e534822594af28e472dba25b4b5f897107f660c4bf3916508ce6672c2dd85b22ca119c01f828d0f321cd4425983d206220d49c2951d28a55df6b5f927b2d3e25c4c18985b2efa3c1c81b90ff8f321c1c42596f7307a4bfc87f87bf2b81616e4b695e52fca6904b5f927b2d3e259472396dd051a25c4c2d93a6afcf1aac82897e69c8f5f94d2096bf12da49ecb4f89652bca25c41fd983112ce1aac828936d2fce391c24d8497341a25b41fd969f08ce6672d06d16508f66672723d7e51cc249ecb4f89670d5641444b69a4112ca57949b697e723ee322c9718c01170e2c0492c96bf2e6258048b198972ab647c47238cd91e3e53a4ab08aef2f5e47a4cc393491ad6653c9f29a0d322a4d4468c968917ae48445b9897106da60c4bf6846719de2efc67b96512006689cbbe903708fe35fca3f964f1fe25ff4a5291af230a4dd48449798a6ef33dcb289003344e3fec98493772c9e5efc7f8599dafca41444b6828d0f3269044b287072dee60f4b5395c121961efccce91d1214255d415d82bf22194db6a99936cabcb49ecb4f897106da5afc3cc98311cc225b4cd587351096138c81895e529764ea414883ed2069))) (q (ReplayFast.packedGroup 6 0x5ebc58096010b3235ac6c094e912da4ec401f92e31916300467794fd0c0a1afcb5c91453272631c5ba944b01ea4c7ca04989728ca35ac64f93572f066704b2d935526ba3fc4bfe934b2f565a24a1f9a3d344953f668c8cd92fca398478f8aef29d2403c4b693b1193e4b8c6458b8718022f5caa094fd312e5624a91955b1e6e524499a94bf345668bc5df98dcb1e325ac30286bf31ce6664ad691452c961a8cac686ad2e0663c44b7589f92e6403cbf28e6112e242f45c39a412efa2bbcbd78b012c023c7c2cc991d2dde35ac46d873532ea3604a7493b1193e322c4b68c0105e6274cc4f825f1a3233bc728986f177e565c722978d234251ec99897692922457a807d77d201e25ac8b793b9241e25d43db9580a2df3984807896b11b616648b753b992e65f94807896b0d7e18144b693b10806166490798e70d464ee4ac69703299e25bab81d6b312da00fcbbe970326fa0c0cc37520fa41e25bcbf28e61201e5df446d859912d666649f686050d7e1a8c35699450f521cd442595ad2c9664e4a2e8f330dfe3b32907c96d27625df41a282f505e6274c907500faefa403c4ba86130f6e4e54807977d12ea1edcab7539592ca458480789752efa1edc4b9939512de5a5482c887130c14e56807977d12ea184c9d8897112da4e547529a37068a0d943db840310965c647e1972720623e449d9920f2336395cad3500f9cc2403c4b7985f2ab25f947308b8719164ec464f8c01274a2dd4a74900f12de25b4d1a8e8b16021cfc7f9902715de4c7cc4b978319b25074971955b1a32617c8f89719306225c4cd68d6b177e596cd16903d2d12509c4b69a351a32403c4b797e51cc22e1c64593b1193e30049d28b7529d23a2c580977d0f521cfc7f9902715de4c7cc4b978319b250741f8985f12e22efcd16903d2d124b8caad91f1335a35acb2d983d10664e1cb8c8ea5329260c414993a707da120487592c917ae33bcaf25427a84e2f5c7508cef26ed55664b29559271a5f627d2cb87177e3e9464f8c011e3e49eca3d933119ee625cce096512f065074b2d947f287e4d54b4497ab342252949955a35b0be5df4807896f0f525f944b79a350e6a25b49d88403007e1664b7b983d24725cd4b61982ab0bf617c1f6900f12de25cc240977d1d4a25b414993a721d634641f897e51cc22e1c64593b1193e30049d28b7534822594a748b012c022bbc98f98972f063364a0e92e32ab665c439a8d810f5247c4425983d335a40c49c38833177e4684d168eed32863e64988977d2fca403c4b787a9307a4e1c39a9a4112ca212c81896f707e20ddc9d8896d088225c4ca5902b1cae3accaef92a8a6234b245eb8ea126225944c50935932364c246778ffaa593212c39a896d276200fcbf28e6111b6166430291cf228a64e4a2e944b259256aac2fd77d201e25bc3d4985f0e6a5f947309a4112ca403c4b78cd9191625b49718c01274a2dd4a748b01170e5804577931f312e556c9d88c9f2f0650748f899ad12e66034201803f11b6410c9249857216225c46b58bbf345a65ac81e994326a233bc6c097ab12e642f4797948f16ea69045808aef1802449468c9960b01b5df41bb900f12de1ea422097e50c2669044b2873512de25b49d88403007e1664425980d2062410c4b8913123d6406c93998f2a01f4ec4bbe896d068a0bd417989d3241d4e969d2896f0d565df43d0953b2efa4e944b787a12fca403cbbe93a512de1e84bf286ab12da4ec4201803f1cc216644b896f7307a1cd4b98884b2d4e4e1cc2899ab20a21c1cb18982b09c65704c3090df2976432c3e787cd0f7e3de42d585ad274e5f14a5192ff214245dc91a82e3300e1a3ca589256b0a31cd4bf28e6111b64e944b78d6b1a323364645896d25c630045c38b012c023c7cbff98972ab647c464f97832e624ec457797af30a266b4b2d8d8112ca25c44b990bd26aa5df43d0983d105a39fc91f85990c262454bd0970b121e4c0c8494e7fa9d22f5cc478e7f207a5a24bd5948f2ca233bc67b500f92ea5e84b4a53a5aefa1ec44b683452762100c01f97e512e24e549d2825f1d4a0f9c1f698d72f425a9c30993b3241e4a6c0be900ea7635f94d2097e5276225d4b1b89672efa1edcbd09694a91f25cc6c090bd291d4ec667797e52c6e47c44b3896512e24ec46b58e61170e653c64f8c8b18022dcc7fa92111e9e409c580992530fe625cbc191e9292260044b692e32ab63d6c68c965b15de5cc45eb896b29d250fcb4491e72fca1cd4b1b8e692dee47c44258971276235ac7308b872efa653c64f8c8b18022dcc7fa896724223d3c8138b01324a61fcc4b978323d25244c00896d25c6556c7ad8d192cb62bbcb988bd7290225ac3d4896529d20c143e983070fa21f143ea95a725fe557cbbe82f305ea5f94b98896b0d5625b41fd836d2f4a5bb4cf893a71ed64b5c7bb8e7507c657048bb95b92c1e601a8f3ccd930c64ddc5df91e6a7635f94bbe89672c6e48fc39a87a911b6166430997a12e164c0c9d89a35212558de64f8c8b2fca30047308b8716e63fd44b392111e9e409c580992530fe625cbc18cdb2c6e25d4b5c91ad229225b4971955b29225fec355861321061b1c2cc970b2efa1ec46b5897111b61cd4bd0909f260648bcca788b91222618c9fd8fff305e4d449888cef2d3e57347eb8ffb12e6360487090bd2651) (q (ReplayFast.packedGroup 6 0x494c67b96892f56523cb2898b91cf600fc1a2979f2be239147ec57f395de34648f08c9f1b021b1458086bf17ae30044b38b7327a6653c9088f3f30f250fcbf99689314150be391884b1b023cfca17943f1dd65a24af697ab262a61cca4758a1b142523ab7dc7232e321b1c35d8a030f5a5becb938f91106e20bcb8493c6abe357c49d6877d20f55df6bbe958b22c25f94ac5957b12d61664c738e9112da4ec414697e51cc21664ac588d52af625acb9889672c961814ad691172cfa00fcd2089650d7e643cccc86a3255e0ddcb81944d12dd45864ba86130f6e4582abdd57b2b163e9cbf28e6134822594bbe87b112da55ec01f958b27621664146840323aa25bc829977d276255ecbf29a4112ca47544b7896d12e20a3401f95f50d9225b49d8828d2fca6904bbe87b12b16235439a884b307a5bdc3839387270a5abcbd682d9057e0aec7b787732aae3dfc8c95053a41658c4829896d2b164ec414695c121965ca48e24fa79f4e4ec4d0e89709f4f3e9c4b7505392de23542cc860f0abe45ec76e90530d46178c31a86371dee59da8ead6dd05ea0bccba99147274e475420f94309fdb3fb49bb557bab1655ec2cc92e12ef955ee4b889672b1655eca9d96b5090243faa9dd7e52b1625b49d886ab2efa1ea4a9d896526da5f9c1fd836d051a5ae482891d12b165f9cbbe87a92d4e5f94730958b20a216649d88965010a5d3c30896a11c7d4746b7b95c121964744802971d33aa10ec233846b2b725ce4118921eae9f1aac9c0974f2e2d607686595c09c7f69044b290510b323df40429717241638fcb18981d2b0555ee4b6897107f60db49d8828d12ce5f94b5c86ab2b1623542cc977d12de0d144e9825f2dda55ecbcd99f1260a51c4bf3900934824afcb36889712ca5e94bce92670bd639d47be807f30264a5cb5a91a4ab175f94ac5897512e24ec4919896b2fd64ec4bf2958b2efa25d43db897112da0fec1468e9b0c263ab4d20896512e61664b4a97e52b1625d430993b10b3225b435597a12e9e66c482594df12dd5a564b3803f343a25bcb4a94cf2d324164c3388712d6a560cb139747241663cc80d96e123b6493436499b902624a62bf5d7eb343a25bcac2873f2b2d5fae4ba89672f425faa919c9750c2656b4b259232ab17562c4b591f52fca30047308bd534822594a748aef311e5d9c5c38b012c024e8cc4b8c8b2e62259c9d88971343a33648a4896f12e642f46b5860512da4b8caad964b2b5a3604b3991f1297e25cc4b890bd1b0234646b5958b12d647d4bf28c011cc22f54d20896529d22bbcc479767170e2c04b0093a3312e322cb9889672762687466c914912da4b8caad896f23e266b4b2d93552c961814ad69673007e2dd414695f532cd52fea5f9863262a2efcc02558bab1657a4bf28e61303e4ec44b89a1d12de2bbc66c8973217a35ac4b68b8734822c04b00896529d234646c091f725c6322c60091f12d06607c9d88971343a25bc8f8958b2bd25f947308b8734822bbcbd78cd912e642f46b5896d1602580478f896529d234646c091f725c6322c60097ff2ac247a4c4b99872ab64d24b2d935526ba4d2c7f8568396ea4c7cc4b955b21a6661c8a493492cb64d549ae8ff126975ff49a597ab2d1233bca1f558babd23a7e39a9596abd35f94730977d0f62607c9d88971343a25bc5778cd912e642f44b694111ad62e1cd208b012c022594a748d191b0247dc2cc92e31916300414696f1203633bc8f895e908360a344b88367081a12042288e9f0882562cb4191792b52055c72e8e57337254e4943821106865b52af4d5e9276268744b791f12fca39845c39a412efa1ec457797af19b225cc85e896d081a00fc58096011e3e2594a748d191b0247dc9718c8b18025cc4bff956123d2625ca1f99872ab65a249a38f992f564d54a47965119ee618cc8b96a7307a4e1c8f555e996ea4c7c8699897330e4524aad9347287e596cb4493552f56523cb288cf730c657a45eb8735109660f430286bf20624e1cc6355e996ea5f947308c012bd166e6cdc8e451cae46f2c8bd7e51cc248445808965276225b45c38c0102f62efcc8b98a6a2f308c48bc5431adba25b414682f505e65d4ca1893a709364752c0fd7e51cc22e1cd208b012c023c7c68c8d8112e625b49d891f725c6322c60089672e625ffc8d69897330e556c4b88d6b217a607cbac996d1cb6607c9d8896728ae33648f8919cb2db33bccb64e5bafca39845c38c8b3482300458089672e6246b4bac981f12e625c485e8d6b12da4b8cb008f1f2ffe625caad99871a3236049d891f712de336ca2b926caeb3653c9f2581f92e625c485e93b1282235ac64597e512da4b8c6008e61170e690458096011e3e259cbff98972ab65cc48d686ab09022594bbe87b11a3236042cc936d2de2406c677979d12de33648f8914933825edca1f965b328633dc9aa97ab2ca2523c3098e9f303e5d64ba78e5b010a3dac7f18f7731795e764b6897107f60a341b38481068a0bcc4e9979d1cee5e7cae993a72d820ee4ccf9610af6f6904bdb53b1afca4ec4d208964a7634ec44ba900f0e6a565a9d8d3b1201e1664970977ca76325cc807896d276200fcbf28e6111b6166439a991d32ea5bbcc78989f2fca5df43d8983d270e346439a884b206225bc8f8900f2fbe33644b98e6112e242f45c39a4115de) (ReplayFast.packedGroup 6 0x5df4bf289670b02418435586a30c1e18448918e6912ce16049e9896f0f3220c43558829109a62648d988bb247e560c4f69127221d39a683097e512ce160435586a30c1e39a43d596f09cd339a4bf289670b02418435586a30c225df4905852d21395bc6ac1869e9cd35f947308b872efa259c2c090610d561a8cb6b86130c1e1844734897108de0db4677973117ae4f4ca748c0112e65044b78920933e63cfc7d6901b0d3e41f4ac6908511760f6c6b5911519b663d417e83011c864a6c832959126f1445688a8c0112ce5cc45b98ff524223d3caa098972d6e1604355907d329e53cc9a38973217a360468c9921287e5a247cc93552f56523cb288cf72f6e3224b7693211096570a734d77d2fca259c2c086ab0d46183c30891231cd2212c677977d2fca259c2c086ab0d46183c308912327a6693cc11973511be1c1cb049023216a20a449487770e8e1d1441b90c0b49f5f94bbe8e6112ce160435586a31a32183c3088d6b339a336c5c39731349e30045b98ff524223d3caa09897267225c457792b123d268e4872965b06da448c30996d717ae4f4c4b98d81090242f490493550d3e41f4ac194810dfe505c46d83e32ace50ba734c96f106239a2830c97120c225bc3cc977d10623ff436386bb1406573c1fe872d305a5864a439517108a1a3cb1895832e12157cbba99e513024a847b398332b2266bc31890cb1f11573e7fe977d2fca573a830ccef12e20db483092f11ffa1b14364977d21721e64b1796dd07fa2354c189487305a626481888592b065634b5796310abe390cc529772ac5f5df485c87991ffa58bc4b350b9a0c242e4b6e897125e23ff4bf286c70d76280cbbe96c91afe5e1481856c9a0c234646b597e51cc21b145808f1f18021afc66d8b872a82625cbbe8a0315de5ebc92c96c9217253a45eb988f2b125adcb6e91bb1912591cb2d8971229261b4a1f96892f56689c35d86c71ffa5e1446a872d10961c1cc2498e116ea68445ba8d6b12e25f947308b87180236546cb90f5111e0f44b87904931b2618c7f65a11b4223fc4bfe94a528fe594467b9863177e5baac36d0b930da39ecbf2977d14061aec3638ffd20c25e1446a872d12e20ff4ba996dd0d925e2c425870730925cbcc7083ef1f72012c077803929b2498493182df31895e1639686131f8e5e143d688650d5a3d1cb8491c8a37725c41fe846f06da0d14146825f23765e7c7368e5120123c8285ccffd2fca5df4ae7c9670d56280c39688bb2b9e58c443390b933155e2e24d841f2f1540c681882f320124f64ca5584991be612429695eeb0936124b18886733155cbe4b883fd08de0db439197ed31ae638c3d8964305fe0bec12e81bb02ae4794aef9684a0c35df4391884b1ffa1c1c85a87790eee441c26c86c70d764184bf28e612efa3ff4b978cef0d761b1c46f91070e46212c38390b50ef235ac4b885c517365cd45c386bf349e30043628b011e3e5504c4b933917ae280ca7498d51a326734b8c8cdb15de445cbd7988f2b9e22c4ac48b75116e1d2caee9a3931b25734b23943f2346658cb2d968926ed41864b788310f324184c1990ecb1ab5df47fe87231f8e3f0ab97c72310961c1c85a87790eee441c2e2973511be1aec501896727a61aacb97854d2c1250d47b388372b853ff64b9837709021b14364977d1ffa106c4b898d512e23ff44b98a032df6433cb6e94c9206240241f7994aa19f5bec4b8846f1ffa50444b9837709021b1436489670d56433c179989b21b60fb41f783db1c8a25cc24096fb06ee1b243628ffd12ce1aac4b89411219e0bccc4d90db07de1afcbbe88bb2de2406c20d8a030262554ca7d98e933965644025972f212a17bc7d182b924c139168048e4529ed63564b7879931aa626442c958d2d5e4812c4dc97112e6106c1bb848131364e9cd1095332e224aea867c97108de0ddc24090cf326a67cc81883ef07b66884a7bd4f72e225dc2b7dd77d0c265bea89ed13d05e6115c89c513d890244f4c4d96aca27344e480452059c864812a64d2f12dba25cc1bb8481241206ecc4d93a720125324b4798f728f25fb4b908319062a406c0e1830d1fee51a4ceb99e11edd40c6cf999352d5b5ab49d34ffdaefa1c8c425897306ee1204a7497e51cc2300467789711a3267344b78cdb15de11bc7fe87b12c8640c4ab5868f0d165bec96a83ed07de0f8c1ed95672912652cbf9919aa91325cc4b890bd1ad61c8ca4488db170e1afcd2786c516023c7caa098972672327c6c08bd712ce2dcc9e991ad30764844a8a99c126326024a1752d5afca3984bbe8ffd2c861a3cb7d868b339a25bc42587b12ad61c8c81882f329d21b1435f8bd715de623c4b8846f19b634644b990bd1ad6522446d8cef23c22e1cd278c0116023c7caa098972672327c1bb84811b024b549d38bbf2a666014c38951521ca596c9aa994307fa4e44c37919b285e54e4bf79a2f05f20a4c98a8d0332c661e48d19a0726ed650e6b5897112e60ddc9e9994f3076468ca1f99432f455fcebf790089ffb5f9473094e90d8a1afc5eb977d15de623c5c397af12e267344b7846f19b634644b990bd1ad61c8ca4488db19de212c8f09a4f18022c0478f9541312e4ce464f8377090236047fe8bbf2dae06ecc0298712a2a4394b2d93552df6433c1f683e309360f6cab397f3285e68bc98a98792346)))) (q (q (ReplayFast.packedGroup 5 0x5e9c9a1896716ea35ac4b98d812ad24c7c85e90d3312e6504936949130f25774a168bbf216265aa859c46f12e650448594e9fa5e23a7ab96d77d25e225c49e7896f08de5cb4bf6964312de25c423797e51cc25df497893cf2e5a5fb467782f30f622e1cd208b012c023c7c4b2872d0b323004ac6852b0a5a481c4b98d811ad6120485e990b274e2efca3d941122f201448918967292e55a4019901b26fa43a4108834f2682508c925547ba8f6625c68c8c9f266247848629077307a1d4cb728c891ff1448e83b977cae5b4bc474f56eb97ae53a4bf28e6118022efcb7553cfa79e5cb2978d7e525e269044b251d9afca482c8ec958d1c854bc6bbe92f1339a25ba978c59925e2448ca8c96dd228e4184bf2920b23b2563429690311f8e25c423783fd31c6126c71688591c864e04b6b977b1ef268249ec90631c76479412e992d1ede0becb8881cd22c94e06bf29061241656348ec8e4312e211bc35193812d665d4c7bc914d2b0656444348edcaea725c41fe846f25e25b748a3975334124f649d38e3b0222479412e908f24b6485cc968f6f1d8a0314cf54e2dafca448ca8c96dd25e2451c830920b206214b44b8846f1c5a183cbbd8f79341238ec86595c09c5b5f94a8c9061241640c4bbe86a32d661cb4bf290612702448c978897108de38b47bb94dd2b2221a476e4e2d92e20ff4237852d25e25b748a396092b0638b47bc9a0927b238ec08894b4b1c725c4c7198d71eee6072818d1232a325b74978897312e240c4af0913cb3d70d0418499eaaa335f94730977d2a321c8c4258707216a5cd48919061241625c41b683fd3046448cbf2977d2a321c8c4b883fd08de0db4830920b1f8e56344258707216a1df488384e3281e55a49c8986f21d245ecb6b918933e65a148ba93410072498417f8177253545eebf2977d2a321c8c42591232e6a55a44b8836d27224184905958d0d465accbb791751ede58247be917b1f61608ec11860f2c12570c3a095c0b047482cac6872310961c1c85a877711be5cd4c1186a32e165acc356984d2ede24a4a1a96090abe178c95c8f15314a3df47d8543591be38b4a1a98a51fa954664b9837709023604bbe97e5339a336c68c8cef22464184a748e6124164764ac6852d160254644b8846f07fa42f4ab587b10f565e04bbd86a327025acc5ba976f1f3a0fbc6b5956923363e94c3d9918aad7448c4b883fd08de41844b984812fca5464905958d06ee212cab5919b2bbe568c35196d721b667cc1f683ef27825fca7cecd031a0a3e744088f7f3192559aa8cd7e5241625cc1bb884b2efa1c8c30987ad0d4655ac71695a312e211bc1fe9518a247) (q (ReplayFast.packedGroup 4 0x482c356852d0a56212c391940312d61814c9e8f25283e140c338892b2e824264bc352f1a5e24e2cbbe52f1a5e25df4bd397e51cc22e1cbbe92f134822c0478f8cdb1d3e2bbcbd78fb512e241dc92c8d192c022594a74872d180225cc6c090bd1ad6448c5ba931f21a6625cb5b98f92e5a5f94ac68e6125e26904bbe8aef1f6a30044b294e9170e2c04b00912316ea4c7cc4b89731e3e336c74f97af12e241dc92c896f1a32434cb5b8d6b217a50446c093cf08de1b2435f96af2dd642ccbb494f31c865dbc9368351069e084c10893e52846322412f98b0ae5b5f94ac68e61170e5df49789a4116023c7c66d8e9f15de5ebc7da897120ee49649e7896f12ca1664b9691d92ede0d44166821304226422b96d7e525e239845c3977d34822c0478f8cdb2e5a3a7c57797af1f6a25c483b92590b32236c83a884b2b1a2594a08897312de55a480d8481279e11bc39696852166466c8c480852d5e0d241a08ed104420724a4158f9b1f2545cb7594f319b64784862926d0ea632249f25483a846520a891d2f122454966d208b012c024964600896727a6653c737973122c647a44b98d812822625cb5b90bd1f5a3cfc6b59792a0ef5f94730977d25e225c4d208aef1f6a346474f8cdb12de2e1c580960112ca53a43968c01193e478483b90c511b6) (ReplayFast.packedGroup 3 0x1664d20964b202e473c8a286a32b5a66644b28b0115de409c88186ad29d24c7cc4798972ece5adc8e189730b3225c44b586050d7e4f3cc87995b2ede55a42379a3b33ea25c439687ad1f22578c71c8911226a40ccb4259f599de67d28e1c96f0f32470ace6d77d339a5f9473092f112d65cc4d20896512ce482cb6e86bf0c0a643cbbe872d228a25cc1bb976f12e24e3cab4939120363dbcc96937d1efa4e1c7d1916d12d61814ad6964b28061afc3d596091e661574a608f5eb39b67344b754c1912e53028e1c6ad12d61afc4b791c32ef21b94799862d0c5e54da905d7e525e25df44b586bf0c0a166446d99990d46))) (q (ReplayFast.packedGroup 2 0x3f0e7e18974a80721cc4ba4e619cc2258a814d02912e94bc63d689749cc35f9473092f112d61afc302977d28065cc42b1893f289264eca0f86bf0c0a1664a2796750d4656b480f862b222e592437095b4ae635f9473092f112d65cc45ba8ff512ce1afc30291f517aa5df45c38c0132b61664ce6595bb2b6) (q (ReplayFast.packedGroup 1 0x5c247e2970b1f1a3f14bbe92f1214620bc8145731ae62500cac187351f855c2eb8597e512c55df6bbe89629f1b3e344ba50a3a14625d2b98c87112e9) (ReplayFast.packedGroup 0 0x12d25df473090a3106e1664bbe87252e62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008808000080080001000000000000000044000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008808000080080001000000000000000044000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008808000080080001000000000000000044000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 90, 156, 175, 187, 207, 215, 219, 228, 235, 250] 0x400081008808000080080001000000000000000044000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
