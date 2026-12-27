import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb6565234)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x139842)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13b66f4dc)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f82e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6d8623e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13065927a)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4f88f)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1358ba)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1448d8)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1dc39857) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d82a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbf57723a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4788b) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x10de14266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdc5b1360)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1322240c809)) (.fork (leaf 0x2022043c871) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8c5)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14a864))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf25dd256)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba56d236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13e675282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xca58d240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c5b8a7)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x109151) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x128820)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x149e8c516)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x1021e43a869) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfadee25c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc357f23c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12be50278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x20238440861)) (.fork (leaf 0x14224447889) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x110619430)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82502)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xde13c1780f)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd1d9c336)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x140850)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb255d2b8)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1478de)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf05d9256)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb8569236)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12263d272)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15a29416825)) (.fork (leaf 0x15626c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x124898)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1418d2)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x79072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x101147) (leaf 0xfedf63ea)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c4f89b)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11462126a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe3dc024e)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x148e8a512)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf85e925a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc157b2f4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x129e4c276)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac2684b)) (.fork (leaf 0x11018f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x134838)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdd5b3364)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x103e003fe)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x122894)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea19422825) (leaf 0x137e6827e)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14fe9828c)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d439865) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf45e1258)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbd5732e4)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x125e44274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xee1cc1b833)) (.fork (leaf 0x10f18d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af24a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3785f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x101dfc260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121812)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x116e2626c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe65c5388)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14c691520)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5702e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xfbdf03de)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc4d82302)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12de54278)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e440879)) (.fork (leaf 0x1a224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x107607262)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x123896)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb4561234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e635270)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1546a128e)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc31833) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12b826)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11b806)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12163b272)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x13623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10614b) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd65a5348)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xfe5f525e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc758730c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13165b27a)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2026a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148689510)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x110a1f)) (.fork (leaf 0xee1cc2b837) (leaf 0x160eba296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf75e725a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc05792f0)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128e4a276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbe15c27847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10e615266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19222424809)) (.fork (leaf 0x20220438861) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xcf597242)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13766727e)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13783e)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12c8a8)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x125643274)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b41882d)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12581a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x130830)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcb58f240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac568ab)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe5dc4250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10a16f) (leaf 0x14be9028a)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x1021e434859) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc3d802fe)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12ce52278)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf61cc35863)) (.fork (leaf 0x1a224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x110e1a432)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x106605262)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd2d9e33a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb355f2bc)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1388c0)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a824)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x15369f28e)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf15db256)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2444688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd85a9248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13de74282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc3583b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x109147) (leaf 0xff5f73ec)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f27c)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da394568a5)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x114e2226a)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c124e)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14968b514)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x106a0b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf95eb25a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11e88c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13c848)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x11718f) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144681286)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1318b2)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd159b244)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13866927e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb155b2b4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b62f26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe9dcc252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf21dc39857) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf55e3258)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11d80a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x126e46274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19e2444788b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d613266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14167b4f4)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18620c21803)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcd593242)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f84e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5b036)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10c145) (leaf 0xfcdf225c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11f88e)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023fc4087f)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12789e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x146685508)) (leaf 0x1181ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x132834)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd4da2246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e4da)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb5563234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11f637270)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xeddd4254)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1488e0)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 7 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61cc31853) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1398c2)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13be70280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758723e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x130e5a27a)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3545a895)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11361f26a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148689288)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0xfe1dc39837) (leaf 0x14b866))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12d8aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbfd782ee)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x128649276)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xda19426845)) (.fork (leaf 0x19e27c4780f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10de14426)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdcdb224a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x14267d284)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15222414809)) (.fork (leaf 0x2022043c861) (leaf 0x150870))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xced96242)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de39c678c7)) (leaf 0x114197)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12c828)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac1782b)) (.fork (leaf 0x19a2b44888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13ee76282)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x102a03) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1005f93f0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcad8e240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17a2ec568ab)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x115623444)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1288a0)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x14585a)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x1021e43a859) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfb5ef25c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc357f2fc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12c651278)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1cc32863)) (.fork (leaf 0x16224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x145683286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x420740c815)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x105e04406)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd259d338)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb2d5e2ba)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf0dda256)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb8d6a236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13d673282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2102202402803004)) (.fork (leaf 0xf61cc3585b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x105147) (leaf 0xff5f725e)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x132e5e27c)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d4568a5)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114621440)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe3dc037e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14968b288)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf8dea25a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11e80c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a64d276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x11318f) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1348b8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x12689c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1438d6)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xda1341680d)) (.fork (leaf 0x18622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x131832)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd0d9a244)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x137e684ce)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb0d5a2b2)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe95cb252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x15069928c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf4de2258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbdd742e6)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x126645274)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x11518d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ce12422)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdbdb024a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14167b284)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121892)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5b8b3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11762726c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe6dc6250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5a034)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102145) (leaf 0xfc5f13e0)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11f80e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d8ca)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x146685286)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xee15c1b817)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10760740c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13ae6e280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb4d62234)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11ee36270)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x148860)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12b8a6)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb7d68236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x121e3c272)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xda19416825)) (.fork (leaf 0x15623c45883) (leaf 0x154878))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124818)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x141852)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x73066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xfedf625e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc7d8830e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13e84c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec4f89b)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x113e2043e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe35bf37c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf7de825a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc0d7a2f2)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12964b276)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xa213c2684b)) (.fork (leaf 0x10d18f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10e615428)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x142e7e284)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x103e00260)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x122814)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1376674cc)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1378be)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x129822)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21d439865) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf3de0258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbcd722e2)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x125643484)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x185703604))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x142854)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1308b0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe65c5250)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4f01e)) (.fork (leaf 0x1021e42c839) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc4581300)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d653278)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023c440871)) (.fork (leaf 0x14224446889) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11161b268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe15c0f817)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x106e06262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123816)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x11a804)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11de34270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a8a4)) (leaf 0x1161bd)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x153ea028e)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf1ddc256)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb9d6c236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x13a844)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x19a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd8daa248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2402803004003004)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10c147) (leaf 0xffdf825e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f4bc)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3945a8a5)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x114e22442)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe45c1380)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x149e8c288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x1021e43b869) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12e8ac)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc2d7e23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13c8c8)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x12223c46889) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd1d9c244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11be3026e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea5cd252)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x14785e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xf21dc39837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11d88a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13b846)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x19e27c4888f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x10d613424)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x141e7c284)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x2022043e879) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13666527e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668c5)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x117e2826c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5d03a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf23e2)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc658523e)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12fe5827a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3345688d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144858)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13b66f280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb5d64234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11fe38270)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1566a5290)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b72715c6af1c5539e615d82c11bb139de6548cb89c4338845864e759c422c2a739ce21161139c67108b069cdf38845824e179c2e287a736ce17143939ae70b8a1a9cd3385c50c4e679c2e285a704ce09142139967048a0e9cc738245064e619c12282a72fce09141137ee6fd89f29cbb37ec4f84e5b9bf627ba72ccdfb13d9395e6fd89ea9cab381c4c84e539c0e263a728ce071319393e703898a9c9b384c4b74e0d9c1a257a725ce0d12b9383e70789509c07383c4a74e199282386470189329c9338644974e47905e14f2722c8330949390e41784969c8320bc24a4e3f9062091a71ec82d047138ee41681109c7320b40344e379062012271ac2370c522112719c6390ed938c641b80811c5f0cec06b4e2d8d8a38ae39787069c530b5c6ea4d099a123752713cddf098a1aec25f4e2581b620da711cb1f0c762c82710cb011bc62c0a70fc5b90b7616f42df8ddb0d561ab442a4e1d82e620e266cc83701ae336406e4d858d72210a670c8410522338414c4dff8f8e1dd26fcc4df010a20f26fdc9e71bc227a2704ca05140e381641c811b107a151c4234e0193ea22244fb4dfd9442288c705c14f1071385e5098de9142938464dd80cf1379386e70d89cd137626f47088e1b1c2a381c4e68e17130226444d18e1b139e26ac4da4e11932a22044cb4e17937a26ec4bb887912f1386e70d8e171c0e264c70a89851c2225d470689651c1637f47008e051c1237ec6fc8cb7196a23d26fccdf9120537ee6fd89109c13382448d4e059c0a24a2700ce01127137f66fe89489c17382c4ab4e179c0e38547098e0d1c1e269c4d48995132e26444c0898312ee25e44b8895f12a2385c7018dff126224cc49689211b0a247a70bc941127624f406a8e169c3726ac4dc4e199c3224746ee891e9c3337fc4904e178a0620da703c9871bce262270ace131c2225ca709ce131c2a381c7018dff1286251449e8931126624b44908d83123d385670789529c2738344b04e119c22383c70589549c2338344b14e0f929637944a64e0d92b2377c4ad4e0b9bfa381c4a34dfd9c0237f449b4e019c0a38044934e059c12381448c4e099c12382c65a8cb311e5382e6fc89009c1337ec4874e079bfa380c49a4dfd9c0237f44924e019c0a380448b4e059c0a381c6598cb111e1381e6fc88fe9c0b37ec4864e039bfa37fc4914dfd9c0237f448a4e019c02380c6588caf11dd380e6fc88fc9c0337ec4854dff9bfa244c6ff8e01195a32ac4754e019bf223e26ffcdfb120d37f66fe8dff195e32b44764dff9bf223ea6fec9091bf720c44824df9905a23da6fbc009117a002a6fac0091176002a6f9c0091172002a6f8c009116e002a6f7c0091162002a6f6c0091142002a6f5c00510ca001a6f4c00510c6001a6f3c00510c2001a6f2c00510be001a6f1c00110ba000a6f0c00110b6000a6efc00110b2000a6eec00110ae000a6edc833105e21426ecc831105a213a6ebc82f106621326eac82d1062212a6e9c8290015374640f800a9b9f1f4c0054dcd8fa2002a6e5c745001537263a1800a9b8f1d040054dc58c92001a6e1c647000d370632280069b7f190c0034dbd8c82001a6ddc63f000d36e631e80069b6f183c0054db58c1a002a6d9c54d000d36c62a580069b5f15240034dad8a52000a6d5c527000536a629280029b4f148c0014da589d6001a6d1c4e9000d368627380069b3f13940034d9d897a000a6cdc4bb000d366625c80069b2f12dc0034d95896a001a6c9c4b3000d364625880069b1f12bc0034d8d8912000a6c5c4870005362624280029b0f120c0014d858902000a6c1c47f00053606003847d000935fe003847b000935f60038479000935ee0038477000935e60038475000935de0038473000935d60018471000135ce001846f000135c6001846d000135be001846b000135b60018469000135ae0018467000135a600484650015359e00484630015359600484610015358e004845f0015358622d80089abf11640044d5d88ae00226adc4370011356621a80089aaf10cc0044d55886200226a9c42f001135461ef80089a9f0f740044d4d87b600226a5c3d9001135261a480089a8f0d1c0044d45868a00226a1c25f0009350612e80049a7f096c0024d3d84b2001269dc257000934e612a80049a6f094c0024d3584a20012699c22b000134c611480009a5f089c0004d2d844a0002695c223000134a611080009a4f087c0044d25843a0022691c21b0011348610c80089a3f04bc0024d1d825a001268dc12b0009346609480049a2f049c0024d15824a0012689c1230009344609080049a1f047c0024d0d823a0012685c1030001342608080009a0f03fc0004d0581fa0002681c0fb0001340607c800099ff03dc0004cfd8132001267dc097000933e604a800499ef024c0024cf581220012679c08f000933c6046800499df022c0024ced81120012675c087000933a6030800099cf01740024ce580b60012671c0590009338602b800499bf01540024cdd80a6001266dc05100093366027800499af01340024cd5804e0002669c025000133460028023000d333e0028021000d3336002801f000d332e002801d000d3326002801b000d331e0028019000d331600080170005330e0008015000533060008013000532fe0008011000532f6000800f000532ee000800d0005) (ReplayFast.packedGroup 6 0x3f6e1a78dd49fb3037441b4fd799ca37627c1cf83127d383670689c49e0f3c1c63e4fd59e0e31ea7e9ce0d138d3de67bc896a9edf3dbc4bd4fd1908200d467382929f9f20f4040820b1eed3f3641d84c91f913f2e32e88409f9320ec2de85909f8f31643e48c5a9f8b2dc41618b729f87379c26486fb09d93f0655485c115553efe5df86f317813ef666c8dd89f7721041488d3b05253ee65738f8d15c93ede55b8ab915522aac54e889d15293ed65b8869516e53ece37a88549f6316b441e4faf852a21027d6c835018621f40604fab89ee17727d4c7cd108d3e9e4208fa5853221a414a4fa39a0233fc70e4f339e66128c41b4fa18e4e1c1a7cfc84109921c947b2ce971eca376a7cec0b7089e07aa7cdc17b10713e663f587e910a93e5e37786eb10a93e5641a80cb10d2031a7c9c3cb02720e927c8c4910cb53e3e2a9855b1bad3e367c68f8f042220e27c7c605106d3e3641f8203041220f430488369f1720fc0f78ef89f1320fc0f781e11c33069c0d28dd49c2313742874e078aba157c6eb4e15908a0d2c1d683709c2737742454e1b90821e8c3314e539076165446785909cab14cc2c64d0b9a1634cc6ea4dfb907a150c2dd85b09c131aec35b8dd69c2f20dc712887701c1380638588e50e0d3e167c28e011c2e382472e8a031bf639547298e1b1c26385470389e313a227944ca89ab1c2226544e88967017220d2708c96f130638444cb899513a627444bb8979019a13fc41b4e11932225fc4c789a5136a38444e44e539ca6267c4d589b29cab26ac72a89b51396386c4f24e019bfa28b27c2ca3f147a3e147008a2e9f0b39744ff8e651cda383e6fe8a2a9cbb39747078e0d13963e1472a89b69c1f278470689c5137626f44ef89d3110a2742706cf85135626ca7c3ce5113353e167288e53134139467288f851f0e38347078f831c313e1e7bc896c9f0b3dbc4be4f839f0620dc49d84a312793e0e49d8f3312793e065798ded15e93dfe5968deb165d3ce679c883717e20cfc5f74f3997de1cf45f84f7d9efa3ce44228c510f66313a7bec841189e0f046284f39989e3c646284f079e0e31e479c8c769e0f3c1c4244e4d993237d464d4f7b994237dc6514e559ca6269472a8f6f1c2a2602729ce531ef63de47264f7b9ede25fa7bcc96710763a9c4b44dfd944237f441f85611445388e71188469eef06e441e4f7590761fbc7b9c5390b193dc641c818500763a727b7c9771bf225e27b6cb6b16fe2e045b88b7316ca22b45ae4d0f907205cc68781769ed7376c7b4cde71bb13d9e121827704593d9630f86629ec71c8c39088549ec316f42dd8e969eb7378c1358f5a9ebf1a8442a4f5d8cfe1a2424f8f531bb61a6442a4f538d2e3d4a7adc23304593d6641d853910761fbc2f985929eaf164c41d4f5598660df461a4f538d3a376a7a8c2cb0d2a21027a7c8450eae23843ac4f4d8dae210a7a5c58b10753d2616682c71bb13d1e41e81c1037201e46ec81cb038e214a7a2cbbf17821be44214f4390921f6c47387e29c530b4c7144f41838620f279cc41b1e72211279fc40f10913cf6424880d0fb534e61748d3905dd3cee0a183b102b1382e7058559107d3ce6400883a9e6f210414c8ce1108a0de41b88d411a32376279ac5ef106a00dc0624f33808e20e2798c845075e0d341b84f2f814a02a46ea4f2d86ae0d546ea4f2b90861b7447086de9e5320dc2898d9f0a1d3c9e73c82929e4b07840f5889f0bcd3c8e36c88429e431d4c4224f1f98661e0461a4f1d8dee1bec6ed4f1b9bca065c6a6805e9e330ef43d688409e2f20fc1028f15826a3a7a789c7270e662152788c6cb09f61c1a787c83d080e0fdc0dc4f0d955207445554eb38d963aca785c83f0aa216142ef4f0998fe10ac6404f0798ee31e43f988429e0b222c0bc4f0394b629c2780c7350e253bfe26985b29dfb037c41b4dab9b5620f277dc6e110853be60f0883e9def0e0c4294ef58ede238c3b94ef38a6214aa778cc631be23192777c89703c13b1e41f81ff1d8d3bb66198c350f121e2c6ed4eeb906e082c0704ee981c220da773cddb0c3e1b82772c83710ea036a6fcc0831bf220da771cb95174d3b865fd8def17f93b666418ed89dbf20dc10280da9dbb16dc41e4edb908e18cc7694ecb9d96323276ccecb19153b5e3bd877910a93b56405880510a93b4e3b888469da316ec2db4ecf9016180c4154ecd90720f2c74e4ecb990e37cc6444ec98b0e16146eb4da78a8a211a6d5cdab1b4e16da763c83f033a3ada762c17d10713b0e39a870a9d831a3c34888549d7f18cc3b64ebd8c76211a75dcaa903922aaa75cc1e3107d36fe6df88429d6f077c41f4eb58d8a1cbc3884eb38d92375a758cdf308713abe41f820503d13ab60f4883e9d5710344244ea984d2098c6ea4ea78996210a745c2731d153a963f887dc9d47069c0ce81a5035220f46ea88170b5a378c2a28dd69d43378429785530a553a7e0f4889b03c53a760bb88389d3737dc3e5880b10553a6634188e30d0d3a5e349868d1bb53a563e3867e9d27109c40e883c9d1b1bb47464e918e361c5442a4e8f85c20b8c6ea4dbf9b7e1b74746c6f11bb53a2e1368dd49d13019c2c64e8781ca039c6ec4e85907a109403f81b89d0710942044e818c461df43aa4e7f8d621ad46eb4e7d881239ee16e82db1ba936fe42186d91b7e)) (q (ReplayFast.packedGroup 6 0x2e3a85dce2321762de2711cfb91c462d8a7dccfb91ce239ac7378b169f733ee45a74e71a16e39c485c8adca16f42d485b8ac6a16b42cc85a8ab0a16742bc8598a9aa15f42bc8588a84a15f395c8578a72a227378c31986890c96184a72bce5f1cae297272fcdfd1cbe29226fece671bfa28d2888ccbd197637740208ea900513dae166869b0d4a0b1c7b54df58be237d439187b50ffa209a887c60b0959443639f849aa2171f3c2555109904a12a2883c8230a7d441641187baa207085c10a5101842e01b287fc217009543f61a182d0a1f70d0c1264f07885a092a726c45304753df622981129edf114c0354e5d9cba27047b78f7d13b1399e72e8e671c9a270a778cef11e0d432677890c8a18b431486450f99862310287bcc2f188143d66188c3ea1e730bc61f50f1981e3082877cc0f183d43b65ef8e02a1d72ef45e850e997762f42873cbbd179d43965dd8bcea1c72e545d450e196da2e0a86fcb6f170543765b78b84a1b739645ac4e2195a2388286ccad31c41435e5538abaa1ab2a9455d50d3954e2af2868ca79151d433e53d8a909f0b3e145344e519f0a299a72ece5d1ca2267272ec999136139de6488e769cb7323c73b4e6599223252736cc8f192943368668a509c1f43345274f85a19a3e145294e699cd228da866d0cd1c1e39b47328e5b1cba2802866ce691475432e7348a389cef324c73b4ecb990a3b2a783cc751e0d43266398f069fab31c47ea50c798de3f52778cc4d1de143166258ef09f0731247c14f39988e3e0a724cc451c91380e5f68e029c972fac7254ee197d23b8479c8bf49dc33b8460050c3975a43065cc90bf971642f65ba90bb96be388e7dc8b4a9cb32c7472c4e6196363982731cb191cc53dfe58a8e6a9f7339bc7dc8f7f1626388c5914f7f9efe2cc27dccb3b167938865718e209ceb2b8473a4e7395be39ca7c0cadb1ce139be85c8e6f1f022b647dc8ae89f033e0457b50b9958642de55690b5952e42ce54090b194de42be52c8e57948a397e6fe8a309ccf275c7b74dfd9efa37f47338e5f13f2275472b4dfd9bfa28927bec9bf1c9b26644d64e4f925a393a7bdc92b1c9d39de73b8f7b1c9a327a7bdcf7b194d39de73b8f7d1c9a32727becf7b19493bc67788c611efa315a778cef118d53e0e7c18c5f1efa31527c1cef118d139267248c5d1efa314a724cef118cd380e7018f3917f1380e7708c049c97392c79c8bf69c973b846014f799ef23ce45f94f799dc22ffa72cce591ef2388c5954f799efe2ce272ccb3b168939867308e591c462ca272ccf7f166d398659d8b429cc7398c7308e23164d39867bf8b349cc72cec5a04e6b9cd6398c7118b249cc73dfc5994e6b96762cfa710ce211cd63ee45784e6b9f022bfa73ace751cd63ee45774e6b9f022bf2739ce731cd63ee45764e6b9f022bea738ce711cd63ee45754e6b9f022be2734ce691cd6396c4fe8e629cd337f45144f6f9ede39a47308e5913f53dbe6fe8a269c9f393c7b78f791c96380c7248f82a15b14ec41d50ab807220d27afcbe517c61c744214f538e7a0cfc41b4f5d8b7216f42df85bb1eba18bc6ed849f0d063d4c7af50a9908220d401b80c501860a3c4398f489cfb21242128e7c9f6737840a4811902093d165df8bc11e8a3eca853cde30c66184a852cddf098612fa851cddf098e12fa7b3cde31ecd3b3e6ef809b00f6018a779cde11de537de6fb8ece9bff211c1228dfea1433e34109509f90920b7c741509d89f615e4713509b99ee33ac176509999da33ec176509785e621dc17650958e1223243884ef9907e3be444881e4a12720ec2ca88c30b254246424841311361032772cee51df9423e2088848a11b1024424508b88262122844c5b51079421e2d8883ca10b164441d50838b1e20ea840c5b3107941fe2d7883ca0fb37b4308507b9bc6184a83cc755108941de3ba8846a0eb1dbc42350739be62082838c76d108d41be3b98846a0db37d422a506b818e20d2834c5e3107d419e2ef883ea0cb1b6c4214e9b8e663a6a831cde3045941866fc883309c1417e36e8842a0bb37bc3a3505b8cc6210282cc6611081415e1b88844a0ab378408250539bd2153a828cddf00c5413e0608834a09b032c41a504b818620d2824c0c51069411e0648834a08b0a4442050439bba00a2820c179107140fe1478840a07b37ac130503b86f2211281cc36f108940de1ba8844a06b0dcc422503386ee2112818cde9026140be0ba8838a05b379402f502b9bc214aa814c1bd1079409e0df883ca04b06ec41e5023838220f2810c2991081407e14b8840a03b0a4c420501b8eae211280cc7591089405e3ad8844a02b196c42050139bea209a808c65f1081403e3ef8848a01b1f8c424500b9bee20aa804c7db1091401e2f2883ea00b163441d50038ea22112800c7e510913ffe3f088489ffb1f744244ffb81b220da7fcc0d7106d3fde20588489feb079441f4ff383ce20fa74fce9f107d3fc628a88369fdf377c25f4fed8a1e20da7f5c517106d3fa628888369fcf144c41b4fe58bc220fa7c3c5dd107d38366fb845c9cb7396c70689db13ba274c4e889ab106a03b441b89bb138226bc7c38fd3932a13e44cb4e0d9c1a26ec7e98835135626bc7c389950146265a7f1c27704fa37527f0c849101e160c7a14fdf9072045c0c08ec49fbb20dc105803f01ad) (ReplayFast.packedGroup 6 0x4a7e753883aa53b09ac1388dd4a4fb49f46eb529b907e053494cc1ff1fe54a5e7bd927b1486395a94ac2bd057e214a949c72f0e254a4638c8708a51f15cc2bd883d033e07fc756528d9f8e30b491d90f921923ce4945cecb218e3b6493c5289a0fe235c7d85287908e1f1c8388633250b381c3c852838aea20ea7a1c44f1e854a061e583cf24ff1e8c3cb527d908a1fb47c2c61b1e41394693d8e511f0a48a45204f859c1e3e1293dc9f524f627d408789f6a4f7211485689f69f8f3f1c4234f7b9ef620d2905d20b108549e664b8e76a4ef13c426b8feea4eb20fc04f8205241949ce0a0925ea2b306048ac527186560c7a78bc83f013e3c5a826d09b21324132937cdf909ba0bb2936c80f0fcd49ae4e980ed13a1493e927906ea4d300fc933c735106d499641b926389e213d46eb4ea19bae151475051d7a3ae20f2930c04124bf00ac8214ff19fe236447f65183908a21046ed91830c42371482d525d909220447ff525b86663d4c74b9205230945ee41d85bb22f5496641d85bb0a6e3d5a92bc7b31e3221126d7d0051b5e421292ac02f2085494e3198dd6a4a301cc8f8524f9b7641c2926c41d2497105c20a5249907e07bc0a18eb8a48f127c41c8205106d49165c891e7974a2edc8f35203a406416a907c8410d26483a921c07123e149061d38852a3df20fc0ff91eea47f1fc4842523d985a43e48ef923b987a308c61352398c2a41ea91bca55031e295a91ace05211148ce0b591a0a46320ec2de84c91c9d48be5cf8bb3178d393e41d90831196421277fc83d1d2e3d8477f4e5d935639727bdcf7b0072393a916ca550ad6295a915c135244948a652a818914ad489e5df8303178148966ec9143244700c48d052219cda396a90fca7f150d487631d82f2a4373bf469c8e86a433039c41b4f1d977e3c745e04da39df6368c79152178c2e41ea90ac27b04ea3752909c19903363752908c49f0d05483e42084930f6e3f2a906c83f03de04d475c520b961e38d458852099552171455552079d0e4122902cf53066a3a6424f8836a3cf43ac89590ed17b643bc72591e6a3eb16e48fa4db59b6a3d5a901c8bf20b1400e29b877f200546ae41e85bb2355386e42086251c3548062508e98a3ff3a9c82551fd93a6274407780f11bb147ee6d88f56a3ef47dc41b51f99bb63a3431686e8a3ef08147fc51f58b7e21528f9cbb7179547c60329050a3df053475b51ed8086456a6a5cd4b10a547ae3168688a3d31e7c3d48854a3cf43cc60691df23cb306c8f1cc2b1875478631c87c70d11477e8628f391d96431c7368ed91cb53c5e78b883e9fd336546cd8fe89e2f07bc78b51dd8b7a376a808c27b04ea38627e5cfcb11ba40428edc4c51fdd476626486e2a3af16f426a9080a3ab3c846d890169feb20fc75b888f1fe9474e2478e12a3a321043d18ee78c4a366680a8d9920b536fe4218dbf1d1a132477351cf908a1e8c8df51cd875e3e4a8e5c8430c4a1ffc79151c987860e928e3c83f03da07e474f51c59006210a8e1c64d0ca2405a6d0d0051b423d5a8e0c6a30d3e21528dfc84522d6460a8b9d173107946f68468425107946ee05380ab1ba946e62f591910bcd46de71a88429f533ea41e5867ea36b33e467a9046a3671f043cd8796a363187485351af90820ec401b9044a05340a44459026a35b068c0d09132a357150c84451a9833a45ba8d3c7c1234b1e743cb51a383023daa8d0c159110e057a8cfcfbb228605628cec0f501e6214a8cdcf8711a641a28ccc13f1ba9465e19a80a1063d46562fd86031dad464e7948fe71b3645aa77acef5108d46462aa85511bad463e8318f67048a19fa8c6c4911c25462e80e88a3203d462642184c50ffe44a2779c5511de544a642186252251461e7d483cb23093b4641e85431da146166ed8e970c5e1a228c1c845202e406431091818a6e376a8bfd0191b823c828bec7170e3e3b5a8bdc537210545e630c907aa2ef20f48b98846a2eb17ac2ab85e69ecb3d94420517389a616f476ecedd11a242028b8c617214d45be056913ea2db10942159008a2d71df43bf8ddaa2d3133485251679f1a07fc8344f41907a408c43d8f409e0b20e47828e9ca2cb155c3d28798a2c709bc0559136a2c3186c8534fdb869a3f6a8afc847101e20f28aecdf909b20bb28adc02b015604dc8215159821a0572682cd051a0642328abd0670bce06742ff883ca2ab2124212908d22a7068c0d08dd4a2a33e340ff8f86a29f17ec2f49068a29b04d409d8f86a29707bc0fb9068a29308cc6ea810b06a606848a3c11920a945160aa888d02ad450e0c081851bb1450605b8335063d44fe0ff81ef026a07aa89ec035030a056a89dc8490fda3ff289cc1071bb144de0168151208544d62778feea26709fc1408dd4a26318c483d512f8e3a210a896c71d0e32210441a83b1006e407271ace350c4e2102895cbcd17662e5c5cf512990861c647915127982a30a2892cc1518493de66048be71ef1448e5e18bd4a17b42f45da512197362ed288fcb9b175d44765bb8b8ca2373ee45b05119969a2d827bfcb4d16cd3e067c08f7ea22f2abc5625115955e2b2a858d0af153142e65418a989cdf2a0c54f4e579cae29c26fecdfd149939ae5198a4c9ce337f452350bf9466291a861d0c121862f12860d0bd21822ec285ed0bd217e2e7285ed0bb217a))) (q (q (ReplayFast.packedGroup 6 0x4d048025337898a4cda9c0c337063d4dfe6b88d6d0ade3a829bed0ab20294b869708834a6f720dc7ec886d1df94de687690eea6ef2d245a85375813a04dc92f5355a6aa4d6442953739cbe395c781922914814dc641b8fd910de3ba29b7c7c722c94db65e3936ba5822f5c7705369906e011476f5029a05220f29b3c5810afe375a9b2cccf199a47f441a53638e6a1c1a9b0d34d0e121c64421535f8bfe20da9aec7f920254d6e7f288db20cd4d665b88f5116e54d5e30d907aa6ab2dcc5b882c926a73ed4420535196e222b45b95123a2463de29a7c8370676011477e534d8d7a210a74ec853078e061c74e534b907e3f948338f8d11b6409a847c8491fee22bc84751eb8e5e47aa9a4c55d0f214d1e92b8796a68b057c435815ca68703b441a51c5a38a20ea719c7c71c6541ae8358834a683235c7a5533f9a7e376299ec83d15263f0454e8ab29ccf20d44d58e66a3cb3ce495f91e4a6771c644204ebb908a1fbc80b4f0d9e1a3aec42953398d861b1c6eb53378d8e136c7f7533582a632ec139802d266549061d592409f6f2ae47db8a9315393fce7f9887f1d6d40260ce819f20114a4635c9290a66737547979042a59315cc9644ef7986630d47aa8ef6a6632aa49598aaaa65f07bc0ac532d90820eb4793532b832a065c429532980fa4142933c09b013a375297fc385108e37643c492fe9c6b0c9c4294fd19f763f446ec515fa57e306a98ec44b089a0fcc200931d22be33fc71a92670d72210a933c83b0e0e1fbc41f8839108e4c447e792669c6b042c422515f87fa1134200915f10754b962f687af20254bce2f48ed6a63b113441f84fb1bc213f46eb84f7106e0ffc1f983e9263a4bcc9728e34a64f13f427d8dd6a64b3fe443e8ffaa62f20fc27e9316a64737e47f753218b06440640887e69c6b41ec3188635212d4bce27e8de109f6375c421861b108a042c983504f85de2294176521d8c6e4872660cd37212d4c5e6b78d6b262e20fa98fc5ff1f6134068978708a6274c4c422531981020bba98ec44d107e4c742bd883aa60b1be4839531d889a10041fe931d22be20ea98ed31d260a210c225844d02164c648978719106a210401b8d011a7a4c7a680c83b10820ec441a8037020e34044218cc5198220fc6ec904f020e376442083b1108a42b442187ed19fe34049798e3520f1413e834914b25d2339c671903f209e38d42658e3d220238e298cc8430d721c2298fcd3f25894406880823c9ba3020441b52f3908233840198395258a339c979531da60a112c22683fd07e6100498e88430d7220fc67f810b107621142bd87f1262a374442393110ef2202c98f8e91229e4c6441b531f90861ae4384531d9076457e421813f20aa1ae441f931522be20e298dc3b126154c667e78838a62f17ac8c89066a62b15ec3f887e6a62741e44669016a623160c40787e6a61f1bec8b5930d9bca0bf46ec530b806e055a793c84104ce3c9a982c843089a20fc1f9840109ee211c982883aa6133a1c70b53078c2e38d470a8840a60b20dc35c883f0af61fc43f3880f107a4c147e78838a60b046441c53038fe24012980c03b1bb14bfe6f28dda9f4b34f469f8fa4a5fb18dc83d52fb8fde1f9a97cc839208221b47cd52f7a5d2368297ac7ab0f314bce7c68f9aa2bf33fc7d9915ea5e33e3484452ef89ee20da976c80d0fcd486627b921910694bae973815aa5d317ac2f78158a5cf043c8568844a5cb13f475952e3a5b2336469c8dd8a5c3028c27c8836a5bf2d745bd8b7d1f6a2d2488c52dd908200dc1db90449b87416c6cc8dc31bb54a0e941819f10794b6e4079008a5b320dc07280771fb14b5e8258cf320914b5641f8451015a49228e4c3a723914b4e424819d1d054b460ab8d1502b13fae41b8fe7118a3faa967c0e901d6214a966cd431bb14b2e0a08156a593212440787da9ccf3974733926b13754b1e250918ca58b210481f88a9203d491639a84f70e0d34868978f53060a1c42693cd271a423a7291ecde91bb53f1e7e3923c9ebf3f1c7af8c0717022e4c5bd92449cd349ec5218839145e48a47348a4b14bd479e7e38f5f180e479a8efcfc723bd43b67af90ec9ef3301c7af8f789c933f1c7244ee19ebe3b82865d27b21953e069058f809f7349ec9058f7b1f722d9a731d20b1cc539869058e60a1b7482c86d4e0fa4f6383a961d27b1cd137f67bd927b1bf9433693d90cc9c4749ec9058f7b1c45446e7bd927b2416446a858d27b1ef642c2859d27b1ef642ca860cf7b241649ec86050bb9ef649ec90590bb171939c67bd927b1ce142de93d8f7b216d42d67bd927b216a2b1272bd27b1ef6395a72fd27b1ef6397a733d27b1ef6399a72ed27b1ef63972857d27b1ef642bc54f50d19ca24342867ce51219d42f693d920b1ef642f2862cfc721893bc67e38ef0a1933f1c8644f839f8e3e0a79ccfc71e7143c660390f0a1df301c8774e4b9ebe392a701cf5f17c2380a960cc0718154afe6038c0ca57b38d442152bb828e052c6ea52b9907e3fcc4418eaca56f3edc53e8a86a56b1e6c3d08854a567171c2e28ddaa563211c6ed916b0c5e3b4a957c1ef0286055a835d04710ce41aa956c633242d417e83288dd20bd4aae35f86c11bad403e40787ed201d4aa641b80a11fb14a9e9508d3d1bb14a9681788931d894a8e5b88f6b16e54a8617b82ff10a5) (ReplayFast.packedGroup 6 0x4cfaa46c3391c19522e42083bb207d522642486b9273d47ee9a88b5c9e133c244238c7f10363202784cf091079433ea408a77219d3ede5518fb69b6736cc8fd54878b82073c41e5485827620e2a41c10b228d5206535928314d94ade41e8a9515424adaa3fc84905aa1094a2ac84928aa4232671cce31bb151f65e3943ca8f7457c6155479908a1df480b5199828a4662a3bd11928eb445c7c05473a23e448aa38c2f110f60bcaa37caa9039a2aaaa36c57b107e02b409a81ef251d3fd641f8201016e3fd2a35c201028607bc04f844d03d551a64e989d10a42147c42a4e5fa7ba20dc4de926b1cbd519e6eb933920f551962128fcea8c7399c9eec99525c2265aa08ca89153a5042941d28327ba20faa30c7191c124252a2fc7350d154ffe04093fea8bb4b045b4545b9baa516603f82e8a8af21143d19016a8ab22cc79f54538aee15e46eb545190863d344729064a89f210c38c8efaa89b15748154cdf99be33947d74cd799ba335c7d752cb80564b2a91ec2fd0dee48f2a25c039006e4162a24d2e72681511e5b88f4916e551165bf8f6d16e22dcca098b510d364cc4a21ce7315662b22a20cb71275e2dcaa1fd2e1225e0c2c3844d1b9a363762a1ed36b182d50ee41f820103de3a7c756883b25063a92a1cc2b3055a3ebaa1bd0b9222e3e04a1acf7f27794f1e79982af0cfd3f267e493c6a867042c82b4ee1a7da3b8493d920b1ef6430c5ec4e73a7da39ca7c0d3ed1f0139d69f68e74a1b34fb486c4e21a7da3882711d3ed1c45446e9f6911aa1774fb485d54319e661a12903c83525a2481a91ed23d1bb150be92b83c1108150b641b809f01da3f62a15c23f20c550a689790950d72210aa13c7c70f2d3f6e7ed83ad0749509617782ed1ea63af43444fc79846211c9dd8c2b1f8e43e460b91df18263c7c61d4eb7907e07fc75b5043816a00fc8215423907e113494d54219cf63aaa8bfd17f1b66376aa0fc2f319e20ba2923ce99248e4612752c8490d723a92a0ec837008a47daa0dc73509ee1c643855279973e2ee4875937921e6431476592791db2431c79c8c3b1856457c9c88bcb22563efc5d5521f956e3edc7e0921e9b4f10946d3883ca5e320dc0228e169ddf3ae477792f0a833210474b8f6509263f2aa0bd12f06461c2435c8842a82b4acc41d529b907e4a6c43f91eea413482441d541396e21a945b95411956a29f485c540f8766495c420540d8e321c42892cc3718723c7c6099124a81730cc61a878b27d150263f692eca80f4b9c82b5405a25e1c648d74d11907a08048138d111eed500e05d80bf208934664228e15075a346481d5401a76e40129ffc2011eed4ff63e388469d8f20fc0a78ec6a7f701d49b853f98e32425271ac3291c694fde2a2902aa7eb13ec70353f38ae649b29f8c081066a0ba29f7c83d101216fc84353ed95ae4edc56a50cda19a290c52553eb97122e1c35e8842a7d330cc97f8c34a7cf1f1c42353e5908a14e43128f209b5b146c28e8dda9b3b36746d68dd6a7c70c7c192832110a54f8642083ad04664112930c14524c14066422907911be40629efc839027238729eec57d10754f6e27784f31bad4f660c3818310a54f5e76487e6a7ab21542df87f721094f4e3cb88d50f214f46228814d03d5336641b833519b14f3e5178e6b14be29849148a41217d4f3641f80ad03de3bbe41f8eef1d714f2e40a900aa793203c2b987ef0fcd4f1e6d78ddaa78b185c704907aa593378c70c921310924b2441e53c3978e2f247df8bab223d4f069559356a77f30dc7c153bd96f63f1496f50d38bfe3e1a839c7f520e5435e86b90d315522aac5508a95113a2a4a878c7190d721c4a731ccbf198a38a4121833305d1464e05691a3a5c2419a7e9c83713763f4c72e50ad8a7242b429b91a302b5465641b919523254afe4228ed710aa1fd483c4fbd906e38a419a8d391f793c967929066a1db43b495f4e039c064afa877ce0321dd39ce7398e629c1f383c53150cda19a299295fd2bf21e14eee95f8c1c9cb33b845e18bd89cc339849058e5916b54ee67308b56a58339845aa4ee19dc24b02725cbdd1c954ede0fb8834a4cb4c9c41f80af1d72081493253b58afa155c2f59156a71735e49c551b7a36e41ea807c357069e211480788469db718cc76d88d120ed4ece35c9314a2031acc8804e339c66211a983c61b260d498604e9260a40b0ccc90251a9889e46a28dec57b109215f42b691bca29f453c41f51358af2131489a53b190921fb43ee51718d6e45c289bc273226d3a067408844a6ff35d49bf5375807e4dd27d2cfa510814ebe34d8f490d4a48f29d6c6c922f14bfe1c392fe9fe73fcc41f505fa0be210a952d2a5107149ce0549272a75715c426084cf1fdd3f2e7e58840a337466c41f53a98aee14bc2a8902aa74f15e426684c12269462e8c58840a2c31adc8b04e3da57a38f271cd29f1c7139ae8658e6aa74b3e342ff8e9ea74720dc03a8fd8a66f15c499b5289a51220f29d0c6250f4640529cfc7f11ffd4e766a68852a73715ec7fe5399a0c637529cbc849089a3fda9cac62510814e4e4068846a7232f6c725538ba71621129c7c04320854e361df906ca4bb212435987f10ae649729c5d16b0a6e41e29c4c53320554e1e358863726ad404e3fe9012a2031fc42b99100a70b4dfc6eb538386a20d4c6ea53419076)) (q (ReplayFast.packedGroup 6 0x17b497488551be64f62a4ec56d09f6458470393272a6315149c44fa580ee4dea8a3d2e1013e53eaa01d0c3106a0e6485d9244aa5f20d41c483991f4e210441c90c32a1e0e6c212952f248a20dc040820b280620d441c88412186211ca8783c5079220eca979245106e44dc105838907323e9c1c9839b27ce155c2f59165108a451c2f58557106e082c040842507960f241e2839307120e641cd93e71ea61cbc992816f1f4a4b64970809f29ea53ec2b68f76a28f1c44700912f25c2451c19895311d7a18cc9938de127524dfc73d8e05293a5192a98d3c71c2e03a473380e51e6d451e41b820b01023e9c1e583c9078a4c9496c816f278e18e47d25403a35e501401b8d21287e1c44a01937aa93b418c0d18dd49f4b20dc1058081264a00ec7998845108244dc2128fa71f4a3af469b86851bb20b2468c8419082e214c96781c726f6071497094f49f4b211421282e905d639eca938fa5293a451aa97c399217544de01f809d226d482e8429083276e482a97ac55725e9547631287a32a3954b60fe8e24a39f473c422552b8a5a1504a2655298342520a8e7c7ff239d44268848498aa4f0fac73d8d0320ad3d9e7b38dd4a7e71fc49f9552585aa0c8c056831ea807500ca79552381024c92a79c8371ea61cbc7ec8e8719ca34dc1755403a8064b42770c72f0e21547e38c8712a31f1ff43fb88549da330ac87c90c6a30f375c8bbc4d92269548642286250f461ffc790529b901a4c52861d50f108e20d41c9838907320e6c1cb93e7107e430c0f78839078a0f2494d9275107a20dca0287352a42471c9068f8b274a20ec0b89283034a45dc92f91871c3239ec6bc8ed120c6463ca8f8503108a3b84a795521815a4b84a79551f908e45ac6ff54f1a9e22112a8ec5370eb9546e88c911caa33185c97e51878e6a461aa8bc0ad013e4b849b18836a53720fc0ce929aaa2b0b5419a8d5327c5544e16a83232281461e1e59187093e3a643528e971f4d461e6ed91870c5e3e9c6dcc69b26e53b8616a94bb27c60c141958ee110a537066e08db91da5544642083232089430e41f950f108e430c4238835072e20ec3f893f3107a4a6c41c550faa1e4e6c41d550f909220ec3f8950f25063ff2a87c835072e211c41d88490fe23ffc41e929b107154369928836a73721243f8939a9ee720ec3ff8f72aa173e0488b94879552521c55555099ada530aa83c83f0aae15ec83353eda7da43045d58fbf2245431e6118c19224a309c86355058c5648e2a81c2d50646465a863cc3d218d52ce81d9037238a52caa80c62f0d361a02741c2d51d0553fe3128f4ca9fb201c42a50fd87aa43f416754fb907e155c83354f99f1a3fcaa7bd2cf1c2d53d6941819d20cd537e46894dea9e71cd438754db9a6e536a72ac7ff1ca938ce7198846a9e347448e754ef9c0e538a898c61b226153b630d91309e3b43cc8af8f1ca9d73e0c94554e9a90e3762a73d2271bb253965df82fd1781538e3d18798a8131acca04500b8e76402aa70ced720ed537e6bd8d7f29a5537678987129e3b30ac60b93bf9876309c9df928aa61b2efc5e09227261a3c72a6dcd3f05d551e6422862328f1536630d863320f536ee6dd9372a9af1a9490254d58e621c4aa69c84722d641dc77a862f0a86376a719c8171c653ffe2b9880f1ffd430e941819d107620f43f8926ca98f531c6ed524b883e492a93dd11b22393dee3c2878710a9530e42394c31bad482e973815ca48f3a5c9234f798b76420a770c41920d94dce34288c10d1149e634d8ddaa4432e5c9f64dff9d7a211c76988d11bfd431e7c190c9218e3b2c76c92209ecf39ec7b35125908e308c6139124a73b431c76c4d45a08a3ebc6a2939c9ccf105c20c8852a7274e4c3f353dda7ba399a784cf0924f13f1e7848fc6a90352049ee9372a7d74faca4093dd1dc14fb69f593dd29024fb47bc920b1ef649ec8618bd4a51b3c249464f5fa7d63c247af5297a9024f7494b51e79e12479a8efcf0923bd44769f5911c9f7352049ee93ed1f71438e9f590e29dc74fac7714dfda7ba37f288dd3dd2902446a858d3dd290242c2859d3dd290242ca860d3eb29024f749f690c09ce34f7473850b7a7ba520485b50b5a7ba520485a4e57a7ba520472b4e5da7ba3972781d4811e0542bea4093dd215d4346a4090d09ca352047288a79152142f69f5948127ba4fb485e4ecb9e123b2a76ccf091db153469f58b90a99f520453b54cda90229d2a65d3eb172553267038798a98f18bc8c288c10d0953167039066a987151483854c18e7252fe250867ea97b394ca5b54bb9092105c20e908aa973211c40b863920ed3fde424908b11323fda8eec5bb23b944460179110a96f421484991c5280d52d60179042a9674b9c8024f4ba5ce3d2a6a5d0371a96355682b8d55206d42ee4208323235d354e4228849082e422c6a9903a9c4752049f593dd1c4644748fd90baa5173c24864928aa9634b9c83c54afa57a3e9aa56c7a50aae1e4aa55d42f02b14c2e3d18841285e1e94985513b90921ae489d54a98e6a1c2aa53d48127ba39c49148f02a2bb45747f754a5a172528e88a8e72a9431cd4a06549f806e525aa4ec1091bb1526e42487ef27355266453903ea92f042ca4ac3bb02ad524e3d187929e83345c7a05491a81a21026a1cd431a3e3762a47c5ff0ada45d2672ccfb19ca) (ReplayFast.packedGroup 6 0x3c245cf912b186630d45d99391070e1e2c8af930d28fa4a328f3c1a7034a38649c191e6ab534edc9a0556f826a00dc0f7956f1fe554c62b79530a07340dc4599038a7d3308c5d590c3223e392c7e3915f1cb230ac91390f927d250de61d91deab3330cc61a878b070e4a8a7e9c8491fa620d478b8838a4f32dc45b9941324f13f4e4208fd3109220fcacc819d290a20d401b81ef2342358441f88351092226c41c95172419479e73d8ede9fa7212441f9599113606940d3884117564f9c7e991e7253a540c41a51e7958220ec53e8849107e0674549889b18da2eac9ee93cf299a2a1c99e8ac91ce6479a7e9cac1107629f4424883f033a2a4c44d81a5034e31b44208fd3279e5334543933d159239cc8f3929d107629f45608c6d15263f4c9e794cd150e4cf45648e7323ce20d4ac7942f0f2d50d65a494351081479e5a48a2f2586433486794cf1516435c71090db1f822a8455b8acd1cea4b045a88b6b21ba3db4a6590e3108e211478f8c111082308c6218bd323ce5344abb9436ab4f4a8ca8d5599a90a566441f8849089e566c41a4d6182d635829dec10d1a9556863c592feab332104acc9485109220fc41a803703de4684a8b95a0ab332f4ca428c6d169228bc96190cd219e533c53e8a8b21ae2b0471090db10763f044208c432b3220dc4de8e5d279e53345438fb7159a39d49608835135650ec935948115264cf485c8ac9222e39cc7c08b511efe3db45b593bd29964374ad2d4d121c6553aa1dc83f013e50eaad1c839148648a48595577945e20e452192292aed568674f816b1071567e0f79494ab3b20fc7978f8aa5bf53449a892deab3720fc0568f8aab335214424883f10824f9c9b192e10f2e20d441c942f006e07bc0ac816b1d3d565e5b29588a6bf274c07a89d0ab2b5654050935eab2b4b840568f86a9ef53dc41b5593a5c207747c355918e321c22ab4c3352ad136ee5df8bc105f20c044294d2396ba3ed46915495806e52526e2cdc51b75428e5668e74a47b0c0c91e53678abe1574703932726ce428c384912f1f59563e42080372a214cfe756816b1071339ea0f8ce7267d563652f94ccaaff55fc822545ba85e1e52714ce2928b5516616e9458ab17131493b558996f65342ac3c037265d56161058e30ab074b8494855819bd236b2abfc29d207d429626790a4aafb20dc9128e871f4955ee38c93270e113406a888d01208955e615682b31f4d55de85f8f02aaeb33bc67e904eaae73d4c18a8710aae300e401b9014aadf05ac0ac556d973e2eca93bc57124ed55ae5df8bc129ce0c0417c932aa07b0aec81e556980fa0ba2ab3c1191f9d55966d58c34aac7150c3bf85370b76414aab0cb7125460a1c144955f8302056aaaed42f1e9d556e7818a88aab334e417495579d7a38faaaad4d91c0d554e78190b8aaa32efc5e092272479553e6118847108a304478f95469fc3113c7f0554da23a430c9b55477a8ee4472aa5d1171f024464a20911ca47b1bec91e5549a17251d2881c1b103660ba2850ced50fcd353e31294569ac335849f38d4e9a472d947af4d4f9a9e348c1e890a122060f5aa9ed15f18da54f2aa3cbab174a54faaa2cc27173e305c5d9936caa872b2473952cd85e6507c966554184860ba2688c0811a2154fe5db90eb22564de49c890f322be54f6615953b98763ce4945501f81023f726acc2a305e6356480f5021a042210276fc24320c5407e6a388529ab310746ac82f2a157211c468881521554086810886b203d3cdea178796a1571e8442392b51dae202483750b7a16e3e02a5bc0b100fa3fe28bace4b23c743cc8af91e323bd451e1a99383253a52d26d5c385070e376282bc7c724fd549e9938e2aaa5f44bc77051eb8d3647aa861cba117662e5c9e1550f906a0e4c1c4839907360e5c9f388472a1e430c41c83c5079254bc38c92ad2a4e54bc86193e725e9549e41d9403106e4dd4a939403106e4ab416a80a1066a465c82b94e32312381a82bd51525364fcca9c883caa4f503477087091ea61c9c39992e109f613f49938e0728a63784a7187991cf621143d3879d2a4e20f49f9854527ee47d46a992e720ae1064967937b1bf236ac9f785f91e25549e42288370102082c212937b25c603a4075810d1cce415aa8ac84505aa20dc8cb832506420cd405093751aa654549ec92cf03fa07cc0ae937b25b24564912810b00fa50ac6ea5539906e0204105842526f64b8c05f80bd25a1500e27b87352a3d54be41c90c307920f14a878847106a0e4c1c4839907360e5c420952f107a500c41b91372a0654e41cb8399106a543c4209403106e540c41c952f107a0e247d383cb2186211c9f3952727ce430c4238839079645944228557072e0e6441a950f1082500c41b95032a5e20f41e483c507260e247a987270e6620ec2b685eb26fe451c8ba93270f321e7c3d48edb23ea424ca5b92e70a6a132482b90371aaa106497f92cf1f4945d641b883b0ada17ac8a39165108a155c7d388410e1245d4a7d912f1f1a411496c90ab1e6e471420c84171f9a4b3c9d7937b1dbe37e4799909d1c261a143198ea0aa4f1c4470084fb09fa20ec2b685eb1d42541431990a70d121b5436986a51f9154e68d79405006e0c9c194870910764fcca4e88452a72423ca938d5327b254d46a25539882e399ca9bd3d92a6b07cc0ac55338bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x20dc41e820b010250fc69095392a4605bc7875547a56220daa91d523106d3716423862f1b8a41da6dcc62f1b71341e5548aab1f430734a745555907e4ffc41d87f11fa620f441c813503fe555441e883f03fe04d40ce8fa0aaab3ff49418fa1906a07bca8b8eaca7ff3f4c41e884127ce212421293ff05aa20d401b83231f420eeca45958f2afe3534138826b1a16357418683d307aa43ecaac807f253a4e0ca9488389f43211c42293ff106a3e847e9883b27ce1e44a4295551072377c420803710920b5441e842527ce42743cb8df9285e563c138826b06364a748aa8d050342341caa3815aaa5304cca9455bb8f225214a948838a64b55543c85181a3023d3aaa3c16b1eed55e61058ff89a17212416a947f22aa068c6854f0d9f023c3488b554f909206742279454a7ff4f9c3c88b49145e4b0c86690cf299e29f454590d7108e3f4c4248fa127fe2afc71090db108220f441a803717a631b454a8c231756310ca428839148639a491494cd256e2b3473a92c1248a26ac9ee8837137a55dc9358081041642d4a088f81159239cc5a88f6d16d650d4a6590dd29a2438c5d2954f176e0eec875912b2af24e445ae8e032232551c92288371072157c2ae883b27ce1ffc8b087972aaa4c9ca29874f098a38048028f5325d205b499252b18102082c99253ff907a109441a93e7033a4914a8b883727fe02043c885db107238040b78f5323ed3e867d093e70f2135ee6c08d7b1afe4ac2917d22f26d53e86a4288491fa620f441f819d106a07bca8b8ead03fe20e2a9dcc2b251a43e460b8c131e3e54ea7e9c84710764fcc7e993e70f213f869c8915f25193f4e9f3884710823f4c41a8fe11f4231b44d595bb157e2d745a48a2f25864334a678a7d15164f749e794cd150e3edc5668e75258220ec5b495771cde5114a6590cf21ae436486d90dd21c63f045598ac91ce62d445b2949d0776563c01b93410646522c2af855d0ada49dc38184f70b964c9c31995051db61a249e3867f0d4a47747229093094e4b9c6d891071c8d49de7f0883510824f9c7e98c6d135656ec55f8fa116ba2d2451792c3219a533c53e8a8b27ba4f3ca668a871f6e2b3473a92c110762da4abb8e6f288a532c86790d721b2436c86e90e31f822acc5648e7316a22d94a4e83bb2b1e0c4418d831d108e00dc9a08c1304e20c8ca4588392452290ca4288490ada2eac6219277106e26f493590b3222e3e04a1a911929a22e945db90eb225643bc8ba90691f1a4b64aa684c9098a230c9d78e0716e6447476d8b971b664fa2a4bc841106a0eecac7826b006e521419185ff2296525c968929d237642a46ef93732b6b18cc703554d907615b483485f9077620e4423954d1c0e56d485394bd210a56cc3fb87fd0da65372aa6c83b0ada377c84e93830b3652f28bac83707764edc974949702d605b4a5b929ca4ef210441a8037290a15b42ff958b2296381c968863321524dca9a0d48510761ffcaaa87971bbe13143a7929d26824edca4f549d907248a4521883b0ada211c53e8bab108a30443ff9555098a45ec26288471e3e15b47e08b49184628bc621949d24ee1e5c8528837137a50bc93c926b2b1e2dec859831b29a2445c5d28f81176e4464875912b223a43bc86191749f43210441a8fe106464f9c01b957f285e1e5a7f0cb49145e4b0c86694cf14fa2a2c9ee93cf299a2a1c7db95bb157e2b3473a92c1219e435c86c90db135620d4636883b1fa63f049f38fe11f423f844208835077655e27d0cb5d248a2da441b89bd21ba49aca408e6f1566511456494cb1ce6438c5a88791248a26f45e9883b1f822d244208c23108e29f45d58a2f188620e452192292166445c7c09435223253445d28bb721d644ac9c88e031f42551e609954722be30cc61a928d0f160e1c60b92a32a993e8641d856d0ffe46ccaaa8797293a13143d0874f1c023e84841873323e93eae2ff8faaaa6b060ca9a55a5a77630aa7f0cb49145e4b0c86694cf14fa2a2c9ee93cf299a2a1c7db95bb157e2b3473a92c1219e435c86c90db1fc22d2451792c3219a533c53e8a8b27ba4f3ca668a871f6e56ec55f8acd1cea4b0486790d721b2436c4208fc521be56927f0cb5d16d24374ad2cfd317a62d2451792c3219a533c53e8a8b27ba4f3ca668a871f6e56ec55f8acd1cea4b0441a89ab18da20ec7e08c431072290cabb9245245239bc41b89bd156649ac56490b31ce6445c5a88f811eda50d4a6595a4ab77210441a8037109220ec7e9884727ce07bcadd83231fc202b48ff936710761ffc3cb94490f214d9e42283bb2b1e09c41358e192b7a1e42addcfd327ce56ec2ed8790ab7756ec7e993e70b9a1e42addcfd31082211c9f395bb0e1238047a98791107620d40f79517006e44bc8ff9245106e521441c959f23420814973816d26824c943698df9214e4d9aaddcfd3106a07bc4208037107615b442287092a2e3e8470091b30e3644bc39991ff2b7556f6a428839234205ac0f5544983de52142e694492615549619982652a4956ee8fa8e52ab7330cc61a87871b9a2152adbc37f207556d6423906720d2381c2ce85991d7d56cea428847228e1e5c6ef8dcd1db6381aad8cf331c8956be8fa872d1eb93f4e423883b27e63f4aa03c54520564e24a0355ad9d7a4b32ad5c0ad006e48340b5932e9fa74f9c7e98790a8fb) (ReplayFast.packedGroup 6 0x40d2888c0b32221555638a87270e214cae9958dd8a13320ec84c939b2aaa3ffcab488351aba4f9c4238fd321324ab416a8425106e4fc404080a1066a49fc4228791268e4a14a4288391bbe54e47ee9197270634c4add8dd4a28f20dc04095231e665452ab4cfd328064262a8ac2e925c63af46f48e970d094ffe69882e8a7ab0ee420c93d49fff28bc96190cd219e533c53e8a8b21ae2a4c550883b107a3f0455b90d91ffe26f472e93cf299a2a1c99e8acf1cea398441a883724d655540508335107248a442393f318da4f9c7e990991aba49fc609884518861e443cb9485148655dca1790b9222a39cc9dc93ff27ce3f4c6ae88352aaa42643cb942f0f225214423883b27e649fc42283cd078e21c4a8a883701420cd416a88b31a96377c03e904726f63af4ab4841d27aa4b3aa8ac2b32a294ffe5ae8fb5255a2da486f8e0716fe532c87193ff098a377c41b80a1066a15b47e08c23108e2eac9c19147007e2d1c5a88b6516f653445d28bb721d644ac8779323157e445c7c09119223a430c725915f185643e427d909d23be42946fc8c3b1dda4dec6198c351af24bfa9ffd3ff1076131441b856d108a176c2e68205214a3fbca5e94b325b216ec2d0859f20dd4ffe55f91171f022d4c5b28b7b29a24ffc88e89ab22354ffe5d28bab176e43ac423927f182644ac877883b0f224ab470384c50f2e1e9ca1793f318da15b46118c432186392c8af8c2b21f21c6427d87130e4e1ccc8ef93ff187652f42f495b8a5ff039497f5323a3ee176c991520b840a07aa9eac32503ea41b26a5c3531a953ffe41d883d2132211c7ff93e71fa61e449568e069a974e0c90a915aa1a715b486954838266520aa36c03707760c8c94e829aa77b211407480eb277a3a1a869d3db21a5357684c8fd3108e20ec9f387910abe357495694529abb555441d90992736211c7e98839087a0b549f387911aba20d4a36916d280620dc19a80a101024fc41058fd91fba3af497180e901d6411c6ef9057268e211408693831a9551b67e993e7213220ec4238791107a1e5c3ce87a70e3251b42e885c90bf2180438992ad0e4e381c26293d4a8db555441a946d106e028419a883b1fa64264423939b27ce113c41e8839087a3574956883b0f22381c26288370f2e1e743d3942f0aba521438c9327213a1c4c8348df90e4e1ccc2f4937b27fe21540758df30fee4f64905546d9fa64f9c84c883b108e1e4441e8fff255a381a7ffc4d72269426641a883f03de5554056883b21324a0c7ff883f089e2124a3688389fff3be441c5099945e4b0c86690cf299e29f454590d7158238849ee93cf299a2a1c7db8acd1cea398441a883f03de55540568fd3108e20ec5d593e71886426441c813524ea3be49068171279a20dc7c69577107a2a4c99e917321723f047ff8ac9222e39cc7c093b916a63db45b594cb21ba438c75c8b5d1f6a2d948ae94d1174a2edc875912b28b648cc0188037168e446488e90c31c96380c9f9934718da45647e394e71cb22e5c88f545ba4fe211275cd0112a4a1c648ad91e729e321143ff94f09ac320fc0f7814100563582837d2ff20dd35868d08d611d714b7630f868d20b145767da8b7aa08f485c703524fa3ba16742cc924ea1373b04341555fa2e646ac6ed5099889e3ff43f888489c7f1e8c31285330eb94e9e4628dfa9fff21243f88ffea1f7206c4078d5ea7ab4f5441d5233826a074c9194d5f90920b54a2a55559fa6211c9f39555269256449569326ab0b561441b4f0f9f822a52a38c7a30f293da66198c351dda0e1c1c28f689a9b55c487ed1a1293a1ffc422557f9bd636b2a4ed1a102be4b9c790543b907e3fcc74f80a91c3155567e993e72aaa1e4438c9095106e5214a1d55559fa61c6484a8847106e20ec41e93f3109220d478b8838a87750ec41a53ff8f2e469c3d391f49fa7211c41d93e710823f4c41e93ff0fe255542bd939b0fce45b4402880b106a00dca4e82d5064655fc87e958f207e4d243c8826b1a9a20e4a42855f235251c47878d5f066a0c3c1e9883707aa36e487d93a7264a375c422863326e60b1c71f9099021a557a787c83b108e21047e9883d2aaa4ffc2bd916d0fe21f9c402880b106a52749cd82d52afe43f401b958f064640fc9f38791107251c48d494851e1e13dc39a9069229e1c4c38d91c126e61a0c3198507226a381a84ccf492132426c82353a79a9a20ec6b984c51b5e4e9aa38d485064600dc9f393b70bd217b42e592e925a247040b6816b28e23d4c19a830f0d1220dc79a91ff1d7a18cc672915d1c0d51c6a9193731d7a339ca3850fd908e50bca1353a7a7ce4f6c89a93a720d237e428485071bb6379435286811d7a0ba41768d5f065634fc87e83d2aaff210419182d5006e4f9c19982652afe4b74810942f07760efca2d82a305760aaca42855d0abe4fc4174941f107220dc6fc8e7922860f3489a8fdf022e49f40fd910325ce3564818549d908220d401b884727fe3f4c41e883b2aaa15ec8b6939b0fe24f9c922883710721e5c9a48791041650bca42855f293a0acc15b82ad204250a4a1f8e30a93b527481f93411e1e3d4c78887111bae429c31986d5278e1a246d78fdf1ed53c3e41b883d0416020441d952319ba05b40b7815b25d63c3c81290931a72345ca745341906e082c2e592e91c0205b47a99522a93b)) (q (ReplayFast.packedGroup 6 0x2ee45e55399a6ea4e628f5d327252538ce040937aa9733dfc7da9588a1c7073c6ec4e61a262381a9e0cd6f1aea4f029e2cd75278954ae2bb952aa66b32fc65e9334a1b343647304e219c42398286dd0d921b5399671090da9d973b2c7324e6d9d9639b2a65d4cb21c542b6a658ba4a99f532c5d14e0f9c1e533a866d0cd299d39d65678e74a99b2984a66523f908e206c215883c9d4f20ec8288ea7247e210aa79c73529e5434e869883eaa27113ca895425a09e50928abd28322ad52dea5b88369f573eac41f54298f8e4bd2a76c6b129d95196a32883ca8d70674a35538b9afa4e2a76dcedb108d440e94181aaa8734edc2fa558b8d76562aa94c3532a514f5621e93d49b3b15fc2a28ef29c6f3ccc71b4e3ba5ce38ea861d0c31085350e67e8d429b1b36346ce511182824442880d09927ce211c8809439220650a2992c0311f03039c0c2803b205949f693e8f809dcb0dfc1c08e86a20713f427d9349220550a6a1c9293213140e681c8844a98353048c352938e324a4aa96c837259e54b442953bd81d203ac96793bd1cce0dfc7ff531f8a8a4c7aabfc9d313a255fc8fe4f7b9ef630d298fc83d09ba4c7a804ce871c494e1e9db81ef20cd50e6a1c9101273620eaa1cd101106a50e44208037270e20e4423909927ce40241919429290a17542e88797285e544481f8ee5108220d401b93e72132211c8809387287240241918839285217542e5883b0f2e50bc81f9511290a18e499287ff23661e846ef84c5210a401494e874b215a4baca5c907723c205ac0b3883d1032204c403872b034221542e190229dcb2114772884104d609c49f3884710764a6c40b8e330a860c6c68591d70e5e47ac95c4ee5907a4b8431c872f09ee0c448f093c7106e0b1c772820b1fbe3a1a722c6a51bb5402631c8ee1248a1cbc27e84fb0e361e5c80491e10cfe50bc72254b584e252d2722cdcf1e6636543dc8e45221e1ef272ace5510753a4e42385451c654e1e41a9099220238ac41d93870ada20f4420803727ce15e43cb942f2a22211c9928e9310894ae66ed86a523c14e1e84c91011c56210441a803727ce20e4a1c9387107a1e5ca17951104d609c4191903f1076211c94d8791290a4ae4422831b1a153a4e715884104d609c4423883b25360c6c68552b9a7ce1e5ca17883d107638ac19188470c7240248bb84c523b64ae474988371bf24edc97480a104164b5c0b693af1ff23d4c8f05387a7ce42648808835108200dca1c883b270e304c4228e2b0f2e50bca88826b04e2211c71985431f822d2451792c3219a433ca678e69299a2a3486b8a7d150e3edc86c90db253631b45ae8a43107248a47df8c430f2252149ee844f015a07bc70c95bca7bb2afc56689ab27ba525c73a9577106e26f49608e6f24d642cc5b494451566445488b90dd299639cc7c090e316a250d488c94d1174a439cab0911d17422ee45e5831b21de43046858a92a1833efc85e8bc71c963f1c72c8b9721815586951810d2ac14e1e4238639270e3a8c2af87909d47211c40b94c309b6476a749c83d1bbe3a4c0d0929c9d2720f43ff8ddf22ee476c94e88371bf204641058f770b1a3a4c3a590769f6304dc0998dd4a16b42d47c04eaf907a109481350098f22560e9c38e06a96b04dca5a5565aaca30caa1cc841006e4f9ca1c942f0f2d35861718d60a7f315b42f34d619d1e4e0ca9452b989a2476aa74cab329453c3e7879410a203211c84c883f107204d4880883503de53a40ff92b9107e07fc0f7813523523c5c6b08e9ea573212440692b9107e4fe4ac1883720123abaa74d099107a53a492e883a9ac320dc9708e30a9d3211c84c883d102e20fc41a81ef220220e409a8f17106e1374a748d61089e02b4acd93a525063ec42a28ea29d7321143d186251e413a8ea8c92649ac31c6484a54e9a2024f9ca749101213220f441a88391e2e20dc26e883f026a38c4227883b2b364a0c8ed884703de02b49d29173241a05c49f38d611d463ae499f54e9a4fe2112718c7190e621c327a1c83d0a8a15bc8435101908e44044249099101a20ec3f89000a5734f3495c92831e8544068808841107e20e409a884721324f9c227883503de46a405680371e2e566c74f883d106e06940d3883b1f1a05ac0b8881709ba4a74944932f26661514a178de30f2a1cc4931958b1c614d0639791e0a67f18e4a605429a7ce1e42880c847213244044208835006e20fca14819d267d4406424880d20021fc441d5429a13220f4a149101107538c641e92891fda15146c58dd6a853212441c88351e2e426441b8841006e20fc0f7883b107a13744238817107e04d4a1492e1274a3a7c944816b0a8a46849319387108950a639887069ab31cc4a8f5103aa32375a781cf031cdd49f653e90b4a8b71c64388515d8e62498c3864e499e723922adcc2631dbd41be0ae886702b552ce73494cc9f9700e47e553cfa79e53327f7cb7d29a14bfe75e8e28a6473e3480355bb9d0e4deaa92c44f2a4954e69ab8e06a68f07bc09e949e9e1f3c3c5594fd386460a6a6aec839148648a47114ce799ce0bca76cd29d24a93f5642083bb03de563ca4f929cab03274c4e8958123f939267788e491d963f547328ed91ced4cfe41f81ef27ce545c3cb8791285e521499f8158aad30cac4294fff9ffe2112ad4c15925d656a27ffd03b110e) (ReplayFast.packedGroup 6 0x435c86c8b5d16d243744d5839907260f241e295e70d7a2a747e08c230d721abc63694bb175647f44208b471f6a51145a894cb16ca4394ac490ad176e44ac924883f27aa4b5405681f92ad24f8a924cbd32722380c9248a4303f205acabb91a12a92575c861936b1da227449af919d017a41b2768d3bb24423b42924c839106a49d441b8735249141b6733906ca3fb20e441a9275106e1cd441f83892ade00dc9199248ab930a04ae4553f998e332c91254b996fe532a7b6c8490d72579aa08d4751f8220eaaf3d50f2201353641d90b11a9938fe71f8841168e579c1cb8c43158220fc41c9229152620f451792c3219a394441d8a7d1f82445454590d50d5e1ae45508e65175621246368ab71486113ca3190a3149655dc960958d28225524aa18b531eda2daca5c90dd299649fc8568bb7225643ac5e993911c062114609915f251a305c9b590c3184654fc6198c35070a0e1c41a8ac1245228bc78b91fd137626ac7114e3fabce20fc88a86b91092113c560883d10763f045498a2f2586433453e8a8b15422adc85188392452579c88a8a4314965634543933d2a864ee435c884928c655dcaa48b531eda394486a90d916d64374a6590b9107e226c1cb8e3f17a61ae463686af175620ec6218ac1108e308c78f94df29a20eec35c88492bc620d2a68d27f18222d24a9f8f7f2b125344a094e3f9072445435c8849108a0eec41f889b2bc620d2756cfb51691578e41f813503de3c5cac3883702d61cd4af18eac9a9b3f04a3a55e7958220e49148a2f28c639acac6883d15264b0c8668a8d1542487c85195e70d6e55dca089543277255245a98f6d1ca2435c86c8b6b21ba532c41d8a430d7231b442486af17563534621883f026a211c71f88391a9a3fbc3cb942f2b5620d271fc841168e52e48568bb721d644ac71f8845182643bc7e38bd30e0257944389273106957966118847107a20fc09a95d7218620d472581ef24ea566c0568f792bca457c41b93a52466578461580311af243e47b49436a4e720fcacd901124e53f1e4208b47297242b43578bab176e43ac89590ef18461ae46368839152620f49c8915f1f8e30ac9b590f9286e1abc5d590c310763f0453e8835186630d41c38385168e2b049148a2f24ea47f44dd89ab1c4538fe420883b11ca1ffc8e887a30c4a40546c38e090ade36a471f877d22d6477426490829fdf20d441e8a9310723534af38ac128c655dcaa48c43245228bc735958d2822550c5a992c3219a2a34550921f21464ee47b68b6b1ca2435c86c90dd29963fbc6918fc5108e3c7c5e98c230d7231b442486af175657ac6088f5f1efe49fc5a44d23958248a451794631cd65634abb94112a862d4c53e90b9258643345468aa1243e428c9dc8c431ca2435c86c883516ba2d9442394df10763c7c5e98c231eda2dac86e94cb0d7231b43578bab1582348c93a88370e6a00dc41f81ef026a46840b5920d25c23802691cc111a462d24a09953e9fdf2f4c35c884910723fbc41c88452bd620d27f7c84507761ae463686af175620fc09a8b5d16ca3fbc88c8b4923be1cd4af48835030a561aaf5c871077620fc9a3956f034e3aa493951df906e49d441a4fef9826211461188471fde42b45db90eb2256477aaf4cc13108a308c4238d23186630d47b4878b1aee4612af3cd4d22013de641f80ad241956ae41f81352b5555beab7883e9a9b20e441f81350796543c1c4878d108e1adc472883503de49d441b8735249205acac3815d10824b9caf28f8d03de04d441e883b1a9a1b443678f792bc157969418d8d2b363802924d2d52492578e9708e00abc308149239173106d577e6cd8feaabbb4d94ab25401a3424baca0051e7889a1ae44245395a72a4052939d27323cd576e13a8edeabb319a482d55d796ba3ed4a8d55d5a17620d273bc26f2a0550f6861943cab332a1c99e51dfa6f24e448af8fc718564dac87c90c323be4474acc8c3aaa932a4caa4883c9d973b2c73b55d389ee3562ae8c0771df9573e2128e7b082957367a98f331f51572e70c920aab9309fcae253d184fe0c7470c93d0a06f211408690371a3a056aae3d2830af64232aa2d545186d488ea73956b2445512616a9448ab8b20fc70c959aab8739d486c4fd3806e3f4aae0cebd0c724fc2adfce97298d512619a93189b47368c6e18efaa6570bf499553678e6a17fc8b991849e0313dc78051859d2e461424f8e98a9bb2f1c725520b813e482a9c0c0a1270156ce9dc8b689d9f068c76751d98de247629f4c73727954c863f69320aa9b45e46eb51758fda4c4298cc4252631391e2998f20aacf20f421281a12acd441e2b691dd212536c67378f0ea4ef49648bd93b7253e3eb2751d3272183186c97e50bb908209bc85d4e5b8ada47742cb4e6d9cda396aab0d2eb2009537e42394df1af551662129458a9a33f145ae5435a67a550a6d6c9d31b5a2742905c1ef026a482a739ce5d217d445e5bf94cea53320fc09a9298a09700dc191904a9f3b38647ce519d93a646744e84e55907615dc72a5413ab123fbca099119266251d2aa4c83b14fa3f04aa4532b86060be49955115872e4402a4bcb47297156f6397940ca77b4ef442253dd9ed230ea660c83702b24b449ec816b02da107470b8e8719ca3302734c847102e18e483850cf883a4b3aa9fd0ad2a7d443e8b09326a573))) (q (q (ReplayFast.packedGroup 6 0x4a44a7d91570d7a4e5aa22d445108e57640a88149273239ec8de5399906e0cec02285570bd652dc7c6939900fa543441a539982a24af41e58fa9273234a488e55d9a57a0f2c1d2940f1146210438c88352bb2506c41e937f21d544764208719223952de0a69006a88b55bc41d543990764af4a1c834b108a1ffc29c87a51e4150e619982d510764af41e5855728720f2c41d85eb05aa46f427b8f3b06664af4ab783a7106a4cf48ab919302723c940f681d5249a52349f15439906e0114a1c8847288a0b548de85eb029a53ec0a4814d106e01142ab83330dfa401c41a8f8d2a0652dc9be5445a3920e94a0783ab11460d9441a941b2702028441e832126fe3e449f994bb21161084a965439aade20ea6dbd1bb06460c7a79dc3a5029a53eaab7c8450f4a1ffc29c8f20a21b15eca04533789f64cda957c73109ee38028c3ce7f230d43ae7c88e412b213ea60a88fa8a23b210415c86952407480c420511b9c0a387282cc5eb200d4ef641b92cf10a607f49b8537d9082011495e83cb066e4df46949037117e4ef29bec8411baa1eac0a8937d20854ef642083cb277a4162aa4d2292b19390627e93271c1241eaa0dc837008a082ca0d5037a06e2102ae6c5f9200d421e423867b0cee41da83fd07f210e236c41e503785721a5482d54718842214aa51ced70eed3e4642088e51f223822a46c421291952062f5945320cd40261d88f929c2317fc7085421884a5082687c8371a1e402269dcd351a760ae29fdc83701ca4feaa0dc8370676548a9ccc2331fb63ea60a48dd4a77b011419b86950571426e2bd85eb267953263d194c89b6329f45438db11075465e41b80e52745565641b80a1106e082c040833525c54cf683388c7200d468e0ee91a29c7f2acc73a4d679c0e1e4288ad42f0f2d579eaf39115072e4f9c6b38e3ea0ef41dc4688ed2a22b4454af3531f907a205c98f4cc18b823b726f9ce072a62375a6b3c6b70d764a126b1c5cd0f2154de3d187969edb176c3c851fd8d6e1aec70387909aa71adc35d95d59c0e1e42a77c0370646412276ecedd1079579eaf394ef27ce38fc35b86bb1c0e1e42a77c38929de57546a9884529de21048fe93e71c7e20f441d856d1eda543c35e8839108e0f2444986af0d6e1aec41a803707260e6470395371f4e54c46b18d671be610743cc9327211a1e6c3d08e01270e3c4c39a8cc10bd217e40ed90689aa753bc7b6834b107247f4a8786bd297654de42083c9078a224c1cc8835235e00dc19383292a6e214aa77d50f27ce38fca778845072647f441d950f0d7a354c99e883510720f2c1cc839327ce38fc41e856d1eda543c35e88470d6e1aec38087051c0e4e1caca91970bfe4fa49b385e72a5646ac2f485ed1c122024250909aa32f4f541e483c5112620dc19a9197277a4dec9f1832100fa060ca96815d1e66042c7d48ebd27314cf6609883907963ed45ae883d10763f045498a2f2586433453e8a8b15422adc72890d5245226aca318e6b2b1a2a1c99e8e7521b2438441a8399072647f46368f6d2a1e1af4611889327ce38fc5e986af28362eac41b89bd24d64dd4a4090b929464ee45b48b7f299651c441c83cb1f6a2d7441e883b1f822a4c51792c3219a29f45458aa1156e394486a92291356518c735958d150e4cf473a90d921c220d49f38e3f283620dc93589bd290242e4a5193b916d22dfca65950f0d5e2eac5e98c1307320e4c8fe8c6d0d7a308c4238893006e40dcae69063047e3a1c7208abf2a92290c5a9911b16ca4474ac48ba1218642b45dc936b21d644ac60b93792722309c8af8c2b21f248ec863928b1f0630dc6198c350f164c348918b97223d573641c8893072620d401b903707963ed45ae883d10763f045498a2f2586433453e8a8b15422adc72890d5245226aca318e6b2b1a2a1c99e8e7521b243849f38e3f283620dc93589bd290242e4a5193b916d22dfca65839926ea3db4a8786af17562f4c60991fd18da308c42395cb157e55245a98b652b1242b45db90eb22564de49c8915f185643e4521911b223a430c9b58c17184e48ec9458f83186e30cc61a878b261a430c9b590c722462e5c88f5471968e2d445b29589215a2edc875912b26f24e448af8c2b21f251c40f795cb040a027c8ac90631d7a08fc743957d2b9a385aa38cfb516ba20ec53e9229145e518c735958d150e4cf441e8fc11526520485c94a316a22d94ac486af17562afcaa495d721864dac8638a43244153be9f386b70d7653ba720c8372b0e081404f8d9782da385a9b3c83d0ada4d9a93ac18925d147f635c950e9edb20f441d88490fe24f9c71f88471092160c407900c9cbf20d44d58e5ea4db15cc9364e3f9c7e20fc7b691fd089a1e428fece3f107247f41e58790a3fb20d48fe8845108e20f4a6f95e7107638fca988e090d6e1ffc7b686bd107220fc09a81ef24ea499441b873509423fac33f8e130d063af401c8d9723ba390442094711d720e2497392ae9c83365c01c883f03de04d43298e41221a17dcab7883f03de04d41c983991e76418c0b5943aaadf1e54a1787a1261655bc97392831eae36dca1c51fd9c7e47f43c8553f999254fa8fec389107220fc09a883503de456441e83cb24ea54fca7389bb158248a45178f6d28c639acac68a93258643345468aa1243e428c41d8a7d150e4cf4aa193b91ca2) (ReplayFast.packedGroup 6 0x4e49ad93f90bce113470c88371f1a027c0f781eaa72f20f4a0d915509ee11347f294811ada4e5aae3c4f72b8e13dc41b804509f64b848c893272b0a3784af155c7867620daaecd1f50d52387aaf1c07d1fc5464e8c9884910761ae4a0e55ab9d9245b28c9c835232656ac41d856d283620f2ad5d5ab23264a0caf1834b2bb20f2cae386bd09ee0b5441d85eb0ada20f49de884120da0eb42ab8fa7074a0af416082bb0886113421d83f11a023f940168f8d1cf604647a353bd8e324252ae3d1932506578c1a595d9107617ac2b685772b8e20f427b91bd0896113421d93bd28c21554a6853bd908241b41d685571f4e4abc7f282bd05820aec7c684251e8e045c73c80792aea409aad5c14902a239ec8c995ab277a2104aec95e3075a3e9c15d82c11c1605240a6815123264a0c1a584f7107617ac2b68fe51f1a4d2c95795e3232620ec1a5844b23794d2e9a58f66ab5720ec2b6941b1079571e2b6883d0886108cae353bd8292054473d8e0b029a464caf193bd29a220ec2b6941b107953461a584f71fca20ec2bb9397089646f2a6ac6af29a94ef62f5883aa32720d48c98837107617ac9de92e1013e53ea9dec557277a534441d85eb232656acaf1834b2bb20f2c70a93bd29a220ec2f59429232620dc02287ab2646464c19d8836a647561499180d1206e343a70ac841075a3e9c1d282bb058211341f2931720ce401c68c84fb1f1a376470a93fb1bc620f47508846a06f1c6402283cb26c20b9c15c82bb206e185c993925f1bc239ea9ded4d102a2052473d54d1907617acaf1834b0796534442083ad0aae4ef497091a31e754ef6a6888412bb2578c1d68fa705820aec1e5834b0aae41b441d85eb232620dc02295ab277a534442095d92bc60eb47d3834b0aae41b441d85eb232656aca5b8f8d28720af416082bb075a20dc022834b07960d0415090631f524dc468c8e670316343481753bd874a110c226843b200e3e349de90351c2a3a1c83182a126454ef615e8837008a105c73393bd259e349c73c8d1d0316472481c4d2799d6349c7ca4e15906e44dc02283cb206a38549b88fa31ba934366898d0d20714dc641b8e871bb201bc9b854d1907617aca149193106e5344970809f262e4e62a68c83b0bd650a48c98837008a56acaf195d9079653446a094d1107617ac8c995e30696576470594389a83155cac293231a8203a407580d11e4a343c12082b91a7e0b1417984211ccd350641b804506960f2cac2932301d203ac06890351d0e455c12082b91a7e3504179903b083a10849204d0f906e01141e58d0e9e4b1abcade50359a3a40d468a91c99a1a05faa1cc837008a3b7ca1c54d1a3260cec41b5399a0ce15447049398a2af1abcade4d1d9a3a344c0bf5429a852464c41b95e30aae0cdc41d85eb06960114aec95db287150a6af1834b08960f2c1d283ad108250a44235585a3ee561272dc5351cb5464e27b9193089a20ec2f594faa327464c27b95e306960f2c2ab883b0bd64fe479d9157107a0eb442094d12b21464e27b95e306960f2c225855705aa20ec2f5813927f2464c99e91570bce472441e8f251f1a492c0f6948d06664f8a7cec2051f394c8e41b804526d24c8c71255ab8aae56aa9ccc7190e1156aeaf195d9079620ec2f595ab089a401c99e9067106e20d4022813922364e641e5883b0bd656ac226933d106e011480381392236112c83393171fdd4e6642083ad1f4e4e2415d93271bc64e627f7cef31c123fbc99355ababc60d2c8e64fef8e3245e433b8710a2373e3488d5473a8e6431aaf1c84726de21129fcc5ff27f1523e27b948eabb70b4caed51758d7245d2a68c6b9213d41b61d482bf1f4d467619982d51b6d4e061918e8f27014d7e7408ddaa06f011419d9036a4c349846ea4ed1898a3dcaab4c20d291948d68fa9234a677099c99d87109dcf3b9c42052d58ffe4f92924c4dd10794df629a9106a1d715149d44f61909215ec75253e5908a1ec49f255d9abb2212435c883b283b21242bd87f11ff93c266118f08a7df053422883a4a23b06346ec539f909215ec9cf5585a6463fe2aecc5572bb2099c13c9585069620ec42088350e3217ac88e941b09ee4fbc941857b0aee42549cb909f089a3f929f7c27909ee0d2c13388410e32425499e92910d7a479c969511d907617acaec8d2b04f2099c4208835107a15b41e5911d106e011419d9439257a1c649018df527de027ca0e8df9108e3d843368edd0ba638029f7c837067620f42b685eb200e3e342fc86012a1a38746fc8e05108e4fbc7605439906e52dc7d48f8d00fa543288ec56d09ee17fc2f35585908220ec42287ff0f624f92aecc5570796576441b80450676561488e8d3b2872113441d93990ada20f4a0d8834a73320dc19d80450bd60f2c80391a3106a3e34a86807d1f52343a88ed2bd1a5208cc88e5585908a155caec883b2b0a15b441e941b10695616aec8837008a50e4226883b0bd6419c8d19585107a211ca98910eabb313dca1c844b2add34b63cf8798a69720f4212807f1d0a4d2c08b95751bb14e5e70094610a1a4632ab7c7351c0151166ec8e79007a0ae2a1cc83b257a50e41a588450ffe14e43d28f20a87350e441d92bd288a0f2ca1c883b257a55bc9cb92830af646f48478d2d05ba0d947d483a4a72f13dc2ab85eb1e76228c1b288412b22)) (q (ReplayFast.packedGroup 6 0x50fe39a8e011085337666e8dd89b67112c42186b9089a20fc6d99245106d36ce421844b0d7236cc3848719089a50fc41c8139106a210401b83b10fe2211c948883f206e0ffc1f984010876110c89b9005108a4cac04d914924da20f2995c4430876112c226883f08020fcc1ff9037287e4a4442388430d7236cc384871910820ec441a8037027244dc80288450fe24cac11a8037257a20fc2bd8ddf26523dc494f91431aa24ba498b8f0b26394cae8a4926d1079401695e883510861fc435c9175107a3f3c901811924ce37547678f71253e41948029143265638b26d9c44b287e4af441a88430fe21ae44239291089a20fc2bd903707fe0fcc20092e109ee4b1441b93111aea37849d9883d101620e409c8fcf264638147a993a9281a21041d88037226e37547678f71253e3c8c38d87151aa221146d992f31ca9354611a91432801351e799867ea58b13f427d931c9d37180c74d4fada48a15742af8eb2a63b375c75990a69c5b34d484b5291889a20fc2bd88470d8a4bb43f88842a6570c0499552619fc649828acc13922b13dc603791f0a86721141d794331089486e90d8836aba320dc07295d09d6b01f4828543f889a20fc42186b90fe250fc9888846a87f112c226883f1072210c35c943f106a50143848eb509ee4b841ff83f3080255cc991543f8896210c35c844d107e491441b9555072a0e3c41a8839027215ec81b83ff07d20fcc200843b088622d4a1f8f7125c2499c9488e011c5a1c2498e88411ea61ccc38d807719ee00dc1778fad258a351c17f8cfd03e64f64814885325f237c46a88cff23ea3ffc7ac906e9ee350fc22588430d72113441f9245106e0e5441a87f1107204e42bd83ff07e610047b888430d72113441f87f12622211a7b8c83d1f9e480c1058119108e3dc4ade8841006e3a2c96292511bb234dc69f92ed212d56f638c95bd2ae64c8aa1fc44b10861ae4226883f248a20d43f8883907fe0fcc200912f287e348475a93232622211a7a3c1171e8d40de81b88429eeb4b9c29c815ca00b15ec97490051eea4baa75dc7ef0d8a4bb266bc83f0bd217e48344f31907a17fc9445037907640dc79892bd0d7220d401b844d107e08cc42287ed045e34ac6948de307fe0fcc200843b0886335c38d8715225a3aec41c8139281215ec99385330fce337ca265409908e20e441f857b0fda1ae4a0491750ef220f43f38ed51bda17a48a79167106e425c90180811a8e33948148cfd1ab63764429803b1e363dc275dc835006e21143f683b11bc63aea66bc44d107e112c35c8de319ae112c35c8f31206e08cc42287ed257a3bec694853320f23e543f6844d107e15ec35c87e70dce0ffc1f98401212e0c0c98a9175108d4c56423930f240620e27cad095106d335e993870899bf1d944234db3908a4c9c29990789d7720fc2bd884529620e8c83c93131d76055c299878d276e4c9c833503787fe3cc4694903707e6113441f844b10821c6435c8db309ee20dc41d87f12ae60ba4040883d2622211a6d9d291108140de225915710813cc622586b907fe0fcc200844d107e20ec3f888351e621c648ab94a10e1255cc9709037108d3cc6225844d107e1ae441a883b0af61fc46628de319860fa41f9840110823a2ca028709108e13dc993883726223cc4226883f08961ae441a8cc51986210474594050e1213dc41b883b0fe2211c988883d010200dc1d89045287e36cc41c8cdf19ae3baa6d9c44d107e22d4225840107fe20d46d9883b0af645d441e87ed0d7233146f18cc307e63e5422586b9089a20fc98a9175107a0ffc1f984010e32528441b957301024c64ae38839205233f4a144f9590823e5474593b7280a50ac38484f7264e20dc299883901023d5c90190e320513e5641a883d198a330c4208e8b280a46bca158709287e13dc41b88390102480c8148dd91d0e3e52798cf3125ce20e47e78e05289940de9888839264720dc41e80810416480c9715429a40637627caccf51f2936ce886883a9c93308c60c8c27224a30f47244da19b4236cc6ed4e1f9082189442087a30cb55766aec86a71c3d49b635c926c99ef33dc67582ee99db33ec67682ee9e2b20fc0f78f14a71f4aec9c75549a19620e45218a4b2a91487e54392b71546487a70ac72f0c7219fa7b3d3b72506075c8335159875e45629a5cf190f5605726a7cd4f10893c3e41a8841006e4b5c8cf50afa8c6432c525958d151242bc787883a9c1730eca68cf39251541b642486b91ff9417e94f905e9f4b20dc0728fa4a77b2a5485a4f7b9ef630caabcc83700f655e2af1c837137a49ac73855d7968e575a8c4c8430d764622ac2c2ed1d7a1f1c769511d8ada453291bca5514ae20e491b911c9a2737e42858ff89a3f347c6899024a40720f408b8fcea5b721242c192daab8f203c91f883d010234e2671d1a125a2338a79ec8490d8a3cf299dc6850c96429a9cbc2ef1ea619fa96ac185007a3c129fccf19075e509a9aec71b26b946668cc83b10749464e8c98267108220ec9fc8f6106964b529fcc83b27f2464c133883b04f2210441a8719272e4254a0d883d0e1217ac99d856d2b8e185c3369202a7f3212435c941ca6b71fc498852d5a5aa21129cbd19304f2099c420883b106a17ac13b827d0d7a1ae435b86bb23224e5c8c986bb0d6e464441d88350bd609dc13e856d2b8e) (ReplayFast.packedGroup 6 0x4d5c9f38790a3fb4a7466a8d05108e44f43e391610f2247f470395591bf2427441d5559907204641778d392ab209241278e4d1ede43fc71e910119ee4be48a18cfb20d538de3cb87c7108d3b1e76387c7108d4be697c8e37208133de67b8e389d6f00dc8a253578abe381c2ae8e0926ad41467c685ff1eed3b1e76387909feb484c8f7883906360c747fa9051247e109442387c70f22521475b93490abe3accad58f010fca429c3698842a0a347bc7fa93d710820c6c9098839063a211c71687c70f22521475b93490abe3acc7809427285e09ac1388311063220d401b883b0af641448f79213063620e441a916f1fea20ec18e87c70f22521475b84f70af6453c9a4855f1d663c0474d91b325f620147488842a0a3211482895291ec2210a828cdd51bbe01fc82891f1263a4a7c42186d328024a6c69c91429feb484c18d88371fea211c18e8311107238cc18c831b23de484c9eb884104ca4f244228cd9106e082c8b6907119f202047fc8f330f8e57047168e150f223a541dd82ef1a7252143808d431bb2450c086920302b64b6c1459038a2db211c3e393490f22157c759916d0af620ea9e4d3c9247e109442387c7284e4d243c8855f1d6656ac800874d214d4f2641c8837041602047fc8f331c6633649e487c7108d4f263c8855d0abe3acc4238e1519da34e46ec9203279220ea9ebd21323de20e4188831b06320c749eb88370102082c7fc8f33008a4fc47fa8f07106e211c3e3942726921e442af8eb32b56520499d4f079e0e20e48f7921327ae20dc18e831106363fd418c90712906211c69991ef27ae20dc41c831d0622082c0408ff9008a3ccc80f83190f8e5704a138e150d0a19441748d392aae0a0aa41c8371c66082c0408ff9008a520c799901f19f2211c3e395c1284e4d2470a867f0d0a1e443258fbd0e021c0c34686930abe429c6f492031bb6375c9d5883a9e0f211482b8846aaaf555c7838284a0e320dc10580812052071470288470f8e570487d9070a7e3484c8f7831b28fe211482b8846a7af484c8f7831b108e4f5c909883906360c749f891ef108e46949098839063613dc6fb911323de211c13a827b1a16375441c88430d72524ca948f611075444e39a87c7284e1e449a487a70abe3acc8898f011d9220d438b916f279a20ea9f8c83f026a3ada9ebd47f20ae21129e0c8450f46210c38c8e090c4a353c3bf8da2a9272114a49927f0fda157c6a7875f0ec24f049eb4df78e6e1f146fb51a58f7e4692685d1ef1a160c44421855d0abe3acc6ef95d3208e3af4a2c8f611075342e9f38790a79b453c7cc5213a3de20e4188831b063a484c6ee82711082407c42387c7279a1f1c9a493fd10854f369e68790a42747bc41c831106360c6418e92131bc609d4698826b1a66210468593f123de484c698826b10820c4418d8cc521424f32662d1ef1a161e429f8c84925a6109441f93f11086500c35d8e070f21407e80f8836a7fb3824a0153f19a1620dc040820b27e23fe47998e15108d4f36a4293cd1069342e3e38846a14320ec8508de30102342c9fe8cc510861e44362855d23d5342e7b08842a14320dc27b873521e2210a719ce33106d484e909883f107642840d08d0aa14337540d190a09a173d8442150a19ec2210a8f7c83906360c7413f828123de09bc4208279050209fc41c831106360c6418e90a1109245546858425235a0e741c583911e5a211479f807f20a2211c8e2929f2642331c664883b106a210c894871927ca18943578f4d05de0614018930f201d4c8642484251e7e01fc828842510864a7c8e2884510721c643128f4d22521b9467b8d392ab237648a1824f022e4be478290ff1c6d47be41f921323dd403e975901899b320dc1058cd8a143428441d91ad10861ae4a0e54e38f8e538a850c31d06320c4441c826f1082428480788429a2f1f1ca6455ab9d6656aa807c6b90e323c0441b808104164dec66c883b0d7204642bd9489038a3ddc67c900f1f66345c6ec8d392642520c42250a184de2104140827f04f220e41888319063a44cc03f9051214220dc9bd9579041633cc79988351b0a210c41d857b0fe2417ca4495150e063bec97688469df738a47de82ef1d7a37a437d8efaaa2b20e441b820b21e24a4c99586fb27ce545277dce970d0d522691f84252911428639a84f721e2210a981c52f26053e667cc90a0a90318ccad595c09a133b047898e9899ab34cc66a8d0899b320dc0408cd89a37210401a8d1aa92f525c4204d1b8582462a66dcf9b19b6346a8c8c83f2322520278dc22f285537b69b594729dab0d2c8e653bf908a30449df5125984630648928c27187a53aa67accf519d64092678ccfd19e240929dfcc17277d337e2bd87ef20194efe4238c231e3e4efa99fc7c7267d574e35795d299b73e6c66d8e1ca81313dc39a8e00ab7b1f1c3c84fe59fca23647c3502f911a40ba7acc7a3006e21027ffc3b12b0d33fe7a983330e0d41b63f6906c9cab17fc3e593e8aa9f212416a954ea5e720f48fa856d1db93b46768883a9c5b1f1c9e94cc5998a32fc73d842505d13c2e7a983350e15354630c92fca6533af431c82eca4db20dc07583311fb142be8579542a6573d4c39782eea60717ac9815005907a020481452fb8af64bea81bc20b27f54c0e981883aa52320dc9338dd5007e385a6d9cdb31075))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b744204ec9887a11144294d0b808a0cdca865599907e2b04acc9542a2273824a064df7a14639d4acc8abea037406c42254a5907629f46d89543294a067455f4d119a2220f2831c26d20c53a0e2258e82a75718048fa4fbd8fde350aaabc6bd05aa42527ebd0491f763f5a699c2a920394a660ce9298aad31114ab4548390820c8c9f04ce3a0924b5c671533b9b7607cc9114cfd907e17fc8344f679efe3d9aa09caa1156d52663d19498ab2f2d747da95969ecf3d9ca094cef99de33f417754818bf2179a783cf2d2011366e13c8d9a9e233c44aea555da44e5394aa89143006a4d140ac92e72ab94fc6421912f0d721c32800d16b20ed4b6e3e387969a8748fc212900c9f37045c0c08f9a9ff33fe405688349d2b4b9c8a24ff9a5c2380442150179e224c72695c49f1a5552667ac942f29322102989c035030a0562a58d4b12626405ca179144a0e336543445499a9324f226cdc2651b3545b6703916e99b3381c8f853c9a85e3d64822501ba02e233c80d4e338a7215a28f8c7a30f254bee2ae95309d37503c1d891bf1081402e40986030f8a402a909d213109145be3e38790a8df51bcabf5163a2c6210a7a0c1171e81339e1d683cb07494e4e118942aa2c720d4056809f281220da6cdd27f10813f9e6ec914300624cba794cf291fce366c6ed51c183e207aaa02c83d023251927b3d1fb2b114e6e9cd8842a2632d94ac4913116e556ae53e8e6f2663518cabb5487a90e4cc29cdc83b107e13dc94188410d721fc49cd8e392b560fe420381a1107204e49b18f67107e13dc35c8e39250620e49b1883b0272068c39a87f1229e1e3c3c687e7106a3c0489694050e36211c95e880b100a470474c86891e661d8c8b19149202d3d9e7b3909b106a0ec401b832321764e4c787901d25a205648dd83171a52339aad5c6b91076507441f4e3984de49129cdc6b9107620fc420939b0802101480488389c1730ac87a8e0aa77f30ac9df53b18d724ec297cd2630e1533de05092e10e0d3b7e9c18dd51cf608cc76f51018f8e211a71ece092af549560a2827324a943fe41b84f70e6a3ca2a7cc1cd21254cc67e09331107a3794a378dd89e633cc4a7c92889edf135437886e8a98f45cc8d58eff298d393641e93670bfe46aa762c0a9005a32fa7cdc8391f3621c476250598ada4162966ccf9204941de83b88469faf4b5c7eb918a9dcb3b949675599833a20ec53e9598a8cf375c3189466a2b304d4ac352c98e5e365e357945aa94b20f45498fc12949484e3f79212a4b300ec70b51d785024dd2aacd559108d4fbe13793ee9bd737ac8a15559a5c2556422691d7033a44fc41a50eb878a0f2442951d789ee475c41a883d0bb65564226883710762114a9890eb034e069492c86391b2e3a2c42084fb09fa4b226cbd3752b96378c99352c9a67255328ebd55921d6069c0d2883d24b2205c2ec85d3089a20ec8d591d7075e0d2ca0386390f8e4b247458d9710814b268759259107a20dc41d8e9309fa4c9c99c883526ea4b22a03cfe31f2534ae3498e989b2f3a5c3978688a1d755642268837241620d292cc843107a13dc41b88351076496489b8841106a45c48759326a4b3050caac844d24b213dc41b8835241606940d3883d107607bc10288430bb24b842ed95cb1e5a39ec6f193270a8a54c44228d971a5634c49bf944d280e4564a9f92e707c641bc81c92cd030e060c198833d1ccd365e41e8545106e0e949bf944d2bce4564973823120de3a1c6cb5259908620f42ec85cf075e211441d87ff24b23f341d888411d2e0ebc4228625281e1c6482d50eb83de17642ed93f72a6243ac9738845075e4b2aaacc83b1ec2210aa2cc181021a0582a91c837252237547ef8e869b1721041d880371f7548463499210a72b210438c93949fbf20e409b820b007e3f7a7f6c48d093a384a7facff52545492641b8f8d03fe49247f64d058f8e1e4266acd6f1ad64a163e39284a2635624a09869b16e147f67c682051fc946362aa918c9deb48fc6d38ef4a1e31cd48785471883a51c29ebc10d030241ba857c84925564e6a6becd7f1afa49ac6d68836a71f1d8c3af867e9c1f383c52a90cd258628bc44a8a569e33211478c87b89c8720d401c8e42a7834f0442054078ade501a88ec5ff22394e061329380a33b09948ce4ea38d5e3a8a9e8c28127a132fe65f938e9caf395c8575421a8422122883d107107535663578d58aa3b1ffca8e52d5a5aa20e281bd037106d426e84d883ea5271abc94954efa9de20d2708ce11106d40261339008a22b0ec488a504ba09620d29f4c60327d1400e8018844aa331ac4a8c529b8d664a6a909c849201a23a47fe4fe59fca20fa7b8c09b1ee138de16e81a7014a4942689cf8d1a2547b613d91eca67b4cf441f4ec78d7e4ab28bbc6b522ed4f166b793c4a46f332c66392369feb33446669236a3df0c7418d883923de3fd44248ec723de38dc909831b1fea51fc42293d7108209c418c826b22aa47bca56884310921094132883906220c1c18e942f23fa47bc909831b1fea51fc42288430d5e44c46ef8e610f221f1c423513190724f5c420827104d6484c18d8ff528fe211418c915523de0994421883510761abc8988849084a0c4494e8cd51bc23414423932726161f1c70a8639276e1e447998d8b2982514c8b39522a3fb47f46ef94591d7a) (ReplayFast.packedGroup 6 0x2a32728d0cd1ca14a5e94b8e6ea1734a5c85c4e6ba52e2a22a31d4631cd5397672e8e6aab0b56144234fe7826a3f9a673c26719cd416682c883e9dbf3aa476f55c991565722806c425201953fea7f88429b771ae49f94e1d9c3a20e2a41c27f29053a0e74188489a17342c41b5299a53220faab4c3cd2ad14f263d193c8a0db41b44244cdf99be21229f8c32327e14b963fd92e4a49308149244ec584d23b129d8d3b11091541ea83883ea137426c41f4eab909210940d182dd1d55430635890c0a82b35e4a0a55498e32382478050cb957e518c86590cd2a9236ec71090a3294e4c1a6a8c6c31aa139de2258e769e0b450c78254a7948620e441b89bd24d6529aae1d5c32aee155c5608a431c1e518caa48dbb151a38848518a7d243d55de75a8b492b861eac3cc87c7108d570e5218e0f296636ec80b95c328c655dc6d85017a966290c707930728c655da998ca431c1e52cc6dd8abf1c42428c9989306a5630cd49585005a146388275aceb51486383a75ace5114fa2a2c86b90db1d6a487a821c02d029609c48214eb5a8c655229f0ce8b27c146be72e90caa60f2a345448fb69fbf20f45498fc12825524611a8fa69b77394454690d6a8b30eeca2c556baad606440c98dbaa01b48fc8064ced906e01dc6768ffaa8234edc0f7933ca74f4e9ca63504b83de412a859d0b32821575eaeb8840ab8f2d745b292deaa0f17aca8353bd906e082c8f554db908208d4a6d8faea217138c88595b0a4c34bf49935433a8664982a08d411277957663e295d89b831414281867ea03f4f5c74352c5a28656a2706c3c91c194f0e89093c2a05740ac42193b3107540ae41a902b264e4b1480f8dc109ee4b84ae38d2110814666a879198ab8f1f5cae34d2190861f5c407883d106e3484a489405107152466d98837264239eca4888389a43203c406923f264620e2688c83d106e02041008d1125c54b166e0902b09ee20dc3eb8f53066a4c9c96287111a424af47ef83ed05ba210c983871922c22104422810b1d1646ba7efc4f7106e0cd4815833b258a4af43eb8d211ea61c449938633203e370441d880f0fb21f544058805247e4b847ef880f280a20e27efcfdf1ee23ad4421929f0e3245844208845075a20e48029203202e21047a48037207d405e34487c3202e3a427efc4f7106e0cd43eb902b264e378c6e0880f107a4b846ea88392922210a80bc5e90b86421280fc80f107a370481584f70fae4c9c6f19153107220dc970901f066a52444214dc1a056203c41e84f7106e1f5c9708dc10342068c99384fd1bc6454c41c901f2836082c9488f53066a34843e380e50e22405c3199427236e1954344942f10823f7c01595149b8320ec815880f107a13dc41b80810fae1f643ea923f25c24c9c6f188391f9e4014a0287c71c0a56f49628633284e46dc76985cb1b8250bc3a488451b420b747b88eb51d123a9c97385c72b41368642288371072082ca0d8dd52a46407c1c28f53207241c46d055159e9240faad0d5a1207136869738da0ab8f4ab4421559585aa5652815d02b2b8e2114a8a8533107540ae2ae95bcaa2b203c41e84f7106e1f643ea92e11072082ca8a81a305ba3ad4742883b1c0a3a242e5902aaa2b203427b880f10724b84ae381391b6621146f08d751ae21f5c3ec87d5247e545468b944d10821d941d88e8b20f20e9495e950f1085545641e8839080a100c79695151086524641b901f226e5242ae3d5c710864b8491f880f101a1f5c27b855d1bc21f64a0683af069636cc42192e1247e203c40684f71bc220f441b80810fb232ec0d182dd1d6a573c925929f08324c0c976813910714bb641c820b28ca4c8c9368e05067a4bb4a26540d907220f441b87c7281a0b5473d901f226e5242a06c83d027220dc10583af01021e64a068181022e347c9eb810d206215942b394f8a81b20dc10580812b2a4b8c7a98d21281a210489b80371d164c52ae3c55d2b7952467a99490a62b4f846ea52eda7b24bb27cac6f528494bb6973906ea6074c0c41d4efb9fae04348a24eb7a76e4b9c2b18eb69e9f20f4040820b2406437c7438f4f1bb1545641b83352645417e6d9941ca137155c84d546f9486383c72894b3151a435ca31957715123edc85190d921c2532c5bf8b69277236c4aa154ff8ffe53fa904d2bd0c4a42ea85ad475216a4824a3752f790764bac97b54818ada17a4a404d85a9da549a838d0710cfd33ce41e856d0bfe45ca96fd2df2b11368e8ea8da2aaf3212416a844b2115403e41b807719da4dea9c6c32903ea4e327a6c26f08960e9270ec0451d994d6e35c935aa687274c9a189d0a59b1efc3ce87989fb320dc19a8fd8a82b3604a0a53a3906e4e8c03a92cca73f2124359939ea05f40bc70e53e5846a3762705d15f1c154efe61190f3277d3d3e01d80e2997f37547f1802b197d4e869d08840a2ff45fc7a75001a002211a990d1ef2a053aae79f88b51d5545b66b78d6b22d947ae41b8d0b1a8e5432850cf530e6a54329efce0527bd55767fc8835013e1cd441b530f908a2efc5e0922729ce4c3c6f2955c99b3564435d86b719b13d067a0883ca91b0f34a4650df907a01e467790269f373e6c41c50dda1ba437c8fd8b68a94b29f490f53cfa8c64f3cabb94a4998b1cd4319867eaa83375473d9540a79b08fca158d3d212d42fea3190bea5bb)) (q (ReplayFast.packedGroup 6 0xe4c6c58f04aadb44c4ab64ea1908e210c8b091891a1f1f1ca6450e3a2c21f1c97d94c91ad638f2945cf83251637fc6365013907a15b498f9012a80b3fe489f4cff907a15b426a85bd210139c65499553148639c2977c33b25de33fa83ec5e90bf216e483e4db189f636c2719c5eb0aae38ca949d327252547663ff862523aa1c643578ee723b2460a721d4ed2025442625093fca02b3b9c80a95b12212390a72dcd791b02396aa2ad4751ecd57663cb95d920b535866b09454a2673cb4899915aa5634ac441b4d219ff63354857551f9c12547a9adc1ff03de55740ce81eaaa8715748574f039e06550a79fc8451bb6557c79f938aa6974d2cab85199a8ea3d9c5cf53b3907a205c8d55217a0ae538c90b8e06a54b3ccc70292a49ae704d409d8fe49d672a547594fd9a452556a7a3d1ed1ac1418609c8ce6a217175c3c84d9f9b2214046cf910b20c13aee2bd8ebaa9fb155c7f24f599eb23f0471f4f3fa47e3cfa7acd55b1eb13b5613c844b1da9374e6e994fc9a3721041dd883d1a3640746ec82bd057e3d1a67ac2791f2539d63e38798a0371dfc80d4d2d8aae34b27acca95153a3d6473a522d969248b2880cb51220139863e393d2a45b3fd4898922d2aa53fd65a4884116ca44c4ac48ff52aa5404e2509186a5fb1ac497e4eb3aab63aca99ec13b026a4cf295acde31c0d521642091ef2b1e08cc11a95292376456c8a491531bbe490ca424dff8d724fca880ce21299d33b642492ab28393d6653e9552a4d30dec4294cd39f4240927fdc7c72691391e42287ff1c8e382283ac03710694eae42391dd0b3a16649d5878320e94e8e76b907699f314dc80c500f9d160e9296cd38722893b3609c8ecc99f7458c97094fa9dd320dc03a80e51dd136be2628dae9a6f20ec2b685c1212534f60688e8701a6339481f8d359a6a34f48db4ce599ca34dc8db513b906e4a0c89d819d19f64a0c89d883b033a20fc0d0883700ea3d4c39787330e4e4b6480781a1106e01d40d78cf919de4e8c7fd8cd31cf5403e8128cd71072403c16a8e7b2812380441a92691eb1403e80782e919da334c8a99101108e37fc3bc877b1dae3a4495a901299f73a5441d883f199e33347008cfb0d5e4a4c3898835108244bc7438f3529ea398499b8cf499f720dc03a944919f63f6274ad2e11c02028441a50138bda404a729c83b0ffe394c7278e952105508635c87e69a7f2efc5e092271a7e1bec37b9420a8ef521ca3b51b1973e3f82759ca9d2a85510637d94409c1744849e18bcd1c9643bc7054fe198264f0c890936b179a305c7f0550f8c6641c2a59cabf107248a4a59955b2b56550a7fed02b1ff93a9e1d793d69c2b1f1c70a4dd19ea61cd43978dd11a713d667a99546aa6f210c6a98791106a54dc3cb8f59285e210c2ae884722c24c9c7038d011d4e543c81f8d3f1a6e46dc6fc909d10753ece2ae87929d4f3d4c1888706aa1f44bc1838708a05b061401e902ca6d355749b44ce78696339a8dbc2eb115e0bc29fbcdd71c0e4fda6bac837040a4bc28e0c43f238156ee41b83352b754eb69a18e22a42f18cc90b93ad108a35d442186b9236e1ae442083ad0696543c7538f4c997b32f48a98fb29aeb3b1c42153ada42e18cc9d68d751ade3acc8d890bb1069485e41c92171ae620fc0ff8db3029a06747f988349ae7485c41c8d7322c2210a6b9cd731d8e210a6b9c845069635d46b78eb31ae64c7495e8db31bc621049d99153034609cc8cc8842a767210441d8d751ade3acc81587071ea6491441b8de3108620d49d9935b1a42501493352179ade35cc6ba931d107a3acc90b931120561c243698842a42f35bc6ba8eb3107218cc6d98de31086485c42090e3108620e441f814d1aea35bc75986331ae6485c42087c7263a18546f18735198a41c47998835107e20f44078db3266a38647f98f8d107615ccaaf50e3906e20d441f8205029a44dc70c8ff29eaf1ae4a6c53c3a786210aa14c44b0e0d4d4e3e293caa097412c41a4dfda4d637f4ac690a31bee482c55f5447a88e4d4aa65d4b923f6532a68fc8411bb239e41918d1ea99f445ca6791fba3f62d9283fcec51ba9524642082bb29213ebe42082bb046a3eba96cd2e125b220d288dc44d06960e92840d081223641fa92cc83701ce4962a66c67120b5518ea3194cd148642fa817d02f1071550e53e954310754c56aa98a431ce5550ea2195431f822a54aa95065a5d25582a00c3bb28015086a43954a9d2b4edc74a507ba57a40fa79fd1c50fde3cfaa42d2bd0f8e1e449e98e07290a20e4319914320f641bc35c836906be5082746c77f22d63a342649064a063107c21192949a3f00cc8c5558da4525632a9dd3bb2a754bb639487170e254c0e91495529a2b3ffc68a931aa4971fb435c9310ab9f450c17a82fb27b1419642187ff20c9503653e90b2ab4339bc95b4ea7827220e26d0c44b1c0138be0228e2eaa2b189438c905a9b631cbc3638706aa5b0c84a964e0f846a40f2abbd56521ea4314765939d1e7230ec6118c2aa60f2a7471f4cf599ea41aa72ece5d299a290c73950059ca239bc86b8fdf2009529e7288e6f21ae4adc8025523aa4620e26fed1af1bf9533e5c094cea15b2e0485654cb9702532a86ecb7f21594ee69dc90dc9c434ee45b552c1a582437273acab51ce9550e55a9542a19b43345454e6fa19a) (ReplayFast.packedGroup 6 0x1fc46a1855d0abe4aac85794932a5248547148ddf1d7a411a676c8470af61fc4a108805101637fc41e8d4319da21047d68835205e128446087c71d8e1e446909349284e469470393db05aa46a435c87a7226a453c7cc8ec11bf2367c7b18f9520b933b6421857b205e20d467694110abe15749db933d1f5a211c67a8f33255642bc98982d51c0e1f1c7638f57222a52144224fd7906a00dc1918233021a46ec7eb4ced908e3414421855d0abe211c6768fad1e462114836843d088a20d467a857b0fe20b546a1813b006e0c8c82b935f23de467e0ac8187106a54d48cf8f0f00f24a8418982eea6bf1f1c88a4f23908e33d41dd88351f5a15742af884719da46a42bd902f2056453c3f89421100a202c16a92ab02763ccca4292ad234e3d8c7039427098a195c7914cf5907a37fc4215135a55644d2989c4ef226a141c8a54efb906a2104191803723de3bea671c835064600dc1dd949f2376338a7d6c8471a0a3eb481752d5830a4b549899099285e4af487e502f908e40bc36486cb1c0e34129f9c57b27e61fc441e8ffd19e9476695e944aa82b2aaca0a8aa899a333446679446999335dc6bc9278998f331c6649446a05f40bc41a88471e664ac441e8dff10853cde9f38f36a05f49148178f6110855036a068b52a05f3ccc81788429cc720f45498fc1263540be41a87f1108e40ac988883d19eb551c7a987069e0f445c7569100a0db3a5483688429e231f1c7885213909215ec9094cdf9092203c66f506d909215ec8365515aa2a2102899d58b22c2375a9cacb47292e3dfc856510da766344c6fd54a3abae447a800d28325c2076ca7d4e959d2a40041e594a3221a06840d18899106a3ccc9ca91ed22663b548a98f0719ea2104a17902f1cc64764421539590863a54a5188352812506a800d00127ce49fa817c1b5036e40ba800c843221a528c4239001250620d44208e950342068c7549156a0033a54a51941b1069528e41e94a3108e3a5467987c70cf2127c80052e58e3e4b92a51d4a3272a210a98dca7d216d477627b8cfca94720f4a5185ff108e33cc41a80371d2a4434941948f09ee44748a591dd0762339c98d815925ce0624ab188430ffe127c9af51dda946211c41e92fb0f8e45b424f91dca9473a5441a883729460994a8154a3907a528c4214e959086211c8b08e95108e45848869109250620d47998d03281212848f7915b22a6390c9fe8d711a1d390ea049157241204e4799915b0646127c3e39115006e45843ff936f21764074a418e431b724e2c7038ddb2822379c8cf4d03908e20d488691091e664ac46814e9590824e5468786bb2805455e799940922b6127c3e3911522c2415caea8e432b1d340e41b820b0f8e445401b91610342068c9418f331a061cbc8ab8db10d5e549c74a95832baa3b849c48ee91d164a94897914c9a0720dc10591610342068c44c87c725063cccaa38f531c023a5427d93f5264e3ba4aea9389226e3cb474592a522a639ec9e69142a29b3eec8a15109a212210aa8ed16b2a39442641e94a3108e4bec8868835221220f497d87c7229a20f424f84a123b9453641b80a11e664a0c41e87c7222a4dbc01b832325f64584993883724ee12746eb8ddf098a427419a95031cee394c6fc859b23ee4a7496d914b229a527c6815109908244249ca54a3908e4bec3e3910d250620d4a04935d272a458488a8037264e380433a87270e66528c9ab94811dae41daa51c4c5213a394c2d0859f0b72528aa52ce6f294a37da9b2ca43135620d485f8d5d2aa64d946be954aa3c74e4463691e29a0750bc98592d11a0638ec8818f7d03594e5642087a30c4a1c6482d866f10821e8c9ca8d830c4a1c648b29014a6bb17b43d0935ca3bb537c8ee85ff0ada33cc76e900109ae494a750c36b29294436886849f106a3a84423910d10864e8c92f884122c236229d1c8351d4221044238843274620d4750910d108e210c97d8d911b2641f42b68d8f1c66210401b8d950ffe3ccc24e87c722c24b6c3c88e09222a375c993813b098a4cdc84e90651bf20604855883710820c8c90280a12a1a34f477e50ab8f421f1caaa8e01215619d439994e0a74745846c4525f90820ec441b803725f636446c9907d0ada12743e391611c12375c99384c5213a39dcaaa87091c02394c38d86750e66167c2d094a29b1704e442083b1006e13dc35c93f11c72362c82292bd2716497a852c59b0b2d443642188351d42443442390a5108e20d488688431d424e8c42050a5908245846c4c83d106e3ccca329547264236229d1c56d106e482c97d9161264e335c3e39115006e537c9d1856d0ffe1aec84e90a529a6376c2d295631b5e35cc93a53a39c0e57543cc8fe51cee1e843008e010cea1c9c9d1510d906a3a84420803710863ccc27b910d108e502425087c722c24dbc19182d5222a514c6f9883d084a47bc8ad958f1c865754703813928224544787919f062e437a721d2bd09ee00dc3ff8ddf0d7642748b4850722d635cc8a59149296137ceac58df2a21b210c3ff883522ee1abc423910d2b0645bca0494ed1c86482480985331d1a51fc83c4d899c0a3d4c7008d89264e514c299944ca4ef1ffc2b6927729be47746ed84c91ca53c164208f05201138ce3d28e32a16b26ac85f88352aa642d279dd1371e0d497e6ed8de722864bda782c139073e))) (q (q (ReplayFast.packedGroup 6 0x436e5cb8b5d152620f47e08a2f2586394486a89ab28c639bc7ef94ef168e436c4208fb521c23b8ca058135106a07bc4239057108a54fc8bc949d1092304c22780ad245231b46218bab106e26f419a926b1bfa482c7d2945d279e559488b8b51176e2d948749589173e290c73195d71846382aa77d179293a2124a058835015a211c7fd81ef0f8e445409a803725a20c8c96b8fe7208620dca77904b108620f46f98845046a3f548b695489fab07bc9688fbb207e3f541888ce919c9502e423940b247a2104421883d0ada3fec6f2d5490abe3eaaa05cbab172e28bc96189ab28c62afc8028e6f1fbe428c91e8b4725823b8c5ae945d10823ed488b8bb721d2211c82b8c132452397caad943516a22d94ac4912b21de20d441b926b137a527441e8fc1152631b46218a431a9a575c8618e4b22be4a3460b8a7d27d552569db8835006e0c8c1dd95111f763ec46714f5d84d654429f4d56b25d148f641a8037157e210c8bc88470f8e20f42b68ffb222a290c6f98845247a4fa47d591dd09ee1cd4ac5911d0abe4edc2f68f5d1bae3824a4a8f01214e4b9c36986d5210548f65d58b97145e4b0c4d594631cde3f7c8519005245242fcaad943527723b8c7838bb721d220f44239179106a00dc3e391151be6304c5ae8fc11526211453e955328ea544c89590ef173e210ca4e8c6d188620dc4de8335014249ac7d2923d16923ed493d90c3223e392c8af928d182e39645df8bc10df6502c6118e0aa5d32efc5e086f727ae4bac97494e71bca441a91ecb9710862d745d593ad2186447c725915f251a305c72c93eb177e2f046638cc9247937ce7fd88430f8e15b4a4e88490f2245843ff916d027637ccaea9327106e13147138335014256a46fc8fa5228634d4a9b5179908e45e42ab95bca2f32e5c5ae8a93107a3f0451792c31ca243544219409137a39747378fdf22f22d1c86d88411f6a4384771884720ae304c41b922917a652746368bab106a26ac72f926b1cd62a7471f945d222e2edc874937914fa50244de8e5d1cd62a7442090571f6a2d1c5e98fc116ba310caa994e916a22d94ac48b9f1fc2575c52190b6a2f345e441e8847108641d44229163182628bc9619409137a39747378fdf106e08145cb813524522f4c7e08a9316ba52746368c43175620d44d58e5f2b8649ac92c94591cd6539c53e8a9d2aa638fca7493b91e0e3b8c5db90e517964de49c8915f251a305c9b58bc717662e7ca898a43216d41d63e391150ada45846a9935d23663db4aea95550e0e1314399907523ea394a8bcc83d108e290c55f8a2f258648a45e98a93293a31b46218bab10862e5ca048837137a397473790051fbe428c739955b286a4ee47838ee3176e43a441a89ab24d635345a995c7173e44ac9c88e0322f250244de8837157e2f4c7e08c4326fa48528bcc8412bae415c7f05215948648a45178b5d106a26ac9358d4d14fa544c5cf92151fc14df63e391151ff615b48b08d5326ba46ccaea93272aaa131438388350e6600dc8fa8e529b0317ac6bc8d8126f93c1e5ae95b31e0d38f642087a30abe15747048e3d222654543339178a42b48549b2502d9cf240b46ec5511806e0eec1199510a93b210c4238e2d293a33744238ced281220d48f690af28420ccc2bd87f11a861f1c9fc8847293a33746769409284220d42bd87f11a8642bc82b958f1bf24aac68253f9908a4fe43c88ec7269233546908f571c0d4aae2ae855f255644d4ada9538ab1f210401b832306660ba4152901d285e4b6a9fcc841006e0c8c8f6833327f2462cac79491055a0a94119941f288a38a409993d6a15f527466e8ced281209ec8574f57aa52377ca499134a15f527466e884719da50241328d05215e2102676d41b106933764238e2d19b9508616a82d9283933764238cdd027634129cbd329272d3376423857b19ba21143f7884328422014405883520ae210401b949d1a861f1c67694272692335469091b3222a1e84955902b1eae4a1426290650302476c8d49595229e21543968e991b96372479551db908e33543e39349255615ec690902b19ba21147ab928523b637e441a9057108200dc3f79115098a41946ef94270f4246cca1088051bfe52746a194091e224fcc7899417106e3d4c01f816502d217a4ab38e7b1baa3f3c89d93ff22993376421884719ba04ec6824cdda93a337403c884727f220d49eb8d010af61fc4a1088051016350c3e38ced284e4d2466a8d2120560b548d49595229e469ca94902b199e1fc46ff93f9106a15ec420948523de0c8c01b958f257a08cc67191bb276e46d48b3902502ca5004262931c99bb211c9fc883527ae3404423857b0fe25084402880b293a350c9fc8ced284e348481582d5235256548a78cdd234f469c3d38ec110aa1cb474c4cdd908252148f78323006e462c7dd8cdc9a0352742bd88470fe2350c9fc94091a0a3d8435c8837027640aca9487072b224fcc1058081007e4f5c7a988411cf64b8c174803724ce34a46988d00a153193c854514da29a558279bd5291cf535d609a88371aea3cdc80f549d907a211c6ff8842a95752aca4e551396a62d9496f504383de04d4821951304d63e72a2cc1ef006e516290acead24f557362f495cc99db211c7168ced1085524e6fc9540aaeb20f403c95752a82068c81450af84ea0ccc6ff883d0af6) (ReplayFast.packedGroup 6 0xba490d820f2b9e045415a90409f0320dc022833b014257441328037077656f409d93d71cf23e049f28fd29b371f1c82b87ff1b36210419180370f22458488a813b1c0e3eec26292c4a87b28bc9618e5d1cde3f7c55f90a3200a4ee4a919351107a3f045499229293a31b46218bab17a6290c6a68b531c4252e4a1e937d299950f6609943d1ff62f4c3e39351245228bc6218bab14fa3ee4ac490ad176e43a489593792722457c9468c1726d6430c7118b49222619f4abd86ff0d761adc70487971c0e1964709543d968e4e54a4b8bb721d244ac9bc939122be29f49468d5d2879533642087a30c4a38f438c94cd0f21548ea918557108e1f1c3c85523906a548ca4e884929de109488588452a9e4704a048842a383210ca7788370102548c09a910b108a458ca4e8849033a44fc0ff91c1084a553c4238ffb2a521f1c7ee884522c649b441b8849088e04d41dd9459006e4564a9a818727b2399c7b68845077649141fd82352b6d3db69718f531eda38027eec84122263d4c8508fdd285a3ccc73d93971a223f0c8a3510ba9de52744249523221620d48d494091085442e423905710821f1ca4e88492a4620dc88a910b1ac6509ca778081026a06740ff8425106a482c8d4809f24da4c2c8e09159088e51dc97393d9205207448498842a6630b54a048842a8ef415c42090751085548ea91855722de211aa7cd4f9204934fe54a8b5d17563accaa98b5122622d948568bb7225553965a4884116ba2efc5e094e51a7e1bdc5b89476aa47210c41a9523108a211c9988fb1293a2124a7788450ffe415c420803706461f1c8f784f70e6a1e446a9916d25b6458488a93c928a6381c80e92bd22ae45a46dc938b1c8a3a627d8d057108200dc191949d10920b54a778425106e4ac4aca95c11e6633340c087ff20ae21043e391ef0f2245b48b091150d0a04eca29901d25ee4eba998d3312812210a998d523108a4cc455f8a2f258626f472e8e6f2452290c739955b1f6e428c423905716924b045ae945d106e20d493589ab1f622d44a6588411e3e2f4c608949d18da310c4218b9726fa3c1c54a927d2a263c22889ce0109fa444a6f2cde50aba3eaaadfcaa9155650542e395beaa47548c42088470f8e2e5c55f8f0310863feca2493fd0abe1e42a24c84120ae304c3e38b5d1f6a2d1c51792c31ca226aca318e6f21ae39948708ee3106a527442482d5245253bc2128c6d18862eac41b89bd1cbe4ac4aca820b01020cd4a24926b014239ac01d8ccd2552451c7db956501da35dc851955128ba439488b8bb7179643bc61190f329a230ec6158fc322be2a547598e4b14fa2d445e395532ad93f0e2de8fc30b5616a426792869e072f4c5d58b9716ba548c4208fb5157e2d1c51792c31ca2210ca0489bd1cba39bc86b8e6521c23b8c41b883524d626ac7358fb72146517488b8bb721d2397c423905718264de4914949d18da310c53e8f0316a2290cad190b32262575c8d8557ba55a55ea7d8cabf1486395aa91c843106a00dc4239523293a2124a7791ef06460b541dd84251ff63ec47a7883729663eec8b693fca9672d7441a8847293a2124a77952310863fec21282d523de3ec47a78837145e26ac52190bf296648a455f8a95137629f485a951317564b0ca318e6f243e428c5cb8f07176e44acae193b92b662d4ca6590e9006e0c8c3e38c6d1886308c8b695491692462c6dc94872b024d94861911f1c96380ca9d8e5927d62efc5e0922728813d3e01b91ef05aa1f1c1dd8425010257040508335296a34e47a7928322a656ec39a951109ee52fca8f4fb1906a00dc19183bb0ada3ec441b84f723ba44746f293b72a223eec6714fb18ada20d401b87c707760204ae080a1066a34e4add8fab1f62562c95a55bbab764ef49eb810d0e0604ec96c5523957e28bc96194631cde29f490f90a3150e570c5e988470f8e48a4a4e884929de10945ae8c6d18862eac4218b97281220dc72f820b01023c0c9dc8f071dc62edc874952317562e5c55f8a2f258626aca318e6f106a29f490f90a32b8648a454388432812397c78193b91dc63c1c5db90e9106e49ac4de803717a6211c1dd8b5d293a31b4621937d1826290c9bc90b32a262e7c8958bb32722457c9468c1726d62f1c91394e522864ba409d95bcaa472a54611952318462e5c51792c31356518c737883514fa487c85195c324522a1c42194091cbe3c0c9dc8ee31e0e20dc93589bd17a61f1c5ae949d18da21246218e05148642cc6bd9513046a51f4a9b8c129af7308c5d592c328c639bc90f90a3172e3c1c5db90e9108650244de883717a61f1c5ae8c432166544ca3e912b18264e4482b8d7b1c0654ec5a4948728164daaa91cf77204a548c6658ccf29ca08d45e595372722304c701915f2aed548e0d19529084a56f49148a2f1356518c41a8a7d150e210ca048e5f1e0620dc935820b137a3fec5e98c430abe04ec52195231c1242cc6f182332132544c9fa8cdb28fa44ec6094fb189ee20d42b685ff223a452c6715245a69a491416d82dd106a3ec480f9290a9df211ca778dfd8aae56f28bcd2fb22da44ca985c1ef261551f65d58bb721d24de45cb947d1085502e9d690c2a1b72a4c41e8b5d2a264d0c6a64fcbaa7e210491394e529ce55448a193d70d264684a178fcaa9df53bc4208843108e3fec86d916d2a91)) (q (ReplayFast.packedGroup 6 0x34ec07480eb00fa061c73394329e0f3c1ca06cbb717964e448af8c2b187653ac61b8c27182e4dac5e38bb3173e5034acb52779bfa20dc42488351cee210419a80a105aa211c93b88452b82211c93b8849249e210aae0c83d2836109410580810f8e57048a391eb1086132438c87012395493e42292fb1bfa20dc41a8e7710821e8c38c86250ffe515c82d877b249e13f49e0524f908a4bec2b6884125ca335c9278f870abe4f02927c6011d8149de6fe8139109220d475392771086493c27d884913560b5441b883501420cd46fe844b249e3e9409c8ea7288e3b541a591bd075e39dc4208847245228bc55f84fd22e24fdc9938d0f25ce14b4609906f261a061453e95651486550a93bc83d084a5652927c837106a028419a8fa51bfa04e4753944710923b5416a844b069646f44d58e77108248a455f8843249e49dc8348d711ad613149db8e092a7e3f2cab28a4323021ffc89452779bfa0b54225834b237a20dc41a8e771082211c9278f8722e2381a927cdfd106e20d473b884108961c644238ed50f8e028419a8fa502723a9ca2382d5069646f41d79229157e3e3492c8a432aca539c8c087a30c4a4744ab8924f1ca649dc264951d1f3d460641b8e77145e304c53e954398464b0c72889bd1cba39bc86b8b471cca20dc9358e6b1f6e428c9608b5d28ba52e45d590e51cae2d444209597225643bc87988472166575c8618e4b22be30ac61d928b186e309c60b8e59172e447aa62d1712989419e833855f2a854d0e4de88372686544a706c4291c1951e642287ff28f245ac8c04e758aae1eac73a5343a68649f2a91cec51dbd37f64238dfd2a46210a895cbab225546de1b3835d2115548ea9191b7293a21249b4883523525022a91d369293a2124998884726d2548ca04502d90820eeca4893d7006e40b473c9225017e462aa91d523027645baa91d5230af255a48b791611c0d548e41a95692a4647b4199949d109246dc212949322de46dca4e8849084a35b4a918333034233bc08c8de1106a4da4ab495751a9e210401b84f70abe3824a6c909d1bf234e4828914322964d1496a9138a9b337842af8e092ad253647035493a92645bc70393571bc64bfa6a7d35d0ffe13dc93f87a31a9e47c48d28fb30f8a1d843bd855f26ae38242bc92ed229e2152abad52323da0ccc6b6936909ee527442491b7084a54a4aba9493278a47c2ab4c8351ada2114a91949d109246dc212833323da54a49b484f72aea524c9e293e70f21524e6ef949321394f167038de325fe4f12abac849084a0ccc8f695292aea4f548f795691082544401b83230776454c7d794911ae63e3468d4cef80f233bc8144fafa3de21041dd8faf109254a4ab48333084a3b7caba807f0346450c82790291abe05646928d5b087a0c2494a918a9adb4da48db8d6d293a212441a91a9281135b69b4949d10924cc4423936928124da46b6958b0ada3eac7038de309ee33f49db911d2a46338c8bc88449adb4da4ac58d6d0ada3eac703855d1c1213dc67e85ed229e527442491b7084a548ca8f90470c2e4bbc97691a50e6e48748c788550df2513a9b4d523236e506c41a51b7908e210c8db940926d146de8db88352a464da4a4e88492a4a210c42084f70e6a3fec8b6951ea25744ac8fd8bb6a15b2eac8748bb7172e44028fdd0dd23f642b28dbc84326d220f48db9179108935b66b68d6f0abe434a8dbd369107a20d42ff856d2a4613dc7d58d73229646dc9b4883d0ada13dc7d591dd0bda453ca91949d10924bcc42151b79086562c7038de32812338e41a8841006e0eec671826506463eea979c55f0aba13dc41e85ff0ada562c704951f25da411c9778737234a463c42a91f51d7a4bcc4048df9211246dc3b39304a6d3211c421883d26d22114a918837008a50f4a4e8849250241d48218834a6d35274a91883d106e50f419d9369008a55748fb8849026a01f441a911110823a74a468cd918262f4c51792c3137a39747378fdf1ca23f0454990d52452397caad8a9d1eb243645a392c124164f3c5a88e21299626ac4248837026a0cec02291f700fa44445a3920b279e2d4493589bd245228bc6368c4314864c6c9ca9497184651f2a46c83724162124102948d01d60cec02291f700fa04d416a8d4b27aa4044a5d91412a5a4f6405e83b5265d44460f79111293e3b7a74ed49d2a4620f441b943d06764da4022955d23ee37e4424843f089e111c41a80eb01d2081409a856d1d3a359420e84171dca35d49a682e52b223ac42e98cc09aeb212420e88371aea090417d9096a50321143ff88411a9e18943d1883d25f615b49ae871923e249fc94095d923a2157c09d87610ebe473c704954d099e420266cc8410e3220f42b68cd923e249fc3d1862525f64d742e88e412bb21dac3b490889b370b04992543d9086548c51789bd1cba2afc9148e5f2ab650d4a4e8849107a211c41a89ab106e49aca1e804506760284ae88d9b108a3e044208ffb27aa342c91f841d084256f441b833b008a20f42b6855f0276382495693f51c0e547c84e87330e4e37e4689934f20d203ac96785ed27b237c41e392352081342ea4e88492a4620f44238837008a0cec05095d11b3621147c088411ff64f543e387912a4620dc022833b014257448f6949d10920b542af813b1c124ab47038ddf213a37e4685904f2a82) (ReplayFast.packedGroup 6 0x430c9b58c17184e48ec9458c37053e4c94ab25387906a48a47e0856d106e4e1cad58849108e49dc912921f108a3cec5ae8abf145e4b0c4de8e5d1cde49ac9f48fb7214656ccae193b919ae3c7c6088bd318da2eac9ae90e30f8e290c7008b4913561c9c3998b511dae532c5b29077215a199c9bc8b732b1244ac9c8915f277e4dac861951b14fa42ca79dc8371bfa3cec6ef809b00fa38bc70091fd0cee4d5a90fd3871bfa2124912906116ba2afc51792c3137a3974737883514fa487c851954516925174ae192c10272211c1d887c724ee00dca9a8837226e3f04935922918da3804ad58f5316a2532c8568e0d1986304c4238f1f15262d745a887330e4e15b466b8abf25863974737921f214651747e08bd318462eac9ae8a431dae26ac9b290db20ee430c89586671c964dac5b98e03277648848798c2b2249330e6fe8837244a4e1c41a9137006e04e41d895352a8a49dc4248e011ea6383455f8a2f258626f472e8e6f14fa487c8518b4924523f04ad595c3258241845ae945d16a2532c8568bd324d64de45498b5d16a22afc9618e5d1cde487c851945d1f822f4c6118bab148626ac9b290db218644ac725915f185643e49d64e0d90920d2c1d8813904163cdc7fb8e0d22aa52ec20c8cc304da08cc6a28fdaa75b2d747e08c23108e31b45d593ad21864dac60b90c7184e48ec910928b198e33247b48c36aa8b49dc42390e3182649dc9c38dfd1092489483088370e321c2435d8a431f6a2d7441a95c321c22afc51792c3137a39747378a7d243e428c91481391f8215b4ad595b329723804399872719ae3a9c5e9926b1846211c5d594c513564edc2f6905b2a7e3dec5a9951329ce44ac872939121de457c8798c2b18762e5caa2928aa70f49dc4238841270e438c4225387968e48a47e0856d1bfa28bc4de8835106e49ac9f4938724ee2104ad58b51157e4b0c72e8e6f1f6e428c5ae95b32b2e44ac72890d71cca3ed487094cb215a2f4c9c88e03244a1c6438486bb14863804399872719ae308c423813918da2eac87194c5182626ac9db85ed22be551c7e58f7b185643d4aeb90c3172e37b282dca7d21654e1e42093870e3215b493b884719ae210442292e50c4a1ffcac887a328ae1aec35b8e0120b653246e387c51dad4e1e55f8a2f258639444de8e5d1cde435c5a38e65106a506c7ef90a325822a4c41b833b1bfa011442092250ada3f0493b8bd324d6308c09c922918da2eac753959127d2290c35d86b7286a39cc7038a7d16a2554c9c391fd1c42532ca3a89ab2a7e543485694971aba539c03b912b218655949c8936b1c064eec8798c2b172e51ca912c843244a2114423916126324bec9935319a6322d247e095ab16a220d498c95c316922afc51792c3137a39747379229106e49ac2b6884927d23edc85192c1210e2d74a2e94cb16ca335c4239225108a3c7c6088dfd24ee2f4c6368bab26ba1f1c4d58da114861c9c3998e571dae42b483b93790cce2dccac4912b2722457c9df936b2186546c53e90b2a10f4894422884725f6421c8b09326a10f4894422884926ba37f4423856d19ae368439387331dae421a98cc847244a211493b90e2a44b489442155ab945e26f472e8a7d150e2afcad59442aa8f29f485953e99cba556c5218e72a44b37f409c88351d4e0ebc424843b08863f0493b8bd3145e4b0c4de8e5d1cde20dc9358c23245231b455f8bab07424dd491288411692570c01b8b9714fa54d4543921f21464b0477193e921ca551c41a8dfd244a2e5c42095c316922afc51792c3137a39747378a7d243e428c9608ee3175604e4424844308760ebc9f490e5150e00dca9a8fc124ee2f4c41b926b1846211c6368f5306760cc45ae8ef71c0226ac94b944322022edc5e593911c0643cc98c8abf1f823974543929728862d44ad19130a6332e7c5d98bc726d64eec6158c3b29d630dc6138c17221e304aaa3ca432b56510c5a89101176e2f2c9c88e03135642cc7bf92df173e2ecc5e3936b277630ac87c91252246447c6ae8a932836551c21280811e6e4c645ae803b29b6546c6ec93592541443e97d910ea7d300dc9f45225906a20dc6fe83a126ea212493b8847244a4d3473d8de12af5489693b87191bfa04e441a8ea7109210ec221856d17a620dc93589bd1846211c9148a2f18da2afc5d592250e3237f409c8ea7075e10ec22188b50ada211c19888771e1655cc27d84fd0d6e382487193f70a8a4b9c8378185030e060c9ec8e6728e2355481992a707065612912d22525c2026c66b95910e16290c35d86b71c0e468cac9938723fa405c2f689ab0c02488c8518e571f6a438c3938c131ef651bc1d083970876110c45a88370272011470e950d00ee450cae793931a760904a1983e105e551be5ae95b328de43949bc90f3172e445ca065225906a20dc6fe83a126ea0ebc424843b088622d42b6884702723e9491284fb09fa45c46eb93f71bc24b9c837818722864e4c6ea807d26f6433c69c52259bfa20d4424884724ee15b41d08fa521c62e5c55f8a2f258626f472e8e6f106e49ac4d58e6b1f6e428c8658c130e3204e4753843b088622d45e98c23245231b45d58cd72b221c2c52186bb0d6e1c9c3998e57298a381c9dc93b70bda47f4771922524463dec872939326f243cc78383a1072e110c45a8837027201149788e2f1c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x38f4424844b281151fe41a91dd1c7a37f4424947f20120d541ab919d281151fe4248dfd1c7a112ca0451dd908238f49c38847108a458438c873509ee1c4c35d8d0ea9e353c44205387a70e210a6f2c56d0bfe452a9c3cdfd027220d41d78e3d108e4e1c41e8de5006e54d48ee9409006e2124a948425075e0d2c09c82d508963d34137947f2af21f1c1e283c90346399c1958db729063d6c1198ebd28da1a549b951dd909237f471e8ed52811379671e94091bfa21249c3883d1c7a21046f291dd172e2d747da8abf168e28bc9618e5114fa433486b8e6521c23b8c1a58139108e0ebc3e38a95106a3a9c6118c6d17560b549ea947f237a4f3c8d68b51074a1cd4acb83c5079248445cf933b2b7e2ecc8729413178e428ca2e912b1c96380c4208dfd027248a45178835157e2eac27b94030d761adc52194c529924edc609953f1ed242fc78e95531cb251d4a5151dd889650226f2cdfd10923b54a048e3ca70f38f49c394091bfa04e441a83af006e54d42b6884906960b5422593d51e9a09bc19194bb21d649c46f291dd014e5252ad0d36d1e394e1e71e88410ada379271ec843108e38f44228f1f182220d49c3883d28362d7455f8a2f258626f472e95a1214620dca538a9524ee2f4c9358c23245231b45d589ab1cbe3acc9dc95b31fee2d245a894cb215a4de453e90b91a7e44c49c88f1d26d6430ca728bc717662e5c5cf4ff7908a45843ff8eb91a1e14cc35d957a9c7b37f409c88351d4e0ebc424834b270e20f42129277106e38f489b80371e6e54d47fb8abf145e4b0c4de8e5d270e56848518835107a506c5ae9229109249dc41b8dfd1c7a44dc72f8eb32b66529c9dc8a7d24d62a544d590b902720ebc01b9535108e1f1c753808104162f4c6118c6d1756110c21d83a1224a37f41cb843b088604e41d780372a6a20f441b91371e6e506c3e38ea70102082c212959125c213f497191711ea64c9c9fa94530f321944a128e991e663ba49ef95cf25d65132ac8c7191bfa10ec221883d0102082c21281391c02564478587330e4e42846e8932b0d761adc01d8dd92542381c67782f71be254cca7a512596922d4469f8b97299644c49c890ad173e380c5d991251e6e506c41b8081041610947a990a11ba24cac17492e31e6600ec6ec8ebd01364a8434291491ea23e9a892ce0125c2496493694e71dee2f1c9b58f1d21e64eec6098c2b22c244949938a43224654ac85995a69fef455484594bb1fee09b4119841925c20e9484f83c91a89569ead3911e9c7b49dc6fe8139106a3a9c1d7884906964e1c41e941b16ba2afc51792c3137a3974ad090a3106e082ca538a9517a649ac6118847245231b45d58841168e3ed4960945d297238f460990c7108220d49c3883d28362d1c55f9229145e26f472e8849084a49dc41b8dfd07424dd479b8e5f1d662d44acb8b5d25865684851945d14fa34fc7da94a7258252e48568bd32722380c9358a95135642e421d8443108e04e475380810416308c6368bab22be30ac87c930d0102082c5d590a11ba200ec68394e728ea2e5caeb90c3223e4dac871530da2263804a9592e1261a49b45cb8b9f17662f1c9b58c17224a309c91d912329d6447c61b8f552bad431e5cb8a7d222e2edc8749379213e4b8492c89ab1cbe539c85c8eb31a7e2d449c8959722be2e7c6158bb321f22f1c9b58c17218e309c91d912329d6447c61b95d72a16559284fc719107a02041058849084a3804ac893611e1642846e8932b213e0ba401f803b1bb2454c6788d3102de0e9271ec8411c7a538a7aacf551e19438e8919124a70f210c423938721c637f441a9225270e4b847c98139006e0ec4a9a8ff7108e443c609927717a62afc51792c3137a39747378835106e49ac4d58e6b1f6e428c7388c13108e4e1c93b8abf145e4b0c4de8e5d1cde20d441b926b135639ac7db90a31f2637f4424922520c22d747e08a7d252e510cad990cb277204e41d887c71d4e13f427d92e10ada2f4c611922918da2eac7da917129724c9c9fa93f72a565734966879925ce4c343d38eb7227a43948038b9714864de47c68601222e416c5db951317962e7c9c88bb322be2f1c615936b21f2305c8638c272476448c945911f186e49ec6198c352aca2a4c3c38ee91e663422738cb491f823e4c53e92972886432c9dc8dfd109248948308b5d2b662d44a6590ad26f2308c9148a931ce244c4895939122be30ac87c8a432759438e42292fb22c24c9a7fbc849069620dc89b81392a52082c0408f371cfa3fdc8aa926d2976068c20c826d21d63f6a7c9d277108e21047c990e310893e4e4208f931f6a20d493b93871356432c55f8a2f258626f472e8e6f106e49ac7358fb721462d1c9608b5d28ba52e49128dfd0272211c7538fc117a6308c6368bab21c645c460993272a564c34872937914fa4a5ca218b512b2e44ac9c8915f185643e45cb8b9f17662f1c9b590c72246447caeb95a328e93e4e93b8835168e210441b926b145e26f472e89ab1cd63f044239229157e506ca1a8b5114fa39c4a3a94971f26438c6094f93948620d441b926b145e26f472e9277270e26ac7358abf283650d45a892c31cde3edc8518e212256432c96094cb215a2f4c9c88e0322be308c61590f9244a37f41d7884906963e4c53e92e106760114ae88a931f82211c9148bab1c46) (ReplayFast.packedGroup 6 0x11348b18837241606940d391d71c023d4cabe909b108a37f4af1814d106a3a9c0f7916310921134aac91d71c023d4cabe88372416069c0d289ab26c2501c89b8e8b29f5501e42495e31bfa556441a844d106e482c0d38845075e0694a038bd31826053475381ef2a7e539c5d5883d1f8228bc96189bd1cba52949e78b5d2b6629f48668fdf21a22a4c86a90d92772458c7008f531f4a511ca5c90e526f255949359229168e2d44acb912b2722430caeb8a431cc5430e6098c6d21864dac6118f1ca137210489b8e8b1c3239ec9c951d7906e07bc0a68ea705aa0cd4abe844d241608140f791d727a253ee9c98e18abc7578ca7d909b108653ec27b919d2bc615ec81587ef108e43c4a419507106a00dc6fe83b129f64ec435c87351b6641b471c93f10f8e4074a808d8b0d4a3a628ced5071bfa40acaf1857b106a53ec9d88db320120d541ab919d281143c6af190f129f5520ea4195e321e253eaa41cdfd2bc653eca04902b0af64ec46d99482a05753ec27b94fb20565024421502b908a40aca4195e3106a37f481588430fe2541c1378323027200dc1d895790af636cc22484412842419c806919ea90720d46fe88432a0e00dca41826f02720ec4a9a94fb2af2578c9cd8f6128420d2ca9493d51e9a49346db832b21d5467e9db919eaa0f578ca7d884121e2210a815d5e329f6210c878c4f721e153eea7d95e3108e210c7b0902b2a0d53ee42394fb1bfa55e441a941b106e578c2bd8fbd108645d49d886b92ace36cc8159217108244dc9908e7b0e1244bc7008841006e0ec409c88370102082c7a98dd105d2499c7d292e3240e450c08b93b725d653e2933c8410136499c7458d292089485eaf1857b10864ec48c49216a9f720d4a7d8037106e37f489b8139108a3a9cabc80810416211caf1857b10861fc4aca86b91ec252247fe905f264254a479b8709225e38047a992e301364f8493354fb9bfa211441a81391d4e211c42088432b2b55e441a95e30af63d8435c8719291240acaca8708aaf3210c41e95e31bfe211a71ed3e707963932a50c2d50d7a5282a0cc8410e325062af1c8472bc621149b78e3cabc721246fe834b2bc655e4a7d9331237953eeabc84f71c7a17aca7d55e3908637f4424957908965022abcc8491bfa0d2cabc8e3d0bd620d441b91372bc639d4212820b0102210c73e8dfd106a2124abc8e75108620dc040820b06961094af191371c7a17ac65e856d108e38f42f58de3260132f665e91549cfb559c73d8e7d0aae40048de915529ea49646f1826d279a4c9c297944d212638146694e75908e38f49b788431cea2d2455f89bd235e37f4abc8849106a20dc73b8e3d107a290c525958d2bc629f4543943516a2304cae18e6f1fbe428c9608bd3069631b48048b5d28ba2d94a6590ad26f2429c6c08b510ada2f4c61188470bd62eac8e28fcd172e49e4ac4912b173e4e445d985570f8e4dfc80395cd262e38243cc8d2d0c0255547a250a7906a55e46fe8849106e39dc71e883d069615b41d688470bd64c5c2ab87c726fe53ec80395cd1c124c9c3cc90a70c02555495e8edb23d21e1c81d55e39bfa55e44248835106e44dc1a588472bc61094105808110864164ab38e7b1ee6212441a95791bfa20dc89b8e752bc6210c82c95671cf6506c040820b084a0d2c4238eab250615dc9018f711bc609b49e693271b423d4c6774f71906e480c42491372ace39ec1d68dd524ce3dc499192591ea637646d08235264e18cc1d087c71f4e0b1c3444eab909220d4abc8dfd106e44dc73a95e310864164ab38e7b0696020410584250876110c73b83ad1c7a17ac98b8eab238a105c1f39203204e3b3c6f1826d279a08cc72785510a5e468c84992591f41393e7048dd7264e13143848e4f225e3382767ce7b106e02041058dd524ce3b3c7b8925924da4a7c7448dd91c9e4b9c11a81c924d240e2755cdfd106a212471e85eb2af239d441b95e3226e0d2c82c95671cf602041058425075a211c7558e8b1baa4f3411990631a323e9c75e8e870f8e33eca7993c71c2d3dce8b08f73250615dc90193271b423d4c6e88cee9ee737f4abc8849106a20dc71e884722c214e489b95671cf6020410584250bd64c5c7b98ed12126464494f8dd725c23b3c77992591d16375470293cd19a533be67790a099c333847d050599c7a578c2b688470bd6155c3e3937f29f6416499385a30b4e3afaaf1c843106a55e4ae18e7516922afc4de91af1bfa212441b8e771c7a20f45218a4b2b1a39bc7ef90a3258215b498b8a9317a6308c4238c6d1756464c5ae89ab28ba578c7ec943516a2532c8568b971b3a304c9bc8a7d245a44ac5cf93911766155c3e3937f20b2573470495550c021e646968f458f523d147bd95a09b3b14e42b693170bd61ffc8b08d9d264e46448cd84c5214a4272980d37f264e53ea73ace3d1cea211a677ccef260132f68a98e7b023232f40e292e71a6d55e642388411cea38f29c3cb512b2d368e4208845108618943ff87190f46391c6d14e3d908638f4a0493871bfa20d44229209108e1ffcabc91dd04de4e2ca3f813907621f1c4248e77064641b401b8e3d09ee1cd4837873509ee21143ff868323861a3c9729194a0df4074a808e99006e1a947b58f291bb606047c685ff20de4bdc9418f409eb71cd427b883d0bfe3ca474c55799bfa)) (q (ReplayFast.packedGroup 6 0x4dd4734916ea3071e6c3df8796a3ab47548c1538790822d1c9c35009a6de40249ba844b242540269ba884320124e04ae98836a0134dd4804906d26de47b413c8d51108242ec19183b1006e34bc909901d06ae3cb48a98e8f2376490c18f82a71e0941b6423937520da3852804d381106e4dd480495d31085402642093752012211c8368e14a7034dd49099375108e4e0442194ed0f8e4624a645381a6de4dd44209381108e41b431c87c70e5e19fa6a8d36f26ea354422592129aa320f46a8883726ea41b47084d5190864dbc6a8927d02720f2c9ba883d273e0114423881719fe4e04420871929e14e068f6900906ae4e026a8d375107a210c6a8939f909220449cf4d51a6ea211c74a86390f8e1cbc33f536fa6de4dd46d888471aa2345a9b7d36f26ea15746c28842a6df4dbc3c887c7108d38463988e10a6df4dbc423533989fa4ce4930536fa6ea4dbc41e92fb1d46210a734d3372b054dbe9ba936f1cd2210c76692af10853b369ba86af0416011442083b1006e04e41338ecd1f364b0c97090372a5e3f42961ce2b26e939a69ba8837255e210a9b7c84326ea4dbc75185450f8e39a29b7d3751d4620f45cb8b4910823ad49b78a2f25864dd435789ab28c639bc95b8ebb1092369ca358abf21464b04771926b152a3efc09c92290e5e2d746368f1f17a6290c85f8eb32202439ca0489bd26862e7c5dc8bcb272243b46ae93c326d64eec9df8ea707424784770952b1ed644b26aed37520da38529e1ca9524524f0c53e8d5c9b4f502441b4ea39d4638aa6f0ce05106e44dc6f0883d1b4e519473d92590102454c849902504da08cca158fa09c2320dc27b8e10a4fb4dd476a9212a60f20f45498fc1260d35866b088489abb290c6ae927d15522aaca0a951b0b8e49e29bad37510861fc442394e31bfa578c0a686b91ec2417c988835706aa101441e81ff106a3cbc0f781eaa6eb578c41a94e31bfa21249ba883d033a22d41aa83571e5e44fa9bac84926ea211ca718dfd06964dbc4225375abc637f4aac814d29c6212445a884706962114836835506ae4dd42ff8cf9106a3cbc7ff81892ac64954af18dfd2ab25494a1f52558e6a4954794c8470f8e537c7948e98a4ab4954ae54cf9a9c637f4424834b108a33e43ff884299f320d442093750bfe37f4af194e3109222d4423834b108a41b467c95e3106a07bca718dfd10920d541ab8f2f0696211442093750bfe55642b6814d116a211c836935b197e33cc6ef82dd034e49448df8da30bd21734a9891d31bae186442088450f461e64a2b8d990f8a45f26d1c5ff0ada179c2af8da299f31cd46958e9919f233cca3590fe99f321148b58cf91d2d46fe422916b237e406474d88df1eea37ac79f53759092578ca718dfd06aa22d441b88352b960e7c9ba54e3a9c6211c9b78dfea9c7211ca71933122c63d844215331a66237fc41e91751085458e8b195e30e6a0674a028834a7df09bc9f7927121d54cc6a7191632bc6212439a9331033a501441a5331a9c6212499894e322c637f468a9009107a17fc2b687352bc637fc83687c70cfe18bc3419559211a538c68a9209225e37fc8f391631bfa578c0a6884920da40241d887c71ff21cd434193670c9a194480d4ff98e6a3fe40eb81a5034e3a2c787508da11a48fc8d58f29241620d2904c84922c637f480487352bc637fc83687c70cfe18bcaac91e72952210c3ff883524124e2c8218f5a9a2b2124a7191632bc6210468a92d32942210a68ac8411a2a1c644214d15a9c633cc8f394f11085538e6fe95e3106e538c41a946b1ec2210aa71d4e31bfe20f48ba8842a9c72124af18837040a458c6fe814d106a027c0f7920b034a069ca7183b11a2a3ffc89b8e8b1c3239ec98483a4a9c7479c4208dff29c6157c6d1530982da3c6c98451639bfa578c2268f611085495601f9254a3cf211c8f3883522c6479c42188351bfe37f4af1814d107a337c925949b1bfe210c8c48d0ea93721049b783ad268e567c1b5836d211e579c0d3900e9a1f458468751e79086578c6ff8dfd089a479ca4d4dff9bfe20d48eb9163abc6458c89f819d1ec2210a8ebcdfd23ae36cc7b088429bff210c41e91d71bfe211a8ebd1d72bc621240ce8dfd089a458c89f8834a3af20f48eb948f108620f441a91d7281e36047ed93e70e3237d442385eb0ada155c3d5937f2af6444c35b86bb0dfe382439391b9231a12447f6866b0cea19949d592bd0da252f27edcdfd2bc6212422688470f8e4f9c41b856d26fe482c41b9137232621148b1820524b22124226814d03ae06940d38e191cf63a2c7ed8de3272608cc83194bb078a0f249328fa71d7a38047a98fa51bb234648e28419246253dc9d794309b0320f48eb883527ce211c4208d810ada1eac9bf957b28323e44918540f908a20f441a91d727ce37f46c085eb0ada0eb4a07920f108250646bf9231220e14bc7c8957b108d3e463678f90a7cf37f441b88491cee21049f392f4a3af210c422883523ae50246fe83af2bc607bc0a68fd71bfa212476a8735107a562c2ff95e32ab20ebc2b6814d0e323c0435b911b107a15b46fe95e3109211349e8884703b21f1c87d8e4ca237446c4238e0727ce38f472a85e729024d9c40485ed2a563b0490095489faf210485d959f268e09bc7eb51d7abc637f4aac883503de05344228ea71092) (ReplayFast.packedGroup 6 0x4dd642193750d5e507442193751daa1cc427b8ccd0d5e50a476a93751086523c8048845199a3b544219061108e4c7ca048ed509ee210c9ba95d3267e38aa98fd061263e4dd2a47d5d3108150264218ed528123b549ba884720122114666834b1086523c27b929b276a3a0aa47d48f10793bc66098ef09dab3b5441b93370416211c666937510861abc80488450e5e18e43e392c91dc233dc9fd88410e3a0eec9968ccd106e210c76a93752592210489b86af108e1cbc67b9337041618e43e393fb2012211479e834b0bd6464c6ca8e1520e23ccca9385770a5e37849d45527a6ea4b2442088451c560eec3578ee10f8e18e441b820b1e7a549c99c8de324724af436986d522a610940408eaf1eee3bac9598e0524323b4c6d58f4b20714cb609c803727ae4cb49a08f49264a4f94a454ed5999a4cdc9ba88472012211479e8ed51c2a3ccc9585337a01221146668843108e20f499b8d95075e04e49eb883726ea1abc39792c91dc233dc420871d006e41ac99b8bd32012304c9ba88431f7e26f48d78ccd108e20f46ca8a2f1cba39bc7ef883724d626ac73593071c5655648658e5f29d24ee49648b4916a23884a65922924263dfc96f91fb21ce4de4422884114fa2afc35788170e5e18e47b78cf70f8e0ebc09c93d71f8215b4549929b16ba38548388f331dda290c9b28ba125724e448af8cd1217a4db460b919724764324765939d1f0630dc8938b9727d9334641b8cd124f23a1c8d58f8d1c2d36569ba88170d5e464c9bf93411c2a549c39786391dc2365497e92391ede1b4c36a8e5b1bb54cde4239375107a205c42193370c721f1ca848ccd26ea211c79e8e77106d542642095192a124a4a835d06b1e4d33364218ccd2812210c9ba8ccd2ba6210427b9009108a0c8c88e83bb006e3d744238f3d253647bca9493d52a223eec8c59177057e47b47a382bd1baa454c9218d1f022e3bec88e884326ea3334ae99009108a21041dd8323006e211c79e91ef1f7646a48bb8f471eba47b48a995112a5237549218d1f022e13dca4794fd1f1a3a1277dcefb205a37940f98d7320623e346b0902303963b2288ec84326ea3334ae9884109ee4024422883d0ada523c2ff911d22963d74671931f108d3336666937510864ebc9708e2aa75f4ebc7d2883706763cd2835c83701ca1abc9648ee110821c741dd803720d633ac9bd82b11a65333641b93af1e6a028419b8fa49e6b20dc9d780e526ea210c357872f19ee3cd441b937510861abc3978cf7275e039466680751dd63ccc70a8846999b20dc9ba88430d5e1cbc67b93af01ca333441e856d24ba211c70a86390f8e3fec9a08f3320e24a4c70b94b510823e349d98f6a9e6b4b2477088410e3a3cd4835929f19d636c47758f331c2a211a6d8ce2b09fa36c43578ee10e5e20f42b688470c721f1c7fd90712a4e519c91c86d31f914ebe4219375275e1abca0e53afa6ea210c8048847275e506c3578e150e5e18e43e38ffb1e664d048389293256238ac77084fd26de1c6c3cb95b11b9e129c8828f18a75f20dc42393af107a15b49ba88430d5e1cbc31c87c71ff64f2c94988411b3655549ba88432526210401b9009108a0eec3e38639102e4cdc2b6832304ca4114a4892bd1bb24bf408694591c0e530c993931725b1555671595551dc2549cade871b25fa1e5c83b85cb0da61b546e69084a75f4dd441e881710861abc80488451c2a1cbc31c87c71ff63ccc9a08f6f20e24a4c42083bb006e4ebc83d94b5a6ea210c9498841006e402442283bb0d5e20f440b872f0c723dbc67b93370ada3d74a5a8323231640fc18d8311257a572c88692fd23f2381c9938d131fc941ee77095270e3a41ec97e5293aa324a4a79ec8490af63cf2778d19724763ce49ce8ef11d95351e8628d46a6074e7473654e995262a7441e8fc129d229f498150e9a1d22ecc9bc90d721e64e44a9e4ead982e3ab28f1d0e523e64de48f14d47a1ea39b28f2d0c5272247947364f5398763b2c87acf39273947968f2939ca10b47d48424ead9826465c91d8f39273a39b4778cef1184643da870cb5d21c23ab49604e59978e39629ddd3bb21e93ba69dd8c2ca2bf457c87a5197a2be30b286bcbb9179943a65db90e89ca3394486b50c598da4312864cc6d21914e76636939ca7f74fec8cb4ed999763b62a2cc13528b1396e2f58e5aa79718049e54ec599763b12735d4631cd548bea4b922ea32f465c7748f531a8d37168388dc51bb545de9ba91770f8e398499f95191acd4cfe4208323201221148f783bb006e411495e951126ea45dc99f92fd1c0e514ca088efaa63f20f440b856d263e17fc99f87390f8e18e473f918720e25414aaf536f8f8e4f4a909cabf107a3f04549947514fa554c5218e72a21b20f440b910ca0134dd4804921326de39a48d488472306210c3ff95d526ba52b4050830b25c20c7441b8d592a2245dc80594d51082560c38a8037293152b68048847295a57549ba884321821ffc734936f20ae2104191803704ca3a4488a93490f2204ec2af8e071e1e514c8c384c5276e40dc8a64e918f8e211aa4cc7931fca52642fd92bd1d223e5c76b92bf1ba641cca5885892821544642095292a2246eaaeac84726ea210c8608e692012484c9b787c70c723854357872f2baa3a547fd94c1213a0c546fc93bc9cd3210c8048847107a))) (q (q (ReplayFast.packedGroup 6 0x290c739955322624374873883d040e4ddc9d28847030e54d4a5d8e3524e24dd441f8f8503de4d2c4208037026a46840c383bb2a6a3c5410394bb1c6a567c750836d21164e3481f94711a924122938cc1324e220f47e08a931ce6554ca3a928322e62d24420923f07c646ac611938d2afe49e4a38951b2b322e845e98d46a4e3422c5cb84191e8649c49aa8c331846518a6a3d2b9217a4e44a3d8d46a17b26ac85e534ba6ea20fc0f79299107a210c9a58dbb108d4d2e9a5884326ee1c64aab534ba6963f8c4219375107e463ca788847108a1ffc0f786250f46400c94c883d1e2e4ddc422871923a21e8ca8a92e10e6a19cc7b28feb09923694a7f54f190864dd441f81ef253220f409a93771f164e94941871929e2211a9bfc6250f460dac1b3937e9fc74dd441f88431fc64ddc05692e10e3252a27f1cf8526ea20fc09a8f8b25064ddc0f79299107a4e949a58f15108e45cc0d281a71fc6310c4218719040e471c56091af145e3c5c4dd8e5d200a39bc7ef90a3231e2d1c9608a7d150e50d45a88e21299652eca9f93511f961cd4ac591c508320f8c5cb91b7222e304c8088719107a1abc6fd9519102e13747f88dbea0232eac6118ef723c62f4c80891ed06664f8c7c483b5030e576c1b4815cab17463c9ba883f1f0a04d442181ef1f963e2c9419377253220f49d2934b1e2a211c8b981a5034e3f8c62187192b16081c8e38ac1235e28bc78b89bb1cba40147378fdf21462d1c9608a7d150e50d45a88e21299652ec7e09229211648fc61191ab1d2e386c6099497152626ecaa98a431ce5525ea3a9497272a46143e395190c724924a615185975644ac8c28bd3202235a48f693d527b23e248d091d92bb546169c88b9728f62e7c8c24ef78f8e30cc61a8eed1dee0e1c349849f065e56b4a2f51859766351a718c83d0d5e38c4a8c84dd25114d2e9ba883f10864ddc9a580ad0e324b84a54534ba31e4dd441f81ef253220f4421813526ee3e2c9d292830e324d2c9bb873510861c649ba8f85107e07bc94c883d026a3e2c9e7918f168e2b048d78a2f1e2e26ec72e8e6f1fbe428c5ae945d270e43745a88a7d25064e9478a8fb5200a4b04a5c8fc1152648a4a9f8fcb21ce211c3e391731a5646149d38f691bf648fc5d5912b21162e5c8db8b9f18264c5487794dd22be396462183af2bce0e94ae48bd326da305c774923b1f0630dc6118c269cb33ab472c911f2bae51d4aa98a431ce54d2e42394f1a2e653c2af3c1ef026a579c919816b257a0da49a551b78c4a46dc3d1836b26fd351e873936d26f2305c87b8c27187a351a8c7c84326ee1c6439a918f0d7a0b54388518fa6ea20fc8c788430e324ddc84791cf015a4b84a54508fa11e463e421871926ee555c9ba883f1d8a210c7c281ef026a00dc8c780a51c1221143ff86250f463c8487e92e7228a0a34adc943b1e5e386482a518fa6ea20fc7628f85006e210c0f781351f163e24a9195b9108a4af414687ff0f4645149738f20a0ab058c82a4e09a68e3b7a7a1c3632b3d473e8e2937726ea3e1441f81350e6a00dc0f79299107a210c8e38f151f164e941039283108e1f1c6959173230a473c2dd94bb2b3e46849738187210638d48ff508fa6ee4dd441f81350e6a210c38c81ef253220f478b908f21164a0c91f88470f8e4d4c69593a7298e134c26485bd1f1a17f49d28f431ef21c449708e0909423fac74c8da50a321934348918f28a13d4e9b6915f182e43147748f52a68345cc41e88451c2a4d0440b849f22d6557c6de94b0a6ff55c48a25315907a3f0454991212a364c54a3a4e2d9e5e3e227f8d2891fe14e9e69593a723093e169ba8f85107e0674a118e2d108d3e164218847107a3e146dd937e9f0b211c41e884326ee211429c87ff0f4a3e14ac58f8f0f8e1e629bfd375107a211c4219377107e4dfc9e9814d089a339c96388409cdb304c5cf8bb329ba3ab4a3d8e5921ee447c862951b1cda51d49ce95531e7248dc9ee4dfb907a137440b8dfaa7a7211c3e393d29edf205c7b7537fa6ea210c41f937f0d6e545c9ba883f297e11340a69377108e20f43e388432b164b1c4208de326fe331479993351f114dfe9ba883f297e0d2c9bb8847108620f49638841075a11340a6937f0f8e562c6f192bb1fe607e48478419082e4fbc931956ea7df113405682d506464fba95dc1a5034e3a2c95d4de38e6a0d2c3e38de305b608cc9c29062a97f211c3e393d2a70b4e1475e94bea577069c0d28e19257637740168dd726663ccc66252c7ab1645c47c792c727094e9e9d3883c9af31cd43e38d792a1e127c9318f28a6a7181c39b93529ccf20f476e81ef2749548e0d381a52a4549c61f5883f034e069444d80ad06464a748e392711ccd566694e9270a8c720fc44d8bd326f243cc8628e6d273a3ce461d947b27224ae45cf958916ca518cacc8b50a4df49bc7f451afa35e3c5c4dd4dfb907a150c6fd92831e61365e22787311b2d4a2641e92e124c64e942a29288ab3720fc227959a9f0b3e144224f839f0643226b4cd69065a4f8a7f1cfe323994b1e27a92c6a193432498152498e7213d42509248a3f70c8c94e831ea6ef4dd478b8836a3cb56cc5a890ad16ca4de4ac490f3225647927b7c6390e5e3dba86ed0dd26ee47eaa0ed4b929964dde7da9376a1eb30647368ee9247643d2756cc131d59) (ReplayFast.packedGroup 6 0x1c748548b4916e6478487b4e0f8482383aacecc23108e20f4ace91e325062eac8b993b3102e18e46e24ed9907e3cbc2278ed92b893be61fa83ef1df14a669ba883f2532113c226884326ee36a4422936326ea20fc94c8843089e07bc09a93772aae07fc74f92e10e6a38029b1c8410e321e8c31291f1212a4e84723cd871c8d555e94c88471b5200dc4228843107a555c38e88e50e2a1c6c9bb9375107e113c2269353108607bc8b091b3284e3414a8b936323ea50bc8ff8d8d1ca5555e9ba883f2532113c5e98da918222b048d78f85145e3c5c4dd8e5d1cde3f7c85195571692210c9bb90950d5e48a4423844d108a20f435b8a431ce6556ca1a8eb525822d4471094cb215a4de45d58dbb1f822a4c01b8f1f0ffe310c0f781352952509c93189ab285e14cc96895871d024c3c0c48a7d2ac6554c6d694551c4644ac7a950c1907a205c8604f5397424e445d98f52a18320f439884dd21824a247005557908e4dd441f9299089a36a442287c724fd36a69ba883f2532113c42193771b52210438c955725c252a2911c841177e2f0491186fb0d9a37a49eb92571b85555e421937726ea20fc94c844f1b52210438c90950d72555c2268d97175646bc7c28a2f1e2e26ec72e8e6f1ca22b045a38e6517a6310c21f844703de04d478a81ff107a2a4c7ef8fc121464b0484893751b523c5494c8841247e211a848d091172e4dfc7718a7d18262a1ca1a8b51215a44049bc8fcb182648a4ab591f314864e447398ef12aa6305ca3a922e9f97468401c8c1310864dd441f844f26ee210438c90950d7211346cb8bab168e2f4c6218f851e2e26ec0f78135245228bc5608fcb25ba47cc9c88ef11486305c739936d2aa646645d950f7982620f47e08a9317563974543943516a22d94ac4912b27223bc4a3d8c1721ee4db48628bb31d962e849ce951b1e7251d461d95dd217148fe20e923f26ee4dd441f844f089a07fc41e93531f1a210c38c90950d6e10fc2238f8503de04d439a94a925f24a242b7854509fe46ac77f9427234a42243d391f51bde41749ec86cd289646826d4cda926ea20fc7c2813503de54fc4239299089e10fc223884326ee00dc9a394590776561c7629535030e382473d80a51c6e3c549158e792b9e07fc1208235207a0dfc41e87351e8636ac71a8dbb1c024244a4584f51dea51826d4c84726ea20fc94c844f089a210c9bb87c70e6a380427a92e11e2a509c6828f8d03fe20f46dd93531b524dd456091af1f0a28bc78b89bb1cba20fc94c844f10864ddc39a8e0125c23c540ff90051cde3f7c85190e1088e04d40f7843f089a211ca13942f27ae488c41e8dbb1f822a4c7c68b5d17a6310c9148a7d150e290ca1a8e732b66554ca0e947516a6571c86e90e71d322d249b28ba125724e447018b9722424db461195a521ee392486291231d96447c9ce8bab1e721abc70a8f6f1876127c7764da99082469438c94610f4e56bcaab856f0a8a36a476e908922e6140c91f8809248e4e3c684909120a647146da4e99907a4d4c39a8e0109ea509c3e391a528c21e9c32895af0ade3a642818edca5334dd441f81ef253220f442192331b76211a716ce2d107d48ce9198845108e4ddc9ba8f85107e4d2c42081ef253220f4807952510861ffc39a94d3107e04d442291610e6a3b14a92803703de06940d38e191cf63aa412195b91e364af4a55914325ae4b8470052d7830e060c41f803703de4b5c38e8327065251c482686af1d264572a69cef925c23802807c84326ea20fc9bb8735201e02b49708e00abbf127caef8e98a01f210c91988450ffe4d2c9ba883f03de4a6441e81351e2e4ddc7c593a52506211c3e39173201e1f1c422884126a620fc7c581a7034a4a0c0f793a50e6a48fca69849f1af23a642a285330d4a1a8477795af0f42509c79083b11d1652ba807d00f17a60b548458f8526ea20fc09a8f8b25064ddc0f79299107a4e948b981a7034a3c5410391c710821cd44218f17064647ec94e95991e1e0f041df83b728f2214c83892051aae3af4937500fa6ee4dd441f8f8503de48cc09a934b108200dc42188450ffe4a6441e93a51f164a0c423934122e63c7c56091af145e3c5c4dd8e5d200a39bc7ef90a316924b045ae945d279e5074608900f07820ec4a3c8c431992308c8f2500fa6ee4dd441f8f8503de48cc09a934b108200dc42188450ffe4a6441e93a51f164a0c423934122e63c7c56091af145e3c5c4dd8e5d200a39bc7ef90a316924b045ae945d279e50740d381a51e2a3044ac3818902d6558c80792791886308c8f25233a69621049ba883f1f0a07bc9a392332a463b1477c80a51dbd48ce9bb9375107e210c39a9233015a4b84700523396ba4dd49bb8f8526962b0441f81ef253228bc78b89bb1cba29f45439435235e39bc7ef90a316922d4471090052582532c4238135108200dc8d081892a7e5164a7383bb268e20f47e08a93108648a478a8f8b274a48cc94181a7148645cc739955322624374873900f188652ec16a8bd3172e26ac9b28b9f22424ae4a6e936d1c063ab478f9563277655fc93c90c527da43d2a5dd375107e3e1409a934b10824d1c1dd80371f163c5491981a7201e310c56091af145e3c5c4dd8e5d03de4a648028e6f1fbe428c5a492c114fa2a1ca1a8b511c42532ca9f945929ce2d7454992292342)) (q (ReplayFast.packedGroup 6 0x210c35c8ea52a2e4a3a94cd29910864dd441f81ef026a4ddc80288411f0a07fc0ce942323523a7c05480a50e3242549c188450f4618949d08e4723e13e1680288412532210c9ba883f1f0a07bc9bb8719235e2114a9087ff0f46189477393a125ce14cc8ea9571228a0e34acd87931b0e5182acdc83d26ea20fc0f7813526ee02b4acd93a5250645cc42351af90864014420871926ea46bc7c28a2f1e2e26ec72e8e6f1ca22b045a38e651fbe428c960883d1f822a4c94c883f03de04d491493772a7e0d2c1a98351108e308c7978dbb238e3c549d28ef9040e4b840c094e7148639ccaad943516a23884a6591ed17a64d4c716883d102e38c2716cbab1c5a42b421f83fb212a1adca8d8c1326f22eac5e98b471cba39ccaad943516a2539c62188411d8634146c691731dee43cc8628ecb273a3ce461d947b272247cc5cb94ce9c5b20fc1a9835118460d2c62181ef026a48a45608e2d005629f47009553182651d49ca91e3259630ca9a9d1ed17a64dd48d78f85145e3c5c4dd8e5d1cde39445609005168e39947ef90a3258248a441f929906a60d4479792e1148639ccaad943516a23884a65813503de54fc0c094e726ee20f49d2884726a6210c6dd8c230696310c420871915264e1c39a91710f8e43746958f692b3a365c8d2927f1d86509c6828bab182626ac6c687a721d2531c5d088092bae51a46a6559da6ea20fc7c281ef26ee20f409a929906a60d4479793a50696310c716959d00563ed2a8dc7a30c4a55c470052cb86b20d6c9654fb59c02304a8f6d375235e3e145178f17137639747378e51158240145a38e651fbe428c9609229107e4a641a983511e5e3c549708a431ce6556ca1a8b511c42532c09a81ef2a7e0604a739377107a4e9442188471b76308c1a58c431f822a4c420844f2b3638b453e9283005647b4aa991731c022d749c3947518261cd47da87c721ba546c695924721ce2e846fd92b9175643bc5cb8e6ca5c34dd441f8f8525320d4c1a88f2f1e2a081c421883d108e36ec611834b188604d40f7953f26ee40144208719235e28bc78b89bb1cba39bc7288ac1168e39947ef90a325823f04549922925c2468465d81a71c6e00e47c4959b2aca387c21f8d9717a6304c84a8bab2446290c739955b286a2d4471094cb215a4de487990c51d964e7479c8c3b28f64e448f9939528ea29f4aa94e0186c20d748a252e1a34200ac9c1500590864dd441f81ef026a4ddc80281ff23523a7c97087351c0140169ba8f85107e04d494c8843235e28bc78b89bb1cba39bc0f7922926ee2b0441e8a93200a3f7c8519459108a3de48ff844d088e10fc1fe884721823f140c081892ad6558cabf8bab108a3c7c6218bd30ffe30443e3942724fe4c2c5a48a4325ce26ac9608e811cae35348588b511ece3884a65912b21ca4e44877915f218a3b2c9ce8f391876308ca3d4fc5806e05641e09426a3ff47fc7e29375107e3b147bc9459026a4a644238fff1f160d541ab8e2c9f174dd45608f85145e3c5c4dd8e5d26ee20f442188450e6a2f4c60891af1cde3f7c85190051526310c7c592e11c013e2e9bb8f8503020624ab1957f030a539c4218dbb1e3e3f049ba8f17137620fc09a9229145e2b0478a8f8b14fa4f3c52193b9184639ccaa989ab28ea2d4c71094cb1f72562486e91e317563a4c92491329fff4dd47c28037107e04d40f7815907823ffca138846a3ff3de44219459108a20f49ba8f85107e04d401b929903de4ddc39a91ff089a111c21f83ef07f638048d992e1108e4d4c3e3916121823414a138d8d285e1e84ac395af1cce37e46e08ebd26524134ae751ff908e3e148ff818903024ddc9ba883f0e6a2b048d78a2f1e2e26ec72e8e6f1fbe428c80290e116ba3de45e994591822211441e9299108648a478f8dbb0f8e558c9518eb916925174a5c9341015202949708f2d2bbe310c61194df1bb6290c739955b286a3dbc8f253419f0a47fc0c0818928b2211441e956325464dd456091af145e3c5c4dd8e5d1cde3f7c851900521c22d749bb8843107e04d47bc8eb916925174a5c957f1b763c7c0c294e717a61ffc6088fc1152600dc0f79229274a3e2c53e9283279e290c9a08b511ce642b47fa955326f244aca3a93912a36457c5d090bd26da305c7748c3b1f0630dc6118c269edf1abc7b74eb9908a458439a87ff0e323ae429992f8a3ff4dd47c2883f026a00dc0f78fff02b20f04a1388469ef3210ca2c88450ffe20f49ba8f85107e04d401b929903de4ddc22780ad05aa3de4acd8323274a4a0c0d281a723fe47ec94e917b295605a476c8d2f108e4f248b987c724b651e4a6b9020a95720f442287ff02b2057ca5583c125ce4af43129083204216f48bf94d7108d51669ba8ac1235e3e145178f17137639747378fdf214620f47e09005152620fc09a80372532210c0f7922926ee54fc1a5835306a25164acf91a11886211c6118f2f14fa539c1b0835b06be36ec78a93a5150e304c6198169286a290c9dc8e732aa651d45a98e2129963b645e995c7107e3cbc78a820703de04d401b91a107765164762907f1c5a38dc21f8fe72b9e383aae3cb5d2b8e516c86e86af175643a474c8ba116924d92a2dcbd3158239745439435107a3f04a3a8b53182620fc0f78f2f108e36ec61183bb16ba571c39a90dd21ce4de44d5909528b6) (ReplayFast.packedGroup 0 0x107620d441c9375107e07bc09a92991092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080408008400000040001000000000000040009000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080408008400000040001000000000000040009000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080408008400000040001000000000000040009000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 84, 87, 102, 156, 174, 202, 207, 219, 226, 235, 250] 0x400080408008400000040001000000000000040009000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
