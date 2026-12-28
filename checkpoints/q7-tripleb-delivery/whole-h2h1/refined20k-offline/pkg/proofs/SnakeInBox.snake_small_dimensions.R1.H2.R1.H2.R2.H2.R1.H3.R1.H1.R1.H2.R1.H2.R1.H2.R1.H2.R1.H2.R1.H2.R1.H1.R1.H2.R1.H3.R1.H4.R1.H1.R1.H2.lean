import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101e9)) (.fork (leaf 0x17e2844f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61d439863) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1161a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b43284d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x102169) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134838))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b452825) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6789f)) (.fork (leaf 0x13625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e27c4d897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61cc31853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d22c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1ee2dc59837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x104a07) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c668cb)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10e1b1) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1161ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762cc4d83b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17e2844f88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0xf61dc39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x10d1c7)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c678c7)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61b435863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2544681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1422644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x10716d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a29451825) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x16a2744c895) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3583b) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e27c4781f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e42c839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1be2844f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b448831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x13e2744d893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a625449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b897) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4578a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0x10616d) (leaf 0x121892))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234448851)) (.fork (leaf 0xfa1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c32849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1be2fc5089f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c4578ad) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x10f1c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1021c437851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1da3ac728e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61dc39853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1151c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10d18f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf61b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x10e1d9)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1121ef)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x106a0b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b42682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x130830))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x112a23)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0xf21d439865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c698c7)) (.fork (leaf 0x102a03) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc51833) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xea1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6d05a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14227c4d897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c24d41b791fa06dc48144dd82720fe226dc27f0c9e1a8c32444d9907623f226bc25316b20932269c1bf15e513463eb87df161d133e451889f04d1132e1cf84c7899a1282262c95b12ca2c3a25dc4d1159a2bda24ec90d122209a224dc2d9047d126657b84cd092b023c100449395e61c1c5d48700891b133426787868917225c57d448989761d52242c671099a2bda241c335066608fa1d7caff116a0eba240c319063e098a23ecfa91f710e0e1c18e0488ef0e0c701446d87063802235c3831bfd114e1c18dfc85930b2468b444f85923452219c2c91a2510c61648d10885f0b24687413d827a3422216c13d1a0d10a609e8d04884704f46814421827a3402175c2eb19d5107e1758ce8882f0bac67343f785d633921f9c2eb19c50f961618cda87c70c2464443d98612321a1e8c30919090f0e1848c8287830b7463342fd85fa315a1dfc2fd18a90bfe17f8c4886230bfc62342cd98720c441668c2a877b0c4461343bb95de210a1dacaef0cf902165748084855b0ab44128b0087672bfc46383af92c624ca1d6c66d0e090eae38486570da90e1e31e863f161d015602a805100a618844008af2870b20844f5885c870737e41438dfa86fb33b432f8cee86c306ec5794351933e268412f434d83461b5a022c2f3008a0bea19cc6d517021b4a192cc5f18c20c0e2bd8af485d7337c13f8ce0827b33f467f813b827619e409e8af6827704ec57942e999da2d0c67742cf9a32346c165c1750d3e2bca164cd0b05223432162cccd19962cf465140d381a632da161c2c3198e32dc16382c3060a0c2466382c518f2322464d82c306120b7466382c5199232bc6588ca3192e321c1928c76858f323459d8c8e858b32dc6378b3318e10b0e19c82c90612322c1828c7d060631b417e8c5d05d60b1c16582cf05d20b141618fb71f6a2fb2161c2c317f50b161628c0885d30ba460942cf859e3082165c2cb18610b1e1638c4085d70bac62742c986120c1416e82fd05fe327c6508c8f191231e463d8c7118d2315c624834d059a0b246148c2b184a30640928c16869b30e43078c3486730c2418282dd196632d465183231936322463d832598ce317c5978c608647328c6468b37191d0c461888c1504e2305a188c2c918310c2663f828f19010c1616e830318d50b76182830905ba0b341648c3b187a30d46148c2b184a30640918c1686130bfc625430585fa3162181c30305fe0bac626430385fa316a17fcc430512311217ecc5104ee314a175c2c705ba30fa163c2cb058e30ba165c2cf0596307a167c2e9059e3042174c2e905d63ed47d98bea85d70b0c5fc42e9858a301a16ec2c7059a30b2163c2cb058e3072165c2cf0596303a167c2cf05ba3ecc7d88be885bb0b0c5fb42cf858a3012166c2c70592306a163c2cb058e3032165c2cb059a3ec47d78be6859b0b0c5fa42cb858a300a164c2c718160b241658fad1f562f8a165c2c317e10b261628bfe858f0b1c1648faf1f5a2f92164c2c317e50b1e60082c595da2ff2161cae917dd002e0048b7f00150afe0048b7d00150abe0048b7b00150a6e0048b7900150a660048b6f00150a560048b5d0015001e0028b1f000d0a460028b1d000d0a3e0028b1b000d0a260028b19000d0a1e0008b17000509fe0008b15000509de0008b13000509c60008b11000509a65778aeb1615098e5768ae91611097e5758aef160d08fe5748aed160908ee570800a846f2b5c005422f94e2002a115ca6d001508a64be800a844f25e4005421d92ee002a10ac85b000d084e42c80068417215c00341e990aa001a0f3c853000d078642880068373213c00341b7909a001a0d9c84b000d06c64248006835f205400141ad9026000a0d5c811000506a64078002834f1a4c00341a58d22001a0cfc68f000d0676346800683371a2400341998d0e001a0cac685000d064e3418006831f1904001418d8b3e001a0c4c59d000d061e2cc80068307165c00341818b2a001a0bfc593000d05a62c8800682bb163c00341578ac2000a0aac55d000d05462ad8006829f1564003414d8aae001a0a5c555000d05162a980068287154400341418a9e001a09fc54d000d049e2a58006824b144400141238a1e000a08fc0070a1a001208dc0070a160012087c0070a120012086c0070a0e0012085c0070a0a0012084c0070a060012083c0030a020002080c00309fe0002079c00309fa0002078c00309f60002075c00309f20002074c00309ee0002073c4dd0011039626d800881bf0e1c00440d9859e001206bc2cd000903561658004818b0b2400240bd858a001205dc2c30009029615f800481470a5400040a18522000204dc28f000102661438008812b0554002409382a20012048c14f0009022e0a2800480fb043400040798216000203bc109000101ce083800080e30294002406f81420012035c09b000901a603c800080cf01dc000406580e60002031c07100010186037800080bf01ac002405d80d20012022c0650009010e031800480670184002402d80be0012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2172279c89315f50afe15f84f28b430a3c2d043b582760ed238cc287052d157e144855e8e2f226c57d471591322bea389c89515f51c1e49e8afe8dff24d457f46f3926e2bfa377c3c516011ba613f811086a70d4c57e435786ae2bf21acc35915f90d761ae8afc87130a641c4435b86b62bf234ac2910d291b8613b807a8dbf09c401741c183822bca36ec93b15fd0b4600382d0879b0f3458043c7878e2c02238c29b08e106f60de8af280db0a2403646db84fe1922102c20515ed081e1038af685170a54145420984122bda187c30f15f51b2e4df8b008d93270458046b593862c0234fc2bf15c50c5e18b8afa861b0c3457d400b80162b9a34bca8516051a4e3aa8af48d1326e4580456b951a2c0a251c4a3160513d61278af884a3094457c44d789ae2be220bc2770ad5105600584f48823104420a8b0c87a309fc39f81ef0c9219c457b40b1882e02c466a82ff999618dc66642c7991a323c2e38afe81631a241e88cb7058e0f4465b868901620bfc6548c91078606fc19283bf062219041de8c2316463092163cca3194e0b1c17f40b1991a02c464746919d7a165475f42e185be0b8411f468f95fe24ca346cd4f0e2235421ccc399047d0eb65798709075919063208c3687a30f4465f44b989723df2345c4b91ef51a261e88cc0864b0c9463141bf837e31ca343caf50f261d62342cf5708ca3d62341ce6b064239b233fcda10f2e368a33ecaf50f22195c3ae467b9d7a244c75f4679800e098a339cddf04f23772334cdaf1b6236846d18d9516b63632332ce6b114a39b2331c78115ed194609c840080ef0bec59082f680e701dc03983608c9b0aa41aa464795ee0824100840100d616ea0e1c1c315e5191658082a9096e0f12321c45d02be10e22ffc6a30d56097a13ccaf904f2201c57b45cd95f2096c2b2424b95f2096c125851783f207dc11f43e58b1618821eccaf30cee166a1e0c36712262bf2191c31315f50c26580839508760f12182c2710a2d0bae35b86af04bd0b7657a875d174a1d62164caf70cde1e443c242c3918222f412f413d8c861914069c2c9027a0bf467d82eb07b20f0416182dd060a0c2466d8ccb19ba323419180d3191e33342e68c6081a7319c63d80d3191e33342ff8c7081a7322463b8c87193a32bc0698cc287830f0464b83e5058a32aa1ecc3e5058a0f646578cc505863372322c2cf1a49190e69c8d370c860ba669382e88c870bf467b842d089e107e1678d2285fb107c32183d1198a0bf41ec8cb08c8733641e88cbf196e335c6668b3f19950f4617e8cad19560c8c17fc2cd19250bf616683c119310b361e886430c8a0bf417f8641059919161928c648c8706fc63a46418c8230cc2a18c348c832bec3208c350a8230ca320caf3186a0164619463f9bd60a546f6463d9c4a001c713463b95fe3bbc4b48eec8a1f143c5808f4d148e3d3a287cf4d08963d3a25cc4b91ef2173c7bb44b99602143c7bc84b91eed143e2878b028c733e6415f8f9a87c73e840058fa287b30f0464e83e3037e0c1463c43c187b218e419283c08c7306fc63b42cf859e2be230fc61f1c320ae470b461f95f6385c4208e188403080457b461d8cba1d5230dc12f0392070a0dfcc6f0b1a31c20ddce651cf239ec7358e6d1cbe2dac72a408b95e606ec04581be8c3309a414782628c2f149436b41b98cda1c0a0d8cb01037206c44dc460d95f6224c44d85350c1a09a44548b0e8c1b229c30646118eb62bd2307c65d0eb5183645682688c1728dc51246098b4a147c28b460592ea211a301ca351449104e79884131e6517be57987010bde055413446018ea62bd22f7caf30b36064c38045eb86620c9c13145df95e62004338859a8bab28845da8a28897312e42e78b00894f129c58145d19316263412f42cb85962be22e7caaf15e90576312815d0b7f18c4134404585f6011458083cd078a035c04882628b77102c2068262875302cc05a823e874f0ea41d3823e81cf2bec4b9831681cb001c07380e505a10576312815d0c4116de4dd8b008b4724e457f459f947a28dc51f8b0105520bca2cecf3113de3cca1c9ca1f0b3a0e4c50f459d931e2c021e4c1190791166e37f8af287972c0420681190795166657c827b0b2f056c26b450f9eee3de42878a9f15f91656491891d04d1164e5a281c08b2326644cb825e8b1f35546b5457b971218aa0d7c38d035d15a64838b951209159e41b81ab120915961258af88ac72bcc0e28b4709a5158632886488abb3d8414d8f628ab72be413985068ab30e3458045579d1e3a922aacef905323bea2a6cf830a99154e5b684a88aa31e2c57b454f872a128a285c50b1f1915362858f8a8a8b151457e454b93d2279c58741af896e12aa0c7c1af031d15263138b870c5107ee57b81fb15ea1e443c5419b8da2066c36745478ba2175c313454586b22d8c1ad4515830e13f2288cf31081e3cca287cf7709823de2286c91f161d142e7c382af1f1114263108b970c45141e57c81ef0491141634e8a2a838b07145794503831209a2280c6cf175a1b320c7c18f04bd13fe41b889287930f245b183ca89fb079c134424d849a2be2124c24915f113ee57f88c712c624f218ac31515f5094e1298af889f3129458144f78a5628f436744eb85ae0b4c11f44e595f609a426788331131137e58083c5079a024420582628937) (ReplayFast.packedGroup 6 0x52c36a4891946228ec58748898bfe2882443cf1b110b3ca479c4883907e295438b487f8782098a43ecf5708ce3d6243dc77b0eaa142c3be87850a9a1e2243ac87515f121e62038b0c90ef050c0a8862290eb096c2cc487383de2bdc3a28b9503f521c641b881d13161c82437c79304d116863c985a090db09f4586486b947a197440e85ff0da521a66bf8d948a07162c48181b70a06189a433c83304d121962038457080121864b7886090c712741348833120d21862c5853f0c41217e57c8249169a13d228ec51d06091d1657b866b0f221d1242ec5270c6217e242dc62f0b02189a0fdc1ef03f62bda42cc587082d084e57c825904d6135a0fdc66b03f50786134821303c21a222c9cab109822bf20c1c69303061842156cb010cba291c36442ab8b262bda117c2ad05562bf2115c66f0e89089e1138b0f045608bc51148578afe18bc316485595e629841ec48538a420c12416c81b105a1c822f7c4f30e2606cc2f748518a460c121d2c9a3074a2c0a427c2f516c20be22bbc5770c5e17da0f4c6c903d216da426c943129e152a425c65b0e7d164e2bf87930aa22eac394439993d60e5e4f6826885072bcc2c984d284df0e5c1cc41af84de0a0c586407d835e2c0a03cc07d00f21282424c1f503e608fa423c03710612116150871890870e8c1d0823e907b07240e6826290630aa422482f28b9f12dc25644c18b9e1304580482b806a05dc36f4829906e1c82413c94d06f22bf2412c2630b7604ac1ff48239e2a3c923a7cf091dca1d3a40ccec11da5205e74c8eb2902b3a64756478b9ce23a1a3bac3c31cb51dce7228e5a8c7f3914730463d8c7e18f23b4cda71b791d7e6d38dc28ebb11a46c8475b9af636423accd7b1b2d10be2178d6a859f0b3c6a346739a5a351a31cc2cf1a81187e6968d4088d7114c3ba8e7288a70f0c3398e5c8787187c1e1846b08a6383a30fc61f1c8d0f0e31c83c30ee6375231cc6190ed236fa30cc4f10ebe36a2278c4690eba364a234c4690eb635f2234c42f0eb235b2217c421085e355a210c2cf0842350a167c3f3059e34ba017c00f001a09c402884eb005d0c9e19888ab11620c9c30c445588d21152110c4f104411576166878a86230b3465d83110c72334a1f9c2cd07e6143e2ae8cbc8973143c25c477f8a1e1dfa3bdc77b0efd204e7978f3e90233cb479f480f9e5e3cf2406cf2d1e79202e7878f2090133c3c78f48079dba1d423fdcebb1d9d1fae75c8ece8fcf3aec76647db9d723b323ecce8f1d4d1f567488ea48fa3399c73e47cb9cd239f23dcce671cfd1ed67348e7e8f5b195472844339b9210ca3d5cdcb08651ea66cf8db28f4b36746d947a19b3e36d23cfcd731b0d04f609e8d628f3b04f46b0478b99760fca166c78b059a32523c5cc9119510f8e7c883e28f133e3c1f147879f223e523c2cf8f1f29107e20f8d4a8f07107c6a4413d883e04f46a643bd877a34c220fc783083e02c6227842d01620bf467c4783877a34d23c0c3bd1a650f8e7c983e28a173e1428544b99eea12e23bfcf7309711a2e7b8868a8efb3dbc345450f9e96143a3bdcf490a1d1d5e7a387568eab3d143ab47539e861d523a8ceeb0ea518ee77487508aab3b9c2aa863b1de515562aa8efe8eeb3964339c61f1c85195670a86548c93384c32446419c22190231ece0d08d5187e22986730c7a382c30f8e1a8c7b18f471446739c6a38da219cddb086510a66ec842887ef375c1fb463f9ba60f0a229c77308a618fc6e886731bc118fe31f8dee8ee736ec3b4cda50ebf363c3aecd790eb735a43accd53085f34fc210c2cf1a550fce6688310859f18e4167842f084233c466783f2859f0b3c68e4639997215766488ca4837f30940df447d984606fa1f1c47d07c618e47cf43e387c63e9a23ec47d0aba18e47ce455d87c63e92287c55d1ebe143c7aa455d8aba3da23abc7571eba143c7a947578aba3d9a3aac7551eb6143c7a847558aba3d923a9c7530c763bda3a9c5551e051d463a8863b1de91d462aa8f008e9f1d3c31d8ef08e9f155477e46558caa1d3c30f8e228e9f18f471846559c6a38fa324c6490caa187c71046558c7a38ba324ce351c79190632086490c3e387a324c63d1c59190671a8e3a88d711ac320861f1c39190631e8e2a88d738d471c4433870610c43398de8886318fc6fb442988ee108c3398de6884718fc6fa43f788da0f143398de4878b18fc6f943c388d60f0c3398de2878718fc6f843bd877a0efe21980b119ea10a21dec2cf1a410c4618883258862108c1fb8cf286230b3c68f41bf878606fc19283bf06220ef4320409b81422c0413f809b01460f141fc865502761922304c5ff04be14ec304461795f2059c2e641b995e61c240dc439184fe0e4408b811081571c3430b407b84ee02ac047807a8ac309c430443c984fe158214fcb01081a0f2214bc287053e0e3c14b474d84fe05b409a811083f707bc0fd4385800e0e12265c4cb16051d2657f8935173e24f2127caf90aca2d3c12744ab95ea1d745c7875a894b2c0c2558b5909491c063808af2895312a458144a189422c0a3a3c4ab16051d163c48af68e871e1457b47418eb22bd239fc75715e91cf63ae8af48e531e1c57b47278f062bda381c70315e51c163828af286ab0d5457e4721850e205a14dc29b14e91c764de8b00855f0abc56d471b800e))) (q (q (ReplayFast.packedGroup 6 0x1c12546caf7027e06542814a85918a232412f4a839192162420b492586660a741698924938f2c0454d89c694ff05f400682db006a29d2334cdb10cd2362c6ca4a7b84a22cd41244a7995fe231c53bc9670d1d29c63ee8a7094eb08fc1d486de94e714f434dc69b0f37147c182473f8e7e1e6c134441988322c32538c9510a5617d2537c94b0dfd29b634d85608c9b36843d18da283cb209c4a5864d15f9078e0f181e5161929ae41385a294d33b2479c8ed91e522814533ca011e35299622e836086b32d7c1ac4a5f95fa0a9c51f4a5192c623f2524cac3151d28fe57e835d165a0d5a51cc4670512098a516c83b0e41081657b82091662081250ecaf303822c9c0e14a1992a21bfa50bc22f103e0d52509c28106c126be08c840d079d242e14e823e90b3395457d8e751cee199472087728e6716f442c41f18e6607c457b47f195e61fc448545bf8c5e16fa4c7c625172218a247acaff11872544379487b8a7e1892404c0d904c5153e32e8a370d9d150e58184b70a9d016602c854315f50ae642082b915f5201e579812f03920702342c29104d111f6342847d11e91a16580847d1e56204c4e0887a8c7711f44d786851cca1ed42ab87db100e20244618f1b1e1a18ec76c8ec91d6a3a847468e7b0376263a508c47d1185283623e887a941726bc403474f8d0a26bc3a7475388fa1d4a2aac9af0aa91e061be87808c7b228431e43c386fa22840df83c31cc1190645086408c330df40df86191b85192645086488f5b22843d6478386fa1e0a1dec37d07790b3e0df837d059d107e1be841e88a70df445081bf08a51dd60df837d11421dd23aec37d037e1d72278c37d037e13c2235c1bf06fa22842358e868c7306fc1be8638941306fc1be86191b7910be1be81bf085d10861be81bf08410fce1be81bf07e50b161be81bf058911a61be81bf08d2365a3cfc13d0f3d1dee23e877a897311f425c477f88fa1dfa3abc47d0ead1d5623e875490171a144054a078d0a2022502c9af0c751d464d78edf0ea1280e3428f0a94031a1478649ff826e1ba24fecaff0b7a235434749f782da05c411f49f3827208222d2c5a50d6e0c124f1c5a50d6e214a4f0c17b02fa08fa4efc66913b735d46bf49d9945a28cc587415d821a14cc0ae49d78156149438689ce8f471e9c3d1826893ab1e4c16e49d3863a0e2458649cf97461b42193ce6b064e39b24e4cafb0a7e298427949c793060e6436449c595f205cc4e1c27304a1270679c8f3b0b3a3c8c79349bf8a3e26f63ee86ce93773cc42338f328a5f06fc1be84210b1e10bc3468d3c863b0c6c18e8b0c8a3714bc28d830493732bcc13989b58272070a4d9cafb0d0639e24d1c6831ce924f6285877d0a9a26a2331c727176e198a399c73315e91e7640f85b6827b0df43ce893d1a7621f44d1813c927b1e0c09e487d91c6349a342cf05074a3c1a1bec37d15e911f63428afb1eb221f449e41bf837e14b423e49af9dc60de477049a99f2e0f8a4d1c3bd083d267e2de8585082d26760b3899b88b210e24cbcafb12d625324c9c45907f1264613088ef0d25263e72b8e5e88cf27f44fd826886f7119c22d8a2286e30dc41bd8b0c92ff05cc0ba8a2090eb2be4057887492fb2b044ca8a8e92f7097c17589798b8214e4182497788ce116c514497580a625ac57d43d184be194c1758af504be17441e841579602196c40e85b6824b055c092825e841716f42e0825e8367082c0d988fe92db097c2c8867509b525a64c48a8e92c32b0c5668746856f1c6449282b715f6256652e84f292af097c2ff864f0295188e0a0814f0c45217609281230c4104fe313813f0c41149e318852710ba2e2c2fa484b926a2e2c425495584d214d40ae494d95f62bcc52e853f05d617ba4a4c62f0afe189a023c031008e1b7a4a0c45b087124f652e8af290972bd43c8884a926b2bd43c8865b0c2124c641f89e4925f291432e8500925b112c580492b85422492494cafb14ba14fc279492795e6014c5798463027205c41b0492585661c621bcc37912ae2bf2488c5350a11243e01b86de8be303641b68262829b05440a685f08a13162c284490d95f2096c0b3824c920f1334256489b95f209cc44d48978e1209a20bfc8fd112e241c0bf826892171c2c3804909958623ee2c588fc91eb3cac409887b11e7144479c47999e4e3cd23a0cd4f03ba354239fcda10f32368a2aec68d1a7a187a25fc447097e0afa188caf50e7e2e843a042c58aba0b1418848ef8cba2bd2475ce7511d3392472f48e79a9e1c7c6a848e59e6227f479948e39a9e07446a8488391062bea1fec3fd16ca1002470cf171e4d236e53d8a2091b31e143c448d79aee35fa469c27b0499192e2ff864a8f3736843cd8da2832b1ca40ca866291a3119c57941ed83d607b411f448b95f61c4c5e2848a919f193c12f48cd95f2096c0ad824c91772bd43c888ba91873c8c288880d1e523ce443d4879881221e245fcda10f46368a325c64b0db522ce3c788b284572bdc3c8822a917b09843078af491772bd413086110cad22e60ce861083b7076c23848b784e2145a459c795161d22b675088a59d6a3b22451cec91db12286703822f1c11227e57c827b113705cc12442b5856a1c6244cc145024e188a44bcafb1066241c1058716912b2bec2678269112720cc38b4863972a160c431414b8d9e) (ReplayFast.packedGroup 6 0x277e57b8d8d1b32277a5e1c6250bb20c125b9cb0316e612825c2cf271d8a2e125e0c31f062d2efe5338f2886132c041548308976f1a745134bb18ee62eb63b4863c97532c041548ba897572be413a8adf10bd2ea625b83cc918716cc4614ba38b6629ca5d0cda1042e368a480c90117aa23fa5cfc25f150a1c825cdc2c7196e0bfc21043f3858e0fca5adcd811b2a2d6a0f8c1f115f12e665318e6296e72dcc25343f385fe0fca5cbc7e511112e56421874c972315d43004b8f8a7a214e2d988528bd739ac2f58e6c971b0fdc5c5cdab1b81106673584191cd92e260498262970b155478b4b8384162b425c0cb01071a1912476c94b11d92dfe33b89e496fb045c377406f86aa01bc1ae48ed8af223b25bdc13707210fde45083f68c7b228431e4429914210a23d5c8a10f5510ce450843288a72284229477591421dd2235c8a108d52de658084b7071a0f325b8c65b0b7d2dbe1bb8afc94532954514426f84de2dae21d843896d32be41398248857f12d415f489b95f213b444d4b6580ca019c1004b6382721012443c0590a720d823eace491cca06ec3da8e8d0faa3a843ed8eb515b63b244068b17110e28320ddce650375166e08380f315e614fc2cd4b61931a1b6a46bcdaf0cd219fc46b49a588361074131444b889626941d286ee8e072bcc29b8702938b1e8c57a489b95f2271459a889a96bb353c3918d50917f22fc57a48b19cd622c47364b5b9b5a35d43ad4b559e223c5a51cc41d14712b5e0a58ad70da921864008860969b14f42794b478dae2e1436a465f8cbe2bd25a2c5370e1a1c025a1c70b0e1e131259fc00704d128e620d8a38812302441e646938fca1a4a1ecc53907b12cf657f893b92c624ea594caf902ea156a56cc01500222bfc2d48ad8862f2bec18b8b2906451a5632b87910e121a5259dcafb08c6015c186497d8e6225f2060caff0b8229e205fc0c1017e0be259bc46309b92cce2258b01146d22866e787e51b99107e450841f16632cbc6a2441f883e3572597cd4f1aa234f45aa8d3a965b20dc29d825e8177029405d835a81b30364062835a89bb133426e4b2796021c745e086c89647073c0e58b0c964328a45d88a1e9617145c57386e894df2bfc1618a6e8b372bcc175859a95e32bcc29f83d8922f09e413987288a1b245c2864acf8e12196436a456181e215821eccaf310020f62284c96f0a1115862ff856091132be42b28b3904a11ea651b88888f431ea43d08da11b4636646c68b5b1b152b3657384b7094906062fa81810be5282e65b82c5858e0b12503caf11601202e505880a8ea31d444054a018ea2281a1fbc3f70c811e0e3c18d5c9143107c6af480b9402202a32aca011e39192632488a10caa394a555c6491c9d298e3248e4c940b3b6c502434d8a5a0d32468cacd09aa2bda232c46515f6298c46847e58fca2bd20f0cab115fd055657a8b010cba291c0c186d50c2205540cf81e094f71744585410182022b3a536c0f101d22aaa439c1f110e5098612d826111de1b520aec10b02b924ae12d826111de1b3a425c84b15e90e3e1c7892a855b10ec156482b85b620aa328c4cd0ca125b6083896c924b0e8449247338a7229b2342c8c90e65106645585eb11621a12209cf311e66104c20c457d94f62be22b6c72f0ada15f420b40858606021258fc7810ce52c7613c84d696372bfc4a585a90b45198e3318af68ad72afc2b543d187a22bd2223c44708822c3258cc0b70dc11c661d38718962f3b645024b158a7e166a589c3a5132a128a588c0530dbd2c2e12f82eb0ce21cb436d44439602110c20383cc96132bec13c8b0784f62bcc52e82eb0a7a17ba582c51f0a9d1b6e32986da93c714e44f145a58a7216924a6caf315f624a441b894c8e071c3438144bf960212fc586887908820f32578c3c7079a197c22586ce95df07bc4834a498e622922575c96d04bd2b9e1cd839d047d041657a81050d251f8657a87e10cba04144c845d79602175c2a786ab0ba12b962eb8b0095c72b3456184a515c30e34581496d81e603ac396896c95bf02dc05c823e95bb17442ea4adb9416281a562c36f161927067208e48865f2b141978b0c8a83270433d8afc80b301642a08af295b32bfc465848315fa259c501c94b0b4527d6762855594063b542aa48df93ea3cca0efcd4f03be35422fcc5f7170217e244bc70d112d237646e88df0b6d2b5e0d2826893833af41b68ebe93532c047888f171e56204c3bd850b135215343be89c10ea92b5657f8ad3919629da568caff12d61a3a451ceb511462812197ce6b065e39b2567c5d1103e1c82562ce6d065639aa40cce6b16d639b23a7c8190e9d2b0657f88cb0d1d1c4e57d896b0a7e1c4a532caf302e62992449cafb12c6224a55ec96b0c412ade3948ba70e85164e2c98af4956b103409883fc95632a1434745b98b72323c1628cb705fe02bc65183f2950716bc2b7872f15052abe0b18165047d2aae52b82eb143d175e32e8a370b6d130657a84c10bba175c2448105976e180207fc87901fe04142dd40d581aa098a553caf71b1619fc552cd951b5526f629589bc95431d54443ca01110d2a7e79c8754837706ec4d9461b8c362bca54cca9915fd286657f85b9143113ee57f83b3173613ea54ec3dd03852a663838b9b0d1d2a561fc80bd08012a4657a87dd0cf91c1657987090cd6)) (q (ReplayFast.packedGroup 6 0x2af21f1c50b07c51d7e0f98b7a87ef1d7c61f83f682bb042c0ae4a059d8a281263ccaab1cc522b673c88ac912b3b1c502407b83ea01ea267cafb099e225429b848a8f131d6462147858f0a1e2263bcaa7183131d6400887298e72dd42514c7182ca249428b4c6f858a187a636ce79172531ae754881498d3023c37049c395f2056c4e1447d9cc639e43ec87db08f9319e6148bf311621dcc3268bac98cb14fc400850888fb397c5c98c291d6a11f260ecaf51aea19fc60e4c499e22208a07dc0fb13a512ce2598b00985b2b244aa4c2b83ea2e125f8c28b10f12e1657b8281093128e65c28f3493532abc26b49699e6228e4799493d958625a2409ce9d1859195632a89a91e52144479c881312791c06299870097df35d42294b0981e203a45844b0b802a004c5854b9583ee004c5ca4a7f8022003c53f47ab8f561922219c4330c912fb63d587ac8f0f10cc3d6450b8a161e1a3c2c50b0f091f665f687d897cf2fb47514b9397da3a823c1c78317e1107e20f8bf08853371c2144b839ab62fba503cb41140d2d365c18afe959b2b345814b1b96362bfa4c3cb4d15f515860748560820303c408042658fca0992460c8c118551b6e4c386da815b1cb45c9402f815a00ba5cbc1f1172d230e4618afe92eb25d457f434d8cbe0d321ddc2b9077505960b28be6807300e407781cd009201b231ecc490c79318e6c689df16b61f566e28dc108521f5262ecc5d0aa92826504863c985b3b247588c2c98c30804035820898bf36ac3af4c4398862d6a62ecec514d33aa4758415d821a057230ccbed14d10fde30c83f698b7259c2d14c5995ce128a5f5cafb107e2faa62bc5af0b66097a62acaff1895314e4c08b01096e120c5894885901a2212628cbf70eb1313e4b18b4c91db2ab44764c4d95f209d40f7885e9897258c54c4c499aea28223a9c9470e0d15363aa87530a99311e24082f8988b2bdc565858b100219dc3314a1194222bfa456cbed115a2c5a5f9ce7717e512ce43c84b2988730fc6d5459b95e620042cd44b389662d0658083cd16820f1a5f3c0b917cd3106155822b04d130fe33f8d8c987b260451347698ed218f261dcaf90afa135c05a8516843700f45e742179b42368c326821b042e19e261cc6551e511da65d887688d27171c2d785b30d251b6e39686da986f390457d8e570d06302a4e4c9c915f524ee7358e6d116224ea4e4c2eb10722722505c535131d05160a285f290b3282c1f98875194520665f9881910b130d672f8c288b3719c42cd4103820603fa136c26d04a511f67648e9d162e3ac43a889f508f930ce6e2842898630ca45e749a59e622694799457b8c5616fc2bd40d580be0352617cd5917dd2f6e5118bdb143d058e0b18b7a985b2c5c7628a670aaa26a2615c573184930a673a8bf2984f187c5fb47d594c60fdc3ea4c258e5e267a611cb17182529a6750880d1d6a29a2610cbf71b01112e2258a2297632fdc3ad478b97621e2a60fce4b1cbd30763ad8bac983739d45f98e9c92e325c45f94a6994d2283260bca671eda305a60ccdc107ed1d766518cb705fe1d7260bcf291e7224f63aa893c81f703ec58648eb91d62fca60ac58d0a91304e4068a67110b22145064603874a180c58044679e62119c7994b45968a2bca36dc6750db5304602780ad1055303e32b84aa805f00d40174c0d9816205228ec5310a39302e3b9878a9813171c56841258d9e04940824c078e5a1cbc12f461d95ea2ab430e4c059b422f1c6d14c03852a2242600c96f0b16189a5ffc25f04e218225fec65f0da9066e2958a3d03352b3e34e8a37159d2fee38486570dad2fe613c857c97971974082469395ea29ec12f8af30e5a194c3498598934734ec4d18af2828b05142fb48eb9cae2bec720868311d52e4e357867116c1268e31c89a28d1714f453d454d89721a2c2a649a397ee1a324b8ce5715f6392c72f89a292ab25c4005462b929225520aec5bf02ba14cc5c9862a97930a3c1344b5596aa2be23bac7750f152e3e35b8b8e978b16cc29085f296ab095c1358250927722ac13448d995fe22d449d44af960612bc261874691531e4c3c888b3115209a22a6c50b0a9a23623bec77d0a9912ce25784b316192c6e2d489670db9284645a896716351f565e48bcb0fa911f65e5865508fa28445aa49a9979626a231dcbc9179618ea297cbc5058e14ba506cbcb14191e2e5e4878a87872f1416388a1078518661638bc50c311f665e487d88aaf2f242ab42cf858e0b3a3bac2c7178a1dd23aec2c7178a1d72278c2c7178a13c231cc2c70c7128261638bc5141110be1638bc5085d1086163842097ef2f142c74469978a0b1c234479f978a1e7a09ecbc5027a2fd66b98d888a172f2c285454d979615325f9cbc91d152fc65e28d7097df2f146b74bed97923a325f5cafb12de14ec2794be9879a0f5c3a3486f8f2221ba5f3c037005d11ae08b86e888a72f145e482c708a61e2c5e6846a927b2f2c3bf893c88cf2694147846697cb119422d8a1e97c725ac3794be195e614fc52e87008ebf1d7c1fb4bdd96ce0bc25ecca37144d21ee4b5887a80e30254131405d80e2017406a412b8256044c3744bcf88920bc25e6ce551032395a5e5cf7f11a23e025e4ce8115fe232c74146699b3619a245cc1a711712f1e3cb821b15ed1ae635c816115e52f166b281f11acd) (ReplayFast.packedGroup 6 0x1d4c57f4859883e1e0c1de87811a7621646934011816a00d40084b2b95e6070c59581c489b3162c56584d89793239c5e4874088971a7452e844a9a2f1a741658b6915e527f651089fd06a12b260f78af51aea2b2227fc4ff15f5345612f8837173d344e348828910fd2e265c4812f04c53446580865d146e34142ff8b0a8ea722d43a9424d84f20932664c49d106622d4664446b83ee11aa685c43f1a152b0e4688ac30aa5343e54289849a1b21bc57a4d0b85aa266a044cb030a2e150a03fc07f01121b82684c29f1995341e5268a59116529f62c98a7d0e8d06d621f849b189d04660e48119036927364e68f22854f0a9c1e083529a0b2c0432e8a3703d1340e58184b7071a1bba130ca3704c1340657c89f70ab533ce67e832699af3a74506ceb70ff62b6c4068cd71419324e13c8273192618825ddca55143d15ae55f856b17761a5a455cc2918ce22ac735485584f209ec42a4c6b8aaa31ac7634ce18b162172639cb0318e6129a669cb01071a332e58082630b7633ca65ac69d196932661408057038d25d602c897509e5313e0af894096a7313c57d45498b52259c2a447838f06353c20f83bd0c97349c5a98d50843f2bd457b8797043d1146496845088eb11fc23a43f787ee2bd2234c0f30c9510be21784688023004464c413195ee04c4102809507f9316e2178cca96e7251c5b9493d918e24f2333c1070ccd2ede6708b00933f29745db4985930a267a55bcc5b15fd1ae60b386b8822b003c08a464385aa190a2a9cb030aa6128246acab715ed01ee19a807a852f0b4c14b474b91aa1d2a616c80518592e560078b9490ff21fc75e4c8d99a632322b5c56b160533fe2b784888037006c00b874099fb008400e874099f71a743054cf995e6056c4dc40a18142028c1fc4a818cf63a5440a46878d0e2bf225dc1f109762a0425048fb959623ea67ac2910d212e260e18ce517112d263f284f48807100c5a483fe8ccf17fc51e866699e70a9c5a0487f9d7e150443f4cf18b7e09a42c086288d0f0a741aa41038d0e2bd207fc04d09a503f607f810301fa16ea677c7dd0a9d199e32789bc8c97199c32546878aea1a1a5f5cafb14aa2faa676ca5513022c82675c03b05e133a638f826899cf26545234ce5838600b41b04c9b9936338e5a581bc997704ec1b04b3b95f6118c02b8cbb16751e9e03780d506b911d657a859308ea18043d382068e331c6411f407b810201ea670c65d15361b2214bc2b3052d337e4218cdd85622cda66dcaff1192315266cceb70ff62b6c406877b07c61df43aa8cd79e723ca45338b1719ab29a47654a4794aa2c823eac13d1b1a36145ad87a113be10a460c8bed14c639243e887d4925b291c4964cd3985e1a32613cd3b15e6349c3468c26834b3afc75e87d70fbe333a0cec1a5033a0ce2667c91912422c3a65ac9811969086e18f821a999b1f745fd4a2d89762b0c250499f903a28b23a5c74b133d149e4a8852689bf19ec74a42a59602098c15284de999711a460c4cc992c615a227fc96309fd331e763855489b3259c26c41e383c601b2662caff1987231c660caff197f259c54c4b7d96fa2c0265ec82712a2211a022c06f008922e60c188b904d11bbe3778b0299772d9c1874bdf94462f7c5104cb98fca096c2f946b982b61ae45798cb594ae289a4d4caf90752217c0fc89a88b2f2be412d8596996708fc2758c98976b0e945908bb50ab332b42ac4c9993ee2c421accaf302b632621abcafd06b20d5a646c78115e634f46a28c8c91af35fc4ef8d9b11ad26a657c825b13511d4e3a98afe97972bd43ee8bca8bef15e44a585f699632bec4b1883f09e52f661658bd898b716a462d4c4384be082c428446987e61e046a28c2f1b0211a46218af4995f14ac52286d8995b28dc51043f789e20fda504cd8d1411259609d81c29163259c4b247419a9e35443468af30e8222c2655c5ff145532a657d883f12de13ca653caf904ea07b442f46559e461952652c43f133932864b38c9f8976133457b858b0a0531263cc8c491e6d1bbe26684f88123024437744058562101264ec1b710dd326e13c86f08bf3155c3ed45718ae217e2281c13f0a05326659181c2992f20f40e34c9591ce2d74134486d84d621b20b4c1691201324e2c58af6992315e430e4b0b95ae1b22458c1d504c5074e0e98b0c8fab155c0dd8e5f116104a65f687d4822b04540948b0a8f333c8c28887988de304ec3788360991f2bdc1408c82991b1574645c87d185d237e46f8f30833306645804c899132188c36941998cb2066434441a78a36097a0ccc199034e1c9a643c58711f9321602c80570c41320e57b84cd027208025b1c4cd16c527ce57b84cd13e52a966bf8aa51831190e21f86428abb2c7c617855d170522c661488128f7304bc20683fc8f1335d46bf878915e91cfe72a8afb0fa21ee47358e6d1162398c4558a630e7e32066d5842890cf219c47f4c3f87e630fa5f1cbe315fd31fe73c87d88ebb1d7463ecbad0cfe2bd263dc6651c8130fe58f8c2e8897112c50f43d987b22bca5b9c7e504b615e45e2490d815e2432454caf903f202dc42f48a7914e22a2301cb730c06128245bc8b707a1204e7888b931d6a1fac56d8812959335fc55349658b16240a401cafb1cae1a0c61a400b92ca2b24401800a983b103c5bc4abd9b16307457b450b8a7e)))) (q (q (ReplayFast.packedGroup 6 0x21646ba8d831b1636646d7805d16022a0c056808500ce12d4258859315f216e43c0800f027a1e847b68db914f62a142e88241052223943c8865b1096040c05c80b716722b7c7688aaf108609445cb84a104ae180475484c90af23a540ab8221150a342c62a8afa84433d041168220848301745808af5015a2a0c53d85d1022e02140338593048201745808af5015a2a0c53d85d1022e16ac650424190de09a42ba8583188e2bd4581800f15f202e405b8b3915be2abc4218251145a1f94300865f0dd204ec4008662845b2a9c6bf8c8d034235143a68d3a844339041978c330f563c445808f2318322aac3e58e490252308c75e8ebf0a8221fc72a8341068a0d8c240803d161a11141784157960228d40ab421f9002162c25d41038b562c0c4b3858b0a92130436e408580ce164c02e8b0115ea16ac5818af903de07dc57b8a83010a2bd40f78af7150607c442585ab050e24941e882eb15f614f41828a5d12c614645a9883310de09a42c1810311aa17a447b86dc810b145c56f88b704e2262c0a8406780ba2c0457c800f16062bd42d58c7303ee019c04283a50742210c56f827102a307bc57b8801015a2a0c4b3887302ba22dc42d8269022f20bc40d8b9e810b2c0c0f78af703ee07c457a85ab094a23446868a8315be0a1c49282eb07a22bec29e830514ba258c2798519106621bc46a858311f209a42d1865b0bd235e202ecaf9001e2c0c57a85ab071a12dc15484491b662bdc04285ab1606232c199805d0a2e00ac65e8ab680bb2c0c1998069155e232c1c68db315ee12dc2a98ac302a20e3408b805d08d5054656f8dbb062a20043968744810b129457184a303ee018c56f8b03096e2bdc57c8ae303e20a5c57d8a5d0109037e4a588d881ab126c38c83ef04dd021e4a98d86810b2bec4b18af70a7e162c40087130c5a23540d9815110dd018e2428af680bb0f741e7400f9606216409e8d751b061e8457a85ab1eda36e457c824109da08b41198b5909c613a47a08aff1da216e43c08dcf071a12dc1548449135e3aa450c8e410f0e003c581838d096e28641548449135e2bfc2d58a5d18aa336c1d78d551b0e231468184a5104e079417584c306ba01bc03180c3010a2f6c6698087168200f411082f1043e017406f80d517e1003e57d8e570d0629ac3e88013001e045c235875f0e9a0f3c57b8d8b1a760f7433f8d991a8a2b346a98daf191a209c4a58c331afe3a545318aa70aae398c60c8e7911d61952535cb03071a12dc4928adf12ce374c03488cb14d6120a6e9cd03094a2bdc46884859b7612146964a6b89d629ac423430f84c60ac41874dd18b0205744dd4dcf95fe370c65f4dcd94ba2f6a6e1caf916062bfc4648b0109da28dc3998adc9a5b20042c5866299ab36646d74c239cc639e43ec8e5f18522f9c75a87fb15b63c8c23e8e9d1a2633544728c2298c717446564bd58bb218b2409caff1b0d19565c98eb50ff63c8c74e88131d6233546968b1710fe1d444fa865494332bfc2d58a1917aa23d25adc6831c82277c6198a631b1a2d6c60c8e491cca1ed4791833718c611f47988f3311ca395c4fd853f19e136fe65b8ca313461bf467d4dbd815a07821c9ca5d15a2336c1c9895f918a0baa37dcaf7071a2c041cf83a5196e328c29789a30d3a28dc693813904e6056c6418a270b1a2e9437d862090273c445808b931d3a204c4af8d129b77200446884cd1b7534362c58d0c8d2b19ac34a4d2b91920baa686c4cd11a2259c6d485391002198c0568d2a8e4f171c57b8af9015e15f418a82790b16366c085866b1a1a1c9a6ddc9670b1636a433185391a5719ac542831498cf34ac6334db5960613b40bd817d0472120c2a14db3960607bc6c74db196062b246c78aa69b5726ec0944da990020f92650c9671002162c2df85330c590c564008ca0861f2bec18a830f08ca368258aca5d16292f265ae8bc89b4f10646144b7f94ae2dfa60acc150401369651a8a2a9b4725142d14da185aa2f6a096c12d03922caa315c9eb13da18aa0c4c5810c4e062447f4d9f809a07340e34b8995ee04e467289f3190601ac5c44d9d8aea34422b5c56b160536466c88af28e2f2bfc4a88b3c8287050c38b4d9b8b16259c0db478d84d221bc2c1878c9b2f2bcc02b8d9395e604d46c8c46306c1321e4648c869b1f2c0c26685529a1f097c6874d899d7a0d8c75f4c478b7e15222a8c3190aa1257e4728cd8866f3af42a08691066e0a4462346358c6a257c3134ba580b2119437e83608d9711941b046b58d6a2e943654d878de62f5437f4d7d8cba1b626bdcaff12ce078429c8bc30de52e865428c548cf3194c54240a3814600ac11f464d974219e43264d798bc61cf258acb1515e535ce5228d6d8cba26f26b5c5bf0c4d35a621d899a9aaf10ec4a04d5595fe232c62a4d5395fe232c37f4d4783ae2c326a1c04305f120c61bb803f106112f621d845d08710da657e84bd06d20d4a07fcaf3039a03fa6a0c56f0d0934fe57b81390c8d34be33785029a170e7c6854d2d8552086a695cbcd185122ae72f8c29115639b2487cc051a55154615182f882d705ac16d890e8977154425d8726925f14ac4974d2b8cfe193457b82891742098a249caf30a661c342494bf997f2198a442cf6d17ce3ad47648a01110a299c694ced1162d347658188d1159612a40f78af68ea7) (q (ReplayFast.packedGroup 6 0x55a042ca8315b901ae57b84cd026e04c4104820100d6034406d80dd090201b4187405d994614ba015caf9160613b45da40299d522be457a800f15fe3b446ba8b0310b2360c69385b90aba235c3ee869d0d1a04f43d085ab1eda36e401483a5073e0e8c1d0838d16ea3d041d48adf16023c446518acf13ae24bc5828a3702a22e6c50886911c82267c5fb8e9515f61e24341812880532be40078aff0b562c0c6d98af700ba36e46ba8b0310b2360c0078d2715f22bd457f85b90aba235c6198d7f1b6230645558db315ee3b4409e87a10f5616ac7b68029005602e405a8cb710c2328c17f8a1115f6395c2978e951cc62af43da89b312e21f645c98e9d010a2bdc0568af710021a746bd40859e462c0478985111ad23d04506405d80ba021458081f900d212dc63940859b7235d458188591b06003c6938af915ea2bfc2dc855d11ae30cc6bf8db118322aac6d98af71d523b4409e87a10f561a742d5805d01aa29cc57d8e571cc61ed44d989250fb2145c11f81010109035657c8b030b56003c57a8aff1b662bdc02e8b010a223c4c6dc8d7510b2360c69385b90aba235c6198d7f1b6230645558d8b1b2a2a0c7548ed1027a1e843d58f231eda087c0fb82390a2e120c14382a1159a097c3338e41052e03547248afb1caa1cfc7a081bb01be397c3ec8e95172618ec0818a0c843f2be458185ab001e2bd457f8db315ee017458084b71b7235d442c8d831a4e16e42ae88d7186635fc6d88c1915563aa4768813d0f421eac34e8c73090604040dd8e650f6a1f646aa808482073af475f85411d3a248c6d3408595f62c042888f131e463db44018be71d6a1fec081867b1d2a3a740428a0c82072c042888f131e462bec40180851109040657a87dd1b722be47248e4b1c822af427b8c270cbe1d3207dc963106e23f2042cf411b6a019e16a8d6880bb2bd454187dd0d3a2b3c4eb8b05015a28dc32e85d104be0ce4043811704d215d40828aa3168636f2007caff001e2c0c42c813d1aea360c3d08af50b563c8c7b68db915f216e43c0805d16023c44033806911960ccc5578ed11d5202143418d0b1e8208840078af91606019c1998069155e02146858f410d063aa45b688cb00ba2c042dc878110b204f46ba8d830f422bd42d58f6d1b7207dc1d1812b095236cc46884c909862bdc6c5872700c619fc6cc88891b5e30cc3d580fb16062be41d18db315ea2bdc5418d0b02ad03ee72b87d10206395c57c8af515ee2a0c58086831da23c442d58aab0202097412b831d0fca1a0c76886b7043e3a5419d833f067a252c2bc8b730bee1b7465c89730a5a0bc422280fa843f398c73c87d91e222c047918c231726392475a8e410ff6254442985210a3a2f1456d80590bea09bc75e8ebf10fe0d8c01e80f903c5040653d822d1296040440f821f0db908b674a8c231c9239044a88ab68443120c56f83a909d609c40118cb719460bfc4b38a11156e0b3c74a882712a2323472088d70f0e30cc53187cb0aae0884720896705fe3d0457a8a831b5220042e885331b7e216c19b87891b55088657b81ef099a36cc1d286fb0f122d6c60c8129021604341448e490a820bac4d281bb17ce335a10fc8f111d9055e52e8ba30ba233ea042cb0300ce2be4199806900ba2c0400785ab02ae02e456f884304fe232c57d89630b462be46d98af715ea2a0c042415796062bec52e8af90b56218408dcaf71b660e941cf8cfa820708b460c408595f6258c52e853f1002162c27f862d0bb225ea033c05d16022be40078b0315ea16ac0338287074224946d98afb15ee02b4541825f14e5019e04280670b2601747888b0115f216e43c0800f1606216409e8d751b061e8457a85ab1e463db46dc811b010a019c02e8b01001e2bd45818af9015a2a0c0ab8db3074a0e8c5d582410b1629ec5428549022e2dc4081415795ea01745808a83015a2be41108241016e2b7c557815715ea0174580879115f2003c0568a830442090405b8b030cd609c4421821e82af147c0428b0304e22be402e8b0115ea02b45418241016e210c0958d13001e2ce41288ed11d5212842648067096a12c412b832f0d6e216409e8d751b061e8433f8d8b1b3236bc6dc8c330f56164c78885ab1e463db4182853d0a622bec72b8d0b0fa23d0450c8e4114c6398c73c87d90fb62b6c1378bca82372bdc6c684cd1b66132c1d283a31e822eac1d48cb71da2328c17f896714220b3c37d8e95191a1d6c3c488d7183230cc55587ab02363b447a08f1116023db408f88bf11ca2eb472581bb1cca2e4c3da8557141a3a74401829114ba390430181571a561c5a08dc34113c6169429c8e410a32392467881bb1cca046c18a8b930f6a26ec74e83448683284474a8ed11e820e945818af7099a3c447b68393074a2c04175834106290e4e74e83cf14223a547688f111602043408d89bb07260d0458043939c8239240dd8e6507250f3e2df85490b1a1604134815d0a4e09e472082011c920f540dd8e651e620e4a094cc330f56306455587cb1e4604a47248f311e66239423e83d513f616fc72b887b12d609e44008c1487272e4c3da83458aae28321a0c951146a2adc33c81e8862b0e4c47542eb8b7e15242c082690a4e23ac52e8cfa852318fc633426f9e222c042ba857913763a5430c424181e220044bd896719c1088657a867f1606) (ReplayFast.packedGroup 6 0x7e40fb82e0843728bc10d47898f122eb47208c0b19e6114a3c5c90f0f15247e48f8f169557298c59e4aa78d0631b2539cd9509c929ae26484c31619298e4658afe94a329546584a2f904e1bfa516c1cd009a01b250cc60f1aee235a3fdce490ff512f61ca84bc941b07e44f0494182e62502504c96f11f527e65d6860b0c7918fe725863e93d71d0461049e384f209224d9c5170af926be16d81770e89268e24d8744925f24bc57d48d587f62dd41ff46dd904e1b72469c46312351d0e57c80af11a512ee2c984ba8be31ca446a85f10e85261e79889f91e6524ee49d868315f525e663f89790fb126166378bb0907331b441c8979979a397a4bac011047d1f5618e82f687e7254458d43098cbe197458084b706110f2e1f98c2f17062cbc0ff42a587960a921e7c3cf15e513966ba8af5171a1f5433f8d8d176103662728e408177036405d83fa92b7164c54d84a6925f258c0bf491f8aaa344c762491b95e6015c13d808a921b32dc17f863891f32ec443e878891ef119422e8a2691df1f94477860091e3259c64248ed8f6a277a46ccb0309da36ca157c2af123e246c13448bf8fba24ba45bc1ff1761229e453886e84df2324137488595fe258c43dc8c90d1d133e57d8963099d216657a8579155a2f2a404cba90122202242bcd9519010b161628c2f17062cbc63748539a4e1a3461f479f8a4617422c0c78118421a342c08d2686771e7c19d464d8eb21ed43d0860f0c99212e3ac87b50f42277c32642cf8c5a0b3a41cce7b172520be73d8be68fb339ec3ec481f9cf22f9a11bcaab046d206e5558e649033298c11b47fb94c63992214cdad08511f566d68c188f071e0c6c147cb8f06361209ec7830279107e20f8d828f6b107c6c24759883e04f2297c52f0eb11e26297875a8f0314bc6c043f387e62c7a3b9c3f30f010b161628b1e8cb7043c32d4117822e097a0fec5a903f91d7e14b8af68e9b2e245794337866e2be2242caaf0909102e006840a897b0b5425e47458716355a153c2a715f910be029897487ef10bc1fb473f99222bd219fc5a9067d147628e8afe88fb11f45794087810e2bfa393ca551879037e06f8afe81f7231407d4085810a2be2389c11f19911c0e55f8d1c8df709ec649401185ae0042234c10708d10e464868af886eb05641c8423b86ea08ea367c967190d199e0798666822b05b408a46b592ce2a1449f4679918a261232dc8970cae1b6232acafb14ba1c4a19dc7a106751936619843286770cec219463b962a2bca316c2c50f01186629d85608c1f2bdc6c5867f19a9182e602801b16ba1932301cdb90f0e180c09e87a11aea360a301caff10b217be5818cc28233112408c4391826a0e42278c4f10bdd17de03f82628beb14ac50345f195e609e409d8c9a82ff050c0bf45ef98fa282210fc21f15e517a6020803f0d9d0e4e1c98b028bbf162c4b388fc8287050c27945b99a5a2bda0c0c52b030116167988f3313f6106c5e4458191c62bca22fc803103230a220acc2917e62f343b943818702117c20a4571860615cc2aecb6f0d0d14ce579805708c60542298c2b3166d142e2de85850a15149e4b38da88a4308fc01b8cb28a3b256c6d145199302182a260c595051217c225dca9b18e512a61b2835f1645128616a8173097912160f68b7b047d11f65a28ba70e0511ae4688abf0aa511365258a2f1455112e57a87dd0c1d1116232845b17b5102e0f68c68880728dc19c43ef86f22f8a0f1c03d03c50f3e671836087270e7c6c743459cae2bec34187d086831adc4bc433f900214fc4b58856867b2bcc69d868d02010cee46b8c32825b2bcc0ad812c866f27dc5b4431593461d6a187c83b173d0bae67a887e857f2bec41f8a61130d0a5e579865109ba02f45c4426f907e294212ec2b10816100a11dc25d09c6113415f42378f6a1f2c5e68e62845b35d446b422195f625ac41c84f2843f298457841ff87e6187a0fecafb15e614fc400896b10ae17ba0f2caf31002177c31685db12f506ee09c8d9082a32bcc09c8a12826f2c0441089eb01b504a6542871682072be46dc8ac9183104066a28c2e81bb30cc2148ac91b6d036e35a8b0081ab252c2d7857081a308ec10e8237161d02160f789c280c707fc0fe81c680bb0e34577402b94ba288a014c5d11a09003e57c8af515fe1f7434e85ab160600a42768b590056017458084b705520214581805d160212dc789802900562be457a800f15fe13b47a08b590b5624940688c4b1aaa2e8c25286ef150a234413f806281a32be42dc8db91aea2c0c42c8d831a4e157446b8c3314323904531813d0f421eac34187cb1cae398c73c87d90a223b446bf8af50b563c8c7b68a111d2a2e4c66c8e9d11d63064553806a810b2bec52e8c4b1aaa2e8c2258a23010e361c37781e5150a197c518894515ee0c0c396800b11661cf2031cadf00c501760148af915ea003c57f8b0316b213b43ee869d0b562c1451b808515ee034457d805d00d7340c56a405d95ea2be40078aff160600a427687dd0d3a2c1451b80850cba1b543888cef0a5a00ac5ac82330d06249402e8adf04fe01ac5d0405d801e2bd43ee869d13ae2b3c3488b0519de2be457f8b030052286472084ed1e823aa47688d270b7215742d588591eda36e465b8dc305fe259c5088c4b0b4636f474a8e570bda01743ea40d199b6))) (q (q (ReplayFast.packedGroup 6 0x35440ec89ac98d3052c39e867d18cf165443788331201312e57c816d03ee15f2623ca3d17bd30fe7a08446981f2c5c3c088a4948b2b6c74e8446938312dc2418c7280e304e42668651152a01c225cceb109711e463c88c0e8ccb31fc4bc86651381247e22389f51e2230e4288891e8db719e42ff86da897327d425c46db948a24ac36d85231a1d2a7e2888a9e94bf28dc5508a5e987b262451b8c3595f225fa479c80d114a23ca615c8431b652f7651b892b1442263428f8ba0939b273425d86c8962b390458a4b47850e03343f28a370cba2bf4541855d0bfe12242f2892a95431a746e6497d8cce2a644618a84888f3aa47918eb1182a2c5c5df8811083a2a821b5c2a9096e16541b58289088d0d96463897d19ce2bec57e84b715f205d40b68171090602041bb82a909d62b9c2cf88da86bf0d7c1b28b0c86d32bf4154837706d1167e51b8a3d125a01121a6c05715fa0aa41bb887515f209ec0578463182e249426b8b530fca365c09a8b950d3a071c32f87110daa2d1c1a6892d17ba167a223c4471011297e4bb875e936712dc57c8af7179a01741998d00935b2bf425b81df14be1d024c8cafd15f200444928c171365049651b8ac11442269c4c5898d02491c6e51b87e515fa0ddc1ff835d060619f44c882dd0b2a26b44db89a7155221bc513883314b2229c38d491f901a30aa20ecf231e723cec7988f3311ca3c9c20e891e89733c4c25c4c2f8eee1de447e48a3914630667898b011e46144460c42a59602112415242e391d60b8a267ca5d099d2d4e0088afd09062d4a60bc16d00222bf44928483010227da52fca6b06be297a504c83f14112cf643e810095931df41f142e39d3a0b8a0e9cb3d0512074a550c77b154125d63be87848a533aa4171c7eb1d622b6c60a82e287ff2bf41bb8ac8868f04544ba42cf858a21f416742e796020d1c294859485c7203458b8c16825f0ffc0978c2e80732c0457e84b706ee0aa41ae8b5b05ca0b8c17386451012197c0778049007201b40ee86d489733c5c25c454595fa020c1b685448a530a2429485bb140d30be131836714bd2e4e3ed88a515b62e4a615c77b1e722a86550878491e71dec58b88f30f092a7e54f877c9833203c60b4aa18eaa1df2479caa10ef912e67898b01183223cc3aa877d0f0a12e4613c511101d308e78b8c1883db07b469f4a679caa2bec3e88c7b1031074e75e8ebf10fe0dac1b181d29047208c79b480f94ce203a60cca671e55305675b8eca8fd73ad43f547a59d6a3b2a3acc7590f49304e3ac87a0827b04f43d0477b9eda1dea3bfcf6d0efd1df67b6877c96fb0c0c20b45f7816e17da156c2ad15e92dc65b88afc8d6b118c5be465b8b521ad2187c30f04bd070614181c080f301e4581411f823e196a0acc15915e504660ad811896b72d6c57e4c0d8e6224f256ac7dd15a92a9e0dd8af291a72cdc579471391a62bca205c0b70815090607480eb0481019e1c580668a5f0ff4297410d821a1c4a008c00d00211e065538ba687fb0f2c3c0431b92ba316a0d7c13907fa1024231886506360c7c0d78d3e980b193c36b42cf859e30ba5fbc5570fcd2fce2f0862697e30e84298478b883627ec20e878a82b3056409a8a1c94a32bec4b787149327294457d489d91a2264a1c0c963106e2272142c4c9050a0e021b4c481063a020c1b44be783a2134a5e7ca8510e2097a0e0c1c109a604ec13c8662979b2bdc09c8c2a973f210c298823e921701ec48547638ec61d9447e4b7d95ee06ec3a680531091215e00b8c0a8f13239c3c4439d873a2c021bac1f706e902ee57b8d8b0cfe215a030caf7099a04e44248c830ebe1d34421806101752dce6ba8aa4967f1dcc6a28b9f0c722df45b9495d91ce2d7459f494395fe25744a186f29793005c61a412b874604aa5e2c0490ac52e9e72a8afb18f22e9a5dacbb1175a117e7258e5f08bd046612d803f02312eae63d87749277008400f85ea80330424085893a802f005c00c85ea974f31b463d83f4973f322c1e54b3f967e1d025cbc7b5045a03725c9cb171eda304a5c8c39f03692e264928974906300fc1bb82a910622d9c5e7426f959616241374b27874a26242a948b9964e07a445c4b8398c2325a4e2c6c9138a2e4456b49859a4e239c4c24291975a0a4248dc9250a4101e603c8b94825304a457f45f7923617da20ac4151d3929ce6c68a7296fb1e0443e8c20963f18b4476842911c6349c3c08b1e96f7017c6a142ad9602060c1564b75885219fc64042ad87320ab2214cc2108512dce6ca860a905f20cc437438f985220ba157caa3055d0b7e16f838e8d6b254435a4b7180de34225b7c191030a158a5b6c65f170115565b68554962b3924455478b864e1e2a214cd8d1b2a2c54214493d953624f25b6c87f1d892d6e15484b700dd2d4e4ba808195fa0ddc0408ac8954f31e45534b459d7a0dac75f460b971a182c27248ab9c8222aa1face4910710fc61f883f506c122ae5a288ab11ce2ec25a2ce411cbe22ac6148cf317612d0e08b8268967b3af475f82eb06d60d8c6a34a73984229ca59ccc2118a1049e0a081270d992cde09c8463079d2c8e606874e9073206c41c4b1f9b1a365457b8c810852182c58acd7517612bc65268a3114452bbe2ba8ad695ab1974657439d873a2df21aecafd055212dc1ae4ac995fa0aa425b8354957b) (ReplayFast.packedGroup 6 0x7dc24d85e912562bec0f8858b12de17440aa8a7500b216a42ed8628885f28545a68287106e145c217882a8ec71aac72a8afb108a2c5238ccaf903f20e7c421827101950556143815505cd032e0f88c631a81028678887e51d522bec6dc8039196e18b469382c515f207bc32687b5045a03745338e55020631e43328e950f021fac0fc81f703e2162c57f8afd04e214ec28b80cb053a0b9c7a0859308b60b6438c843905720282092caf90fca07dc0f88afb15fe00e44b7838d0c2a09c409285590d462a142e885ff1a2a045c41b89b7117a1d8c488886e824b2be40fb882f03f20e344148afb0fca07c451b865d024920be57d8af903f207dc0f88aff0b162bf40ba817113ee120c421882e8d0b2be40fb81f1034e162c57d80fb0bfe2c043f289a718d209c4467461392de170429d86fa865307e40f8851710860ca20aac59301c3060c68840cb8fca052c0fc81f1181a162c57d8ea90a2e210c17385931176060c34889bb019502860aa8a50807300e45f58af915f62bfc0488af703de226c57d8a5517d632a43098b21110a1642048ca0912da2a1201cca1101222bdc57c803916b2323c04680e104f627cc5e68afb0b7a13b457e868515fa0ddc57f85bd16b213b413d817502da05c44fb84831216219c1ab84cd02722a842228c63037a01c405085c10a7621445bd486796021c6e27d8d028d0b1a1457c827b015e135c09c8aff0b7a28dc5508bdd06c21aac2e889768d0b2c041c683518bca2c840608d551a05030606083508bcb119452e875e8123284457c803909da2bfc57d8091160216f42f282710cab17443d486548bcb2bfc57d85e50cab231462a45e595f6024458085bd15f200e42768afb0f522634304409195f209ec057809109ae2bec6aa88da8b7b2bfc2acc5bd110913067898e9515fa3aa475f89030fb6231c56d8d03183231dc607436b86c60daa0d3c8c91849024657c803909da05d41ab8af902da2bf40b8848315f62bfc2ac8081012227dc397872d050e1822048caf902da2bf40b8848302ea0ddc43a808106ba0ffc25b82a916b627dc1818ae30fba1a1457e83770b1625bc33e81a718fa1cf41458793125a2ea4404809109820a24433455995f200e40b8817515f62bfc2768b01195a141e4c6898b041622143044357874a15620d3c65d146e0a2a01cca110071033610581a6807321d457c80af04f62bec57e83770072135c2be81f115fe19545808a370e3609c4608804f019a0c466aa8afa819b0c441d2847f133e0d5c3518d41019a17fc50b8d1486af28dc57c80af0a0e15f40f88af709ae1f944798a27150a11944d9431195f21c6c138827b007215f457f80af0a0e2bdc32a8b010cba07c426b87e515f62bf418886a3150a0d5c438848886af162c4b080fb1a8217fa188caf9015e00e413d857d15fe141c57b8655160221d451b865d0b1607c426b87e515fa153c188865d03e21f9457d89610bca03346348356936732ec1e448ab91562912479ca370cba07c42a7814b0ed717943b547a788ce0bac479476b8d0a0b742e8886f022e366c3b583c8851728fc14583548e3719545808af904f602bc01c850715ee15f457f81f109ae2bf46258483168e145a32ac87515f202bc13d80390a0e15f457f81f115ee135c3f28afb18961c6c4d38271009e00d46aa833195fa0aa425b838d0b160ddc57d8b5b06ba0ffc4b084f5060603ec342825f0c9e31a451e892d1012024417887a7066219542b149a795fa268624188db819a0ffa414c45b09362daa38dc38d15f209ec01c857d15fe07c4057850715ee135c3f28afb189621d432e861504e2304438d86a3150a21c434281050bfe17444db88288e3721d451b865d15f207c413d80af09ae1f9457d812592de052c092871a90e3179c58d48458d462a1457d8871169913d657e84b70b160ffc4b0830301f613d230aca370cba2bf425b858b03e2120c28b83ff050e0b9c18184f58d0a17fa01ccafd15f202bc0b8861515f200e45808a3709ea0e944bf44f595f22bfc01c8b0110ea28dc13d8c4b15fa05c42418175015e13d457c8afd0b16120c57d81f10a2e20be3ee832889eb13d43a5c4bb0e5324ac2f287e08c2b2bdc5e689b3185630f45804329946e197457e854f05ce0c462f2848885cf2bf414e855d147e2584145c30318d1032e79188a5018f2804406877b0f0a1df43aa8f39177e34a201cc58b15f205cc57f827b18962bf40b8848302ea0ddc57d887512de02041c684b706ba0ffc4fb896100ba0c0c0638af904f6312c57e8171090602044fb828707fe0c0c0b98aff02ea2bec4b78a3d007221d451e8af902ea35b201cc0390e96231c46d8a4913422cb4484403995f209ec6258afd02e2120c1c684b712c202044fb8aff02ea31cc0f887dd07fe0c0c57e837706ba12dc5ad838d0b1600e433e884505ce31ea063c0c715f212dc143838d12c2162c0ba817315f6197451b8c0d18e607c43428c690fae1f7c5118af112fe2964667898d0ba2269c480820b0a3620bc18840c7818e1d2c46387311162246406083b313fa0d4430a8a3b1642341c39440c787fe0c0c1c68afd096e25841bb835d05522d6c2c58c7300fa12bc0f8822509921a1463e87dd018e032c634873d125a1e5c178880901220ca43d3828b097d31f6143864f0c112cb65968c4298f70ae448049ad9a9e)) (q (ReplayFast.packedGroup 6 0x1a1a013cf23006a2c042888f131da23aa457d8db9007232dc3168d27058a2be40f7864d0f6a08b406e8a671caa040c63c86651d2a1e043f58adb101a07e40fb838d15fe026c4148f41004e298c24f877b0f0a1df43aa8f39177e2c5c45287a51d7a3afc2a08eb112463a7420c8c291cbe39242d480c0804f00d404d802716022be40fb8afb15fe09c430989a709ad009e5808af9071a084c57d803903de07c457e84b70b162bfc1bb896f15c62d6c1ae80a116020ffc1818afd06ee0d7425b8af915c607dc0f8838d05521f9411189a701921a1419880270b3d028626b8b1d04fa06541b58903118e0282060c7171c81026e7918035160214447898ed11d522bec6dc8039196e18b469382c515f207bc32687b5045a03745338e55020631e43328e950f021fac56d880d03f207dc0f8838d15fa0aa425b8aff06ee25bc0b98171044a27dc7a08483050e1a1c18181a70196097c3278125091e27f4060892d0b3e2f9404d412595fa0ddc580835d071a0aa425b85111e263c8c57d85590b163aa43bd807d095e1e14264877d0eaa3ce45df8b17114a3afc490891906c612fc14a88910fba0b9a01ac58b15fe2bf457d8af9006a056c12d812503e2173412880b50166184c4218c07158603ea092c035007e2be412d815b15f62bfc57e837700720e1c09286ab0d461b1436086c3150a302419441258cfe00e465b862d006a2be412d80851b161d640ad88e315fe30347688afb0b162bf41bb8e9512de39547548db903ee07e46ba841f0c1e30cc3d58a670aae10bc2e3800f046202d41d48d3d0906210c143829d020206d40818f410f021fac092853581860ffa092cf1115b6032c0928d41018618242e883550792164c3b0844a885f10bc1cf8356885f2be457d8aff006a2334309803915fa0ddc12d803f02b62c740678303034e07e40fb81b518c50e1e57c825b010a056c606858b12de173412885c7016a02cc13c8613108604fc56181b7122e10bc46488cb10de174425d8d0486531aac3518a850cba2bec2ac858b12de2c740678303034e041416e867d0bfe17445518aa90f261e3c41b882d0c1a09a4526853510ee0e1c2af41259e463aa4310813f00b2158c0e687a68197186457d40a18b1625bc09285a9027d00d657f8c0d0b162bf401c8afb12de2be401a80a10b8e02d459a80b31856210c56180cb15f2028405a8aff15fa02cc2c58afb006a210c56180fb0e5e1cb430440cb81961aac16586a304a22a1419440cb95fa00d457c80a1016a02cc4218ac315fe303461585c70b1600e457d896f0196298c2418a8d04f2312a065cafb12de00e457e858b15fe303401a80a10b8e2be405a80b31856210c561842f166a28dc32e84bb0c2a2bec4b7803915fa162c57f8c0d006a02842e38af9016a02cc6158843158610bc4fb80ca8c2b094413c8613122e3224546886f119200a2217c4b7138231cc6258a63065309e454640a1806a00e465b862d1a4e0b143da8aff181a28dc32e8ed10b163a5457e8afb12de39547548db915f2093c3f28d7511ae0cec6bf8c3314ce155c05086ab0d3a0b2c59486a31a7a15f44f18d8b18ee31bc3c087eb0bb60ca43978c07179e03ec7208ac31c920e341cf842e86531a8c3558a85181a3b442c58afb12de3aa43b1832881433a5401c8cb70c5a349c16287b51b7200d46ba833b11ae30cc53385571afe2bfc6068ed10b162bec57e896f1caa3aa457c80a10e5e1cb430a8333066a34044fb8d8b18ee15f43c086130fd6301c5e7883701f639044948ac31c9234f41c6839f18de10ba30ac035049e28dc57c874a8bb7188c44c86cc885f3c447a088aa814300d412787e5146e19740a58af912562bfc57d8afd0142298c199833513ee15f4309876a86533a747588c15162e1d440db8ac3071a0e7c7888c3e836f327448b40a1981a162c57d896f097631cc45e84b710de20cc68283a5131a2b0c0db81b3150a14ec528403595fe2bec57c81f7006a171c1d48287014222142ff40a195f600e457c80a115fe00d40fb83a9074207c42c5896f01971f7457e829d066628dc32e83770a9e052c173859309121844181886f06b620cc682891d131a24042b4876510ba2a12050caf903ee00d41d483a115fe02d457d87dd0c2900d64178af903ee07c457d8aff15fa0ddc01c80a109ae2c7430980cb0d460ca47888155090600d40678303034e174468a89b717950ca657c8afb15fe032c351882f0142135c3098a85085e3d0401c8cb71a4e1a7469e8c6f1d5236e431682c503de19343da822d01ba299c72a810318f2199474a87810fd635d46c58c0d1da22b6c22387631d39033e06785a90c6e30020aac38d09e9032e57c8afb15fe20bc05084d70c262c7401c81f1146e19742c5896f19121f740658a6302a9032e57d8aff105e02842c58b1d00722be426b86130652032c41580590a11156652c8c2c82ab153c3b5412595fa12dc0f781f106ba01f4571848d032a319a050cea915f636e401c8cb70c5a349c1628af903de19343da822d01ba299c72a810318f2199474a87810fd635d46c58aff181a3b440928f1115b60284355869d0d4634f45428c6f0ec63a74223842f1e81028657c87e503ee07c457f8a370cba2bf4495814b0e320284531848304e21daa050cafb15fe156401c8aff0fca049457c865d146e20bc05080cb03f2) (ReplayFast.packedGroup 6 0x9c2318c0d00f217342e380b50166003c4788843158607040c88b95171101e657e812515fe04bc5808c0d1aea12ec7888af9051615f413d8cb70c5a09cc13c858b1da23a544b3802708c63c8c7548db91a4e0b143da864d0c1e30cc32e8a371afe31dc11b855700f2232446285ff191203842b285c7016a02cc00786fb11e2210c561855317f207040608b010cba28dc2c58967191206c4437848d0e5a028460385230da6064c13483b503121a0430283ba818339045c483f504fe1fac5428adb0c26048c47586d31d3a064c0ee8eb10d22119c60a8a0502aa20340db4079825e2c0451b865d15fe303409284bb15f20a2c2be827b04e609e42c58afd12ce009c008892500f204bc7888ed11d523a546dc8af9024a0a2c2be827304f632dc3168d27058a1ed43078c330c9a2bf457f8b01181a35d46bf8c77046e155c0608e4107ea1fac56d8e49146e197425d8d8b04f2162c33f89670fca1f842ed82250e5e061c4688ac3164e0e7c0f485b71e82111c74e88030c26267c1488c071a7a159c4c28514830f2c043f08a370b162fe44588d9b0bbe061c1348199032606a42ff826080f315942e380b307521bec421827f00f22b0c64f8bf90bbe2a340cc819303521cbc2ff825f02461b4a0dbcbbf1e7202463ab809083632c0441081b10d12085448040e18bfe2c0451b865d0fca24ac42e8c070ba20382060c12f160228dc09284bb15f20a2c2be827b04e609e42c58afd15fe259c0db8b01146e197457c827b04f21f942ed80c1044906de2b285c7016a02cc2d1884315862fe42818a8d0332064c397888110d504be57c8125051615f4135827d04e6162c57e8aff12ce009c231838d096e173c56184a309862fe44638731121204ec0db82b905122354097840706e10a2e57e8125004e2be40ba816d04b22c0425d8a37124a0ea4127872884b32be45a78990844b2c0457c88bd036e21bc4688b271a090306397872d018220742ff825f0a4624aa111c20b0d1d026e13d827915ee162c4b3809a82ab119c1758a38825f2bf41c684b712c2177c45882b90a8a16ec097412595f207dc01381f9171204665088afc819f3c4447040c195ca1e7c2eb40a18e5e1cb460385ff0a76310a04dc1b7151a3224351820a81231dfc4ba40839e462044223877b1e222a7c3c24027804e2bec4b78aff116a2a6201ccf231d521e044528b170ea23a74758891e804f2be40138af703de226c57d803917d629542de80828073009c57b8af903de226c1398afb15fa00e4580838d0b7a0d4457d8afd15f2009c57b8039160207bc0b6817109061c6a041c591164100e657c802715ee07bc1398c830b1a226c57d8aff15fa25bc51b8aa1007228dc0b8897f0a0d00e62be85bd00721aac35185ff150a174441b87210ace25dc52f822f0e9a11e41b38491147d00e61ab85e517b5009e57d8aff004e2fac048402795f62bfc4b7809b1602009c2e38ac10a69009e04d8b01071a2bf415484b715f2009c27184e915fe0ddc01c8afb12de02840ad825b007e04645a08213163a033c43c80830b52332c47a8c308143026c5808af9004e3b442768afb15fe13a45ac8039196e18b469382c50f6a02840608afb12de2be42e086131582236c26b40c19aaa084c580838d15fa12dc7a0858b06ee2bec4b78e551b722be446d8ae316b60d7426b8b1d1aea03ec139833b11ae35fc6038c771866065411b8c790cca0dac26040a1807232dc3168d27058a1ed404d8b01071a2bf415484b715f2009c76884ed1e822bec57f85bd09d22d642ac858b06ee3a544b78e551b7205d40b6817115e2120c5718b5b06ba0ffc6ba80fb06060cec46b8d7f1866299c2ab84c11242246426880a10ab2246449084d1123a162c4b785c10a76146c182885d1026165443787ef0cae034430040a1980e097c33e864f06d6300c145409b95f625bc57f802715f213b42de80358c32318c3518a85153100ce1818352804f2bfc57e803915f62be401a8b01004e056c04d8b01071a2bf422486450322197c15484b708862d0457c8375047600fc0ad8afb15fe0ddc01c896f03e207e40da80a10b8e08c405a886116de120c02c815516e200cc1788a3d10a227f4061807c8143102457c825b02b62bec2ac858b12de233458e886d019e0a6418185a915221f7404389110af61cf468380c0813702842e64027806a2c041c6858b15fe2bf401c8afb12de009c56180fb0142093c092809b0d562ca435189e3180e2a141058a8c824b162c57d8aff15fa00d4580838d004e2b0c07d8377007225bc57c824f0fca096404d8b690afa278c13e8613180e06540928a63036e2a343118899180a082a092cafd16020e3456184b718e62d6c1ae88c706d622c2061cbe91539030645388928143162c1c68ac301f625bc57c85c7016a028413f8c4b04f2184c09f8c07150a06da050c3b31381026e57c8afd02da05c44d04027807232dc3168d27058a1ed401a8b0115fa12dc2888f131da23c8c33f8afb15fe0ddc74a8e551d5236e457c81ef03ee07e411680dd0206362c3268d7514ce31e433287810fd62b6c40680271d2a0b1431687b5045a037472a878103e20e342888f2315f63aa434e82cb09ea34f4414849f18de3d043bd87850efa1d5479c8bbf162e22943d28ebd1d7e150475889231d3a25745da4027804e02d41d484830186))))) (q (q (q (ReplayFast.packedGroup 6 0x162c57e8aff03e207dc0fc8517059213ac2418287053a03242ff80cd0f5225fc05a88f7074e10e407e82b5163a24043f28595055a164c51f40c1818225fa09acb01096e0494097857d13c609ec04d88c71196020462c412f95fa12dc57c802700222bfc019817302da0d942418b530736128a092cafd15ee25b4565858b15fe07c40fb81f90a2e0b2424182870169018e0198af712da2be457f896700c613b462386ab150a1364111406395f200cc0138afd15fe28f40978af712da2b2c2c58c4512ce018c2e380e10d1e250c4098a791192231454285ff188603342918bdf00b211740e08125129e28f456589810cba36942a7844d0da6294c3eb88b309a21c7c42682ae824b2c0409a854280c72be40198afd15fe28f40978af712da061c57c803315fe28f409780c100662bdc2c58acb03e22be451e8aff12da259c4c0867912fe082c09b8aff00662bdc4b6806304e2196a031cafd096e009c57c8aff12ce00cc57b896d0cf2082c5608a3d130225fc2c58acb03e20b240fc81f715ce018c1508a3f024a1ea436d85ff019a0b8458e8c410b2a0ad40d98384826f04dc09f8aff12ce25b433c820b0db621ea09fc743163a04fc6204187960212dc09a857d13c609ec04d88c9118e231446585ff0a862c4c5104135804e2be40198af71596162c0f882c9002207e40fb8afd096e28f457f896d1596162c573851709060a1c150820b147e04942ff80cd17be165417082b5120104be0b9817517bd04964b3887a810b00cc580898115f2009c008825b010a2bdc565858b02b621d457f89670b9a2c7412581f10cc60a1c33a820b146e04fc07e40db827e27744e58901031213f406d40fd96022bdc565858b055631041cc883501b6079c48040e195ee162c57c80b3166a02bc57f85c712ce00cc531833300f227dc13c8c3a816b2bf415084eb016a17fc064c1a70d9e15c423f82b4818328dc57b896d0b16259c57c824f0afa278c13d809b1192231454285ff10ba24aa05ac2d315fa0a7414383770b160d741ff839b06060ad40d380b51201026e57b858b12ce026a05ac0cd0b29026e26c820b00f32bdc5658d2f0cc5018e32e80330cf228f457b8acb15f2145c12786db04ee232439789f7013615f2019ca1115f2018c0ad887500662c0403c8b5915fe259c013846315fa03042e38233016a02cc0648139099a337c5cf8d9f0256204c1318c610b16303400788d300b2178431440c995fe2bdc5418afd01822bfc57c807915ee02cc11985c700c6056c43a8967004e118c3478813118a2e2413f81350bc2097c443898e81832be4031859704e62bdc2c5827910ea2bfc4b385a90c4e178440940bf8b5223d2031caf915fe330446288c900f213b40198b010bfe28dc32e89bf18c5017e3f78805161d00ce57c807909c613a45ac8aff12ce009c231838d00662bdc1398139099a097426e86511906191c2c6804d017e017c0ad8b8280bf2be40198af700f22d6457f896715fa01cc02f85c70d1d017e57e802715f200cc57b827300f22d64231838d099a04e4323804d1906163427184e90ca203f420484dd057221944f98aff12ce241460b80630426017c021887906e20d8c1c48301109e25f205fc04d01fa0ae457b88b50ea6241448981af007601b40eb887906e60e24180884e80e7231c4658d028067284457f8967004e00cc57e85a911ea20c2019cafd096e0e3457c807916b22bfc0398033118e232c3774033871a009c231807309ba0ae457c827301c22bf42c58aff12ce177c4848569185e1db43b880330b8e003c4788aa680670e3401384630ca2102409c84cd10ca2be41398afd096e01e427184e916b2084c129887906e21f941b18033172a04ba019c65f076e00cc39e407381c2349c1de8afd096e3a5433f8511071a2be403c8ed109da3d042718b5915fe009c2318f231b7203242e38233015e02cc65b82c50f6a19343078c33024a232446388c51196003c2ff84a5102634f44138c6f030e390449282a9025e0ffc5ad8819068e09fc09a86e900e635d44d684810aae033405f83070181049657f85c714ed03260708afd096e0e3457c807909c613a45ac8aff12ce009c23182130192234457187b914c6061c1bb82a9025e0da409a86e907f2100443283b10572102407e887900ee15a4180836313a503260708d27077a2bf425b8e950cfe14441c68af900f23b442768f4109c62d6457f802708c63c8c6dc81251192231c46288cb0bfe1294064818795fe259c4be40c99c820d341bb83ff025e180c6ba8cb716b609fc09a841f058a26b454280cd0c1e09046198d3d103231bc2ab80c10c26094c6c98ce501920c1c1858551104904be57e892516a5049657c802700f203841098aff1162177c15c8afd071a138c2748463124a0ddc5a9813507f22354243887906c60d72070caf9182e009a060ce571b163aa46bf8c7707ea1fac5d88bad12e23a747588c15162e1d44406877b07c61df43aa8f39187227d466382eb10ae2052050cb0113161e7203cca11024a009c57c8afd00f22bdc1398bf1099a312c2be89a913e60ea40ba8171049e2d242418259160212ec32e8b27146e07a40a586c90f462b5c2ba88ee80f32bfc57e807914c6049457c8335066627dc2be858b04f609e44b385a917e62ada03cc12f16022be4092828b0afa09e42c58afd15fe) (q (ReplayFast.packedGroup 6 0x10f42238af704ea1a7408c841115f6249451b8b5902ca110413b8aaf047e210c4ff81a1001e135a220c7dd0881111e34e8a370fba2a0c220cbdb15ba16cc28f869b0dc635f221ecaf5027e046457c8b5909c613a4208843986fe2bfc57d824b150613b41b285d115fe259c2d481e1020e1ea2208c13f15f22bfc2768af5082210be1b28cdb0ca9104657c837b827e2bfc2768aa115e609ec51b8af50fba056c66d8c55118a17fc1bd8c630b66147c1828d7d00b22f9a204c0ad15fe259c40085a90b16204c0f0853917aa1692148caff07fe16cc148437f95f62494579818906d609ec0ad846300ae0cd405b807f0e2617dc269848105460ac425481cb05a22cec1bf841084db2c041548b4108121124579818904f62dc41b7835884af095c136440795b619ec451440597422bfa148caff146a0a421ffcaff12a2361a1e5c4ed15fe336c62a895f1b990eee2d9879a839b3ce40e643b79e463c647938f3b18920242196caf30d3a1964382870904f2217c20141db873e0dc20a6c32d03b5051621d849b128102ae3ee80ab0a6e05340a2864f0702315a1dac05909fd0cc67548b9918da229458b875106610ec62d580de84972bdc13a8af30a66249c5e6816d173d01365798463063e0134672824b13ed0ea65ae88e719e1069e72a81a715f50e6e13087331685069e3c481a686db1f741b6439988a624741b3890e8717278403340a18fba028446e85771a210a6e7988f3311ca27ec67840b595e6118c40380b50c35085657985f102b61e543c7886f114e070441981d111fe245410a89d9161e341c14d438991220eaa1b2c7dd06c90c061808af2870f211c242418795e607740c3402791be239401343859e623ccc472878a859f0b3c0c9437185aa329214fcb0108920a7a1b6c70d0a4a35f21b5caf302b6049456f852086d305cc033413795f6395409b43658d562c121b1caf71b1619fc3ba435f9e263c8c74a8e9d0a51047e2958a3d023d0d763378acb13da29544c0893086a315d44ea434d8a8227d21a3c57f05c10cc67248e5f18523a7401c84b8865302b42e88116864710f41c5899c862b34f457982ff04b1033e28880ce810709f41358b170ea23c8c1458c3901050c1e17588a4860327dc29942e787fa3652171c9f509be0a2a170c5750c5e1682169c4bb12690b261f98afe858b09ec4fb8248856b199c5ff418982b60622159c0ad15062e3c5e742af9e6a1d3c6c48412855b22b460c42a784fa2c5a150c5ff1ae50a464a8829110250a564218d8e836327d461c88110ef60f8c3be87551e7206c42888f10852316bc56e428b902e31aa13eca69182909ae75487ea84c3259c42d425d93ce27a402f862a84b3328c65b822311f1094e3188a0a849f2bdc09c8273099a31820edc4070882076a125cafb05660b4c19141df8b76101413141d995fa353c6a881df01b60764562835c81832bfc0604239807a28b2119c4ed072a1282112cf231e262c0474f8eb1182a2c5c5df8f390a9a1e6478b89f51502331a0f3cd3b03ce2bca0f4cca303d106ce6518cb70365088e651890c843b1a0c63f421395fe22d462a41ed93ea06c478b80911e4e05544118017164507a665b82ff0629079e693868d116d075e5798a5d0d3a11f20e6c155012106ce17f845283633ce42ce841c835f29744c48a370a09069e72a8afb1756114a0ccc80f1022167479141938ee60cf20c4c1cd030f09ec5e24011802204fe57f85ee826f31e43324135974e31b463b893b13d504be09c827308c6249c67281ec824b09ec6cb4101947a1752070cb03118e26542b540db9a9e35440ef874103b20d7a05ac279190902ce51b8cb4810b138c25a84a680c72cf41e540339e821d52008ca110021009e02f85028023036c58080630066004457c82730b2e2bfc2e381ef113626044b3868f0169004606d8063004e2be400880e109da190c04280b3074d038657c803315fe018c0ad825b01b62c0457b858b1596026c070898112ce1a3c46487a881fb3ce43ab40e195ee171c1058b1d0cea198a06dc063004e2bf457f88310183259c05f406395fa03045808af900c607bc57f80d180e63302066c1011549030657f8967153200cc57c8aff00c607bc44d8981016b232446287a880f339041fa82e280c7009c57c8aff12ce00cc57b858b159625b4031801100f213b404d820b016a2be457f803315ee026c03c84ed13022a0c3d440b59602030413b88c90e5e15b46cd88b116fa0b2413482890169030657e8b01055212dc1bb85ff15822f7c040835d16b624b4573804510122d9c67540b595fa0ddc25b82a907fe0a9c1a9833306da0d1c131409b918a136203ccaf9004e004457b858b15fa2bfc4b38033016a171c05780b301c201e40138af915fa2bfc4b380b50b8e00cc57b896d01c202cc05780111596162c4c08a37181a03040648c350afa2fe413c866f0136036c46488c5195501e65808125025e03242be88c704f201e2064c4b718b1030651b865d006626040138af915fa2bfc2e38af712da204c07080b300222b2c2c581f103ee08e428b812509d60a1c14e80c90bfe03343d48a2b11ee03f41d3843914a6292c3f782b51202087406886c9055a1f7c2a540b595f2009c008803315ee25b457e8aff026a00cc57c8aff130228dc0608a370cba00cc4c08af9004e004457b896d1596) (ReplayFast.packedGroup 6 0x2bdc5e68db303de0a541d080b91a0105d61b285d1146e1f74150817504bd020e2e88107118a20b45e78c951c822c545d88e9d175a302c041418b8ba228dc12f85ff0792289409d86ca82b32bd406487dd06ca2bfc57c8af301aa046409f8a830ba2004c0c081591e82227c05c81891382120c56f84bb050e36745e541599b72328c3b98af31a7a018c3da813f0232035457c8af501920d9457f8a830ba2004c6ba88d71866216474a833b1afe349c0ff8a370fba3b4413d8e5514ce155c0ac824901720a5463b8ba704d6062c083872d0cce05d20c5caf3027e046406a8af915ea03241b28aff15061744009827b02b2092405c88431586097c54288370bbd062657f827f17410606579827b124a27dc124812515bd05d623489570d2203da0acca3712fd004e32e8a370fba09ec0068013066a02dc4e084bb04922f2c682817481932bcc57c827b027e056c06480b9009e16640a7c563032d032657a8aff194604fc08c80d515f23b44579827b1152063c06481f717223d045418db90ee634f403187b51aea235c619833b14ce040c09b81f11caa056c0c48517050e053c74a8ba704d61f7451b85ff02b207440e48ad51afa21fc28f8e410ba2097c1988469064d05662ff8a370ac601641dd85d104be28941e4846512c9053e5568aff01be15e434940c9827e046457c8af304f60354454818f1caa36e465187731a7a018c3da8d7511ae30cc19d8d7f02b608ec0c48af51da22bfc791885f111216a45aa80b90fca0a544218c770aa608dc75484c909862a0c1d8832f1d2a155c0648af308b62e445ca818b02b103267a08ba704d603245798d8910fe29ac22b861a81930cc472089510e2e2aac46280c91e2217fc56a8a7103022e4c0a789ba831f24941b541758d9205d4577410192a628cc34f40f79b1631dc58a803881ab035407acaff03a503ce3c38db881cf2c0415484b708920e740b2848281ab076457d86831cae03cc34e811915f203545808ea9027e0e3415484b715ea1f747688aff09da3d0427484e316b2328c3b98d0309f22bdc5418db9001e039c4928b01071a0aa425b844908860a7c1ce8165170208fc0c281a3032201fc12b82a5090212cc02580f700d9039e42987b5045a193461987d113b631dc63c8c7f01ea2544333852b147a0ffc08089bd0bea16cc62b81ad0cbe063c1ed83d71116191454c832105ca039a0ecc0f302322be406a8b01027e0e3425b8aff16b22bd46aa8ba31a0613e45d08af711a219c42dc40f395fe03cc0e9ca63197d03ce69e8ca30ee62bcc03187b5045a03cc6198db881e72bd457c80d5023204fc58084b705520e340798afb03a604fc57c8b59023203545808d0319461dcc5798d3d00c61ed411684e309d203cc1bf8d2703fe2bd457d86831cae304c76884ed1e82006c61080bb0f560d140608e41173231fc508827683a705343418e5719461dcc5798d3d00c61ed41168c13018239045f687d11d523c4c76884ed1e822e6463f87db14222b6c74a82ac829b21fc1f782cb0e2503d672b8e4117322c042888f131e4623ac03c881f1d2a09ac20340f399461dcc5798d3d00c61ed4609811915f203545808ea9027e0e3415484b71e263b4457f84ed1e8213a42718b5915ea35541098cdb18aa340c11684f91d2a231426185ff01e6349c0ec80bb0f560a4472088190aae104c579813f15ea2be408c80d51602138c27484b7071a35541098b5909f203cc1488e4104da015c2318e9519461dcc69e80630f6a08b46098d0315fe130c69381d901761eac40c855719b6315446285ff04f63aa41548f130fba3b442768f41063e05342088af316020e3425b8d8903a629ac0de80f507ba0c1c036426d827e2be408c80d51602084c74a8ca30ee62bcc69e80630f6a35541168c1316b2340c57a84e309d22bfc25b838d09f2130c0798d2703b202ec3d58a670aae39547548ed109da3d045cc827704da06c2209c3ef08231f6c56d8c19162e229413683f487df2c043ee854105d616ec2928a06860f14b4503429195fe258c33388c3174109de74a8b010a22005c636835f1852397c724826d98ee36e20eccd3d194607fc6aa8af30ee6018c15484b71842076403785a907dd06c672a8e95160214447898ba71c9209ac1af8e5f15b630a460c8019060e2c5a079cb0105522d041ee83d704d9035657a87dd027e2be47688aff09da3d0408c8f2319461dcc51b865d08222bec72b8683124a10f434e868d05220db4720844715ee36342268d2710a60d9456783390f6a277c348871118262fb43e880d5066a11e47548d3b03fe10a46108b991b2a31fc3ed847d01e616bc5378e9518da229458b875103623ac474e88eb01f3182c6dc40d588222bec3418e57027e2be4276843d052239046518773089a214c3da8c1315ea2bfc22389df17da1f4432e8a370d3a0ce438887dd0a0214b41b68acf0d22349c57b868d023224947688f4109d2138c5ac8f231a063c4423e827708f234ec0ff84291732121c57d86831e46012c18f806d01ee03d407c841301aa3a542ab8c6d04d62b6c406877b07c61df43aa8f39177e2c5c75488a4890f31fc2338ea90fb62b6c406877b07c61df43aa8f39177e2c5c452848598da11fe5088e9488fb04fc57c8af509da2bfc21e8a370d3a110223cc463027227dc64c444d95f204fc57a84ed15fe))) (q (q (ReplayFast.packedGroup 6 0xa2418f803104d2047e08f83ab16660bda07bc10d0af2252c055826881cf046409f801316022be457a8039008e2bfc0078a83089231c45c081a10b3201f64b1833f10022532023c11901aa004c580813f071a030c651877315e634f403187b5182600e408c80d500262c04754813f071a144415484b715ea3c4c791822d172e1eac3ee8af903f207dc57f827b028a3d040238aff00fa1aac3518ba0808f2bec72b83450d062494231805709d6145c56f89f706c23b4402386df04e2053429680e70d46040c5428c7901ee31fc401881f1725039e0fc8afb124a27dc02b81f715be145c27586df1da2118c3418e5716020e340a28f411d52144415484b71e26281c1f0831705da39045cc8c7f1726207c08188ea81872bdc6d98af880fb04fc08c803915f22bcc06a801316020e340fc81f704f62bd43ee82a9096e030c492846300ae13ac28b8adf13ee0d8436f852d140e0f7403e8d54818703540098b01027e0e345798af9007207e40fb81451e8235d408c8db31b1634f465180c31a4e07fc57a877300c61ed433f822d18262e5c3d58e5514ce3b446dc8103026e039c5d3847e81ef39241f98e4081cf2bd43ee8b011d5204fc1c68511055212dc7898f2304d62e4c56d8ebd1d7e15041f7880d06ce2474491874108320a241348bb103362eb47208b1518160892061c01315e600e409f8b01071a046415484b701aa11245a08b81073a06140c88af903f209ec5b7804f0906030c5664039823203540098b011d5204fc1c68511055212dc57a8f131e46328c3b98c731b1e0cd41998af71b163b4433f80f715f236e400782c51a76064c3da8a190c9a30cc01c868301ce0e2c6938f410d3a1a343ee81ff184231dc11b812b1cae31e463f8d7503ce2eb44b8881f04d62e4c56d8ebd1d7e0fbc406891d12460a241128269023e30da095c0131602035408c813f022f12dc6aa8c7281ef046409f80131602035425b8c73066a2be40c080398026046406a8017960204fc25b8c730621004e06a8119027e3c8c651877315f2005c57d8e570d062494768801315ee092c26682751b6607bc1c98b27071a0e8c7a08f1115be2bd401c8119027e005c57d892515f203540098af71b660e8c56f8c4c8073349c42988bf146e345c3468b490cba0db43da89df1c82289c1d584030d22304c07984650dce1f4469d81ff085200665cc8c7f0032197457b8db3071a07bc2668b2704ea0cd4205808f18e612ec1818d0508ea225a00cc4eb00723aa45c98484802704fc57c8119002e2bec57f8925003228dc00981f100a307e40fb851715ea09c40288a830fba0d4407b869d0756275c19482688027006457f8013020b1a7457a80ad15060d9432e8a8508060ca4387870b112e15d45e58aa31552131454c40f78ba219743ee8adf146e2bcc13d846313ee32cc26983610a5a04ec36684db0e461c7c5a140e38976041201ccafb1e62119c1e98bc08027006409f8af90232035400b8afb15fe2bcc57a8a8306ca174400981808033035409f811915f2005c57d8c7102ca038c19a88431586249455784830256298c0418af5001e36e46538ca3003209ec0c98d751afe31dc3418e570ee619343e887b5143230cc63c821d03b63d047688a111d2a1e0413580f70072344c33585b881ef2bfc1f988ea81c704fc08c80d5002e2bec57c8c7102ca020c57a800f124a329c07b8119027e035457c801715f631c457a84bb010600645e5830301c62c6207bcaaf108608fc4448ac303421ba409d85b881072bec638823b15e60a141bf401795f2035408c813f002e297408d8017010607c457a8aff02ae046400b813f15f2020c57a8aff001e07dc0fc8a5d18e2258c54180f7073e126c08b827102d60ed41e841178a2e120c08b40f795ea005c57f80f682af0d9451b869d0fba0eac1b6835104d22a0c1944155964e33ea08bc287053a1a2c15b408395fe020c57a80d5027e046400b800f015a05541cf855311a22a0c08b415595ea005c07bca8302ad02467588f23177e204420e809102aa302c5d68f2301ee3cd47938bb11e2e006c67e855482ab3c8c14588151e2e0edc79382ae822f29740eb8ba3065a174406440f78b0a2ec41c240c9822e097c134858301f5020e00b8a5d15f2035408c813f04f6020c57c827b002e035408c8018810728dc34e8af506ca1f7432e800f0492227c0b8816d144a120c4c585d118e6301c67f4019801e217a00bcaf901aa046409f8af3031e2bfc6dc8af515e6328c3b98d3d00c62be413d80d5027e032469383650fba07fc0ac81f103de07e40fb8b9702061cfc32682371d2a155c54185d1002e0e7c0b988290032015c532813b09b62e8200ccf1115e605cc1b28aff15061f740f8873f1d2a07bc6c58d7506a23b4472a8ba704d62b6c7548019020e2e8200cc65d146e1f741b28f23054217fc4ab8b15080626ec74e8187101a09f47588b1702aa06da00bcaf501920d9457f813f02322be40ac8af30fba07c454185d106a207dc0fc865d146e09ec00b892500ae13ac28b89f715be158c0c58b11118a20b429686cd0e4633a200bcf4115ea2bfc09f80d515f23b4433f8d3d1946032469381ff02b22bcc3b98063172e040c3ee81f10e7e3a546dc81ef0c9a08dc2ab8a831aea35fc6c5835106ca39545d3826b02ea041c0418bcf002e006417580f6831f) (ReplayFast.packedGroup 6 0x3b44006868319461dcc17f8cb7059e1ed46098f2301be395c50883ff12ce3a5472081951a4e28dc08b8bed0fa22bd46ba867f15060d943ee8031190207842e88db9171a2e64083872d08d21e04474895718361a4413e811f0311065657c801315fe16a41ff8e4114223a544b3858b01be395c69e8223001a2bcc2318ed10d06328c3b982ff196e0b3c3da8c131e46056c47180b5021a2fb43e880cb15ea35d433f803119022e64636811f021623a460d827d03132c5c0c3c75118ba0242085c4e51b71032e5798d1310fe042c07f80cb04f218dc31340a1946e16a44608aad0cba028206fcaff007316a45688cdb0071036656d8b17008d033e58b828b0121032e2a082eb090208e2034c8a500d1024661c8811029a0f8c019c77d02b2033c0194069962e061c1f14047977e203c01ac16302b22b22006cca30ee6004c17f8cb7059e1ed4609813f1e462bec72a8035073e046457f8ed112d616a412981a115f236cc6c58a1915ea35d433f8869190201f4754886115062bcc69e831502e6317c50885591d2a2e9c09a800d03e207e40fb89a3036a2c04788804706ca2b6c4068db9175a307c0cc810708090036651877300260bfc65b82cf0f6a304c0d0813f006a0e7c08c8af91b66286457a867f1b1635d44348c8100fa2bfc2d48afb10c22bcc5088e951d520c5462f8ba7026a34f4541858b12d6094c7688e551e462b0c07d8db9175a307c0658c070312068c01a8af900262bfc2d48afb10c22bcc0b9813f073e068422d8af5023236cc04385531586162c07d819504f23b446ba867f1d5234f42ac8a111d2a328c17f8cb7059e1dcc3da8a191b1621a4640831518be2e9c26484c31caa36e45d68c1f0196062460382510fca278c609807d026a088c4b5825304762d545c8832f001a01a460d80df04fa2c047888b1705a608540618adb00b2036404841a39a4e0ad472081a7082a20541458eb104fa225461c880b1022066458089af01bd065657d85590b1625ac2d4825304c2142460086350a7618cc603848d032a1e544378d07106618320d0c13f006a066e2768af8833319fc57d80130c32349c17f8cb71e46328c2e882b504be39040d38469082a205414586911d6209f444a874f18720eda0c9c7dd1602038c25d8ac30aea15bc2e88ae51a2206a40d588fc806b2bec0098c6500690646406818f914a062e0a68b170f0a061e5df81590ef906167588c15162e2efc0cc814d0f0a1df40ac803312d20d34470418182ba0e6a0bac3f709e2392c1e140638ee6018c0c940339e7600ca0b1cf390efd056679c803282af392c40d414d9e821dea0a2cc7f0fd504de3ec87ea826b155c3f5412b98fe1f6a08fcc7f0fcd045e1fe8668821b30843344027930e009a030c06115e501360268afa81ef1ad457940e7852a2c0a06fc9c1160503561678b1e818f13b40ed40c386a22bd205fc25903d102160428b02817702fc57f40ab83d6058a01ac03509f62bea01ac03515fd00c61678d3d0c7216040188af280fb1eac533403599461dcc0098cb705fe0b3c3da8d3d0c7216043348af31e822bec09f8af9006a2c047898af50cfe01f405581ef01ba35d46c58259017616a406f40bb9b72328c3b98013196e0bfc16787b50c7216043348c130f56299c6ca8c5f026e3a545d3826b0a2239547918bad08be3a7413e80c68157004c65b82ff194634f431c8af9006a01f409f8b0115f6045c2d48afb01be2bf203ecaf51602144457d801312d616a46518773196e0bfc16787b50b0219a47a08e55182604fc5ac82131aaa3b4440988f515fa3a5468183791c8202ec6dc8b5b17da2e647548a6718ee04d433281b11c922f241af404795ea237c4dd8949068e0d443f787e30a1900d657a8a8315f625ac01a4039918a18642e887a88063314443e852e8027004c662400b94b6002a009c119027e03540098b01071a030c0238039023203540098b011d5204fc1c68511055212dc57a8f131e46328c3b9867f15f236cc0fc81f71b1635d43ac841f1b72183c61987ab0256046409f801316020e3406a8af91b662bd46518773007235d420f860f0cfe362c3ac804715fe36e461987ab001e07dc0fc82a9096e039c4298103046e01f449285171da202ac0868a5d15ea1f7434e813f16020e3415484b70a5a00c45fd8a070b760a3c07b8e9507ea390427b82ef16d9043665981e7175a392c41c847e81572c041c58f4109d6297457a8db90fba1a7433f8ea9027e0e342888f131e46328c0558af50fba3aa409f8b01071a14447898f230a5a00c45fd8a0707de16ec5c9828f0aae03dc74a40ab9966079c0eb8bad1c96206c4bc8b9307de1a4418f811e80fb04fc0098af5008e046401c8af915fe328c073885302060354580896314ba36e41c68db30ee635d420f860f18661f7434e81f100fa2e9c74a810d0af222d44a587910156127443182e104d101f60098af5008e04fc01c8af915fe2c041c680d5150607dc0fc814d028a01f20a6c01315ea011c09f811900722be46dc8b01071a03546d98ca30ee635d420f860f1866039c42981030cfe362c3ac87ab046e04dc34e8ea90a220aa425b8f131e463d047688b9307de0a2463a869082572bec72b83450d062494638838b09d6145c4298ed11e82040c63c8c7f02562e4c3c0847e82572bd43ee869d1d7a3afc1f78923123a)) (q (ReplayFast.packedGroup 6 0x2b6c016880d162e2efc0b183e30efa03f479a88e100be18fc474875d00aa395a02fcc1b1d620a2c4fa8ebd0a82248c4ae8bee806f2bfc57c800d027e0464018868319461dcc00982ff196e0b3c3da8f230b52259c01b880118ca057472b805f088e2bd202fcb011e262bd425b8511071a3aa46d98db91432193461987d1016a21cc081869118f204ac7688a1115b63a544068781031d00de57c8119006200343418ca30ee6004c17f8cb7059e1ed409f8f231a7a00dc693811700be2c047898af50a220e3433f8ea91b6636e46c5864d18660b9c5c682371aea0c545d681571da2284474a8c6d026a2b6c406814d0f0a1df40ac8bbf162e229413e8ebd1d7e150460d892312ba05d205ac8010b1631cc5618a630b7219ac281405f99461dcc00982ff196e0b3c3da80371a4e045c69e89670b522be42c58031001a1a0c609813f1e4628dc57a867f15061f741b2865d1b7230cc3d58ed114223a5402f81f103de040c0618d751b1608dc18a8bad02ae31b403480cb183609f458b80ff0ea220340a687850efa056461c828b1d523ac44fa854112ba06cc05a836280bf004c5088e951da2328c3b982ff196e0b3c3da80371a4e045c57a8db9186619fc69e8af312ce16a457c800d027e046449280310d063c8c02f84b70a220e346398ea91b662b0c19a8a631b16366c2ef89f7156e0b9c4a88b8d1c82042c1fa802d162e1d44406814d0f0a1df40ac8c391aea0c545d6863f18360a2c0d98055186d017e01b8af506ca2a0c2e8865d0fba004c4b3858b0062043409f80130062046401b8af51d523c445088e951da2328c3b982ff196e0b3c3da8d27022e36e4619867f1a7a2bcc4b385a915f2162c00689251e460cd453189f7156e14744a9895100be39040858adb101a05343c2877d02b22efc58b802d07ea2e341738d8b04e6249c073410d8976038c57285751a2223140d48ab711fa151c3b2876f089503fe754813681970d9431f8c1f016b390472b8667179d01a67988f3311ca26ec4fd85bf024e18a202ac88f075100b657984631a7a004c4b385a90d060bfc65b8ca3114a09f475e8ebf0a82306c491895d18b618fc474875d1cae362c12989b904e604e4175802d1b2100de0098d3d04460034579846312ce16a457c858b023200c43418ca30ee60bfc65b82cf0f6a304c09f8f2311c6056c08680b501962bd433f8db918661eac7688a111d2a01a40098a111d2a3b4469e822319460bfc65b82cf0ee61ed457988e3021a304c00681190b162be44b385a902b602d457a8db918661eac541867f08c6032c09f89250d0600dc0f881ef020607e40fb85171aea362c11b891b09d609c402a8315046217445d68d9102ae04ec63684db17ee2a1416486dd1c82211c31f8f1118362b6c07f4037801a00c408c8af915e6056c09f823b16aa062425b82a9071a11241ba8c730aa6120c53184c909860b5c01b8ab712a21f520c4c0131a7a088c65182ff196e0b3c3b987b515e6238c0868c13001a00c42c58af912ce16a40ad80b515ea36e461987ab0cfe35d459c8b8d046e118c0658a111d2a1a0c0c58d8b062a2eb40ab8c6d17ee3b447918f1115b606245318ab70a3a3aa44a9805f032106267888ed1002634f41118ca305fe32dc16787730f6a2bcc471810d18260034018858b15f2259c2d4815b016a2bd46dc8c330f5619fc6ba8b39171a08dc23180cb14223a54341818b1b160c545d6815718da2fdc56d865d146e1f745418f230976041c75481850066306c72b863f0c32094c0c48e4080d32c047898511071a35d47548db31672362c5c68315046e2eb4034418b95e633e40cb89c283132f3c2e8872d117103fe13e8b17001a2bcc2318af902b603fc0188f23177e20440a687850efa05644d2828f1d52061202fcf311e66237c4c388e513f6017c6b5410795ea15d406181f101c503ce56d880d031501a62fc815715b631b40c8403382ae31b44528b170ea2307c60d8eb113ea30e4408814d00661e12018c031027e066a018c119027e00343418ca30ee6004c17f8cb7059e1ed46098f2315f213a42718aff1da216a4018880100d200c42048af480d32c047898af50a223aa46dc858b14220ffc4b385270a9205746328241001618d474a8e4100b218dc3198e5703c203cc3e886af00d2349c3ee811718662e64636814515b620340a683e30efa05645df8b17114a3af475f869112420e22034cf130d06041c6ba85f911ae2b6c619880d173205346368068830f306c153411f91d2306c7688f2301be09f45fb8186820f36245a282eb063e078a06fcaff0b521fec1fa838f1d2a23a44a58be31cad00c60098ca305fe32dc57a867f1b7235d40188b8d027e2be476880df1e263c8c58085111946004c65b82ff1a7a04647548a111d2a2bfc2d483ff1c82041c6938db902162b6c406814d07c61df40ac8bbf162e1dcc16787b5022e30cc5ac800d0d060fd4452827d1d7a3afc2a08c1b1246257431f80f50eba340c6c5410b8ee60b3c3da8c13022e2fb461988190bf204d475e8ebf0a820fd4491831a820f04fc57c801315fe16a408c80df16020ffc7208a111d2a259c2c58ea9071a144457a8f131a7a088c0068af308c63b44651877305fe32dc16787b518263c8c0ad88e3053e35d408680cb00622fb45ba810b046e0fd42fc88a501b1037e0098aff0b52) (ReplayFast.packedGroup 6 0x30cc5cc80a30d06212c3e88cc50b3a3c4457c80e11da2138c2748af703de02641398d8d023232dc17f8a11167e3a541fa88e9183603fc13e8adb162e118c09c824f101e3aa40a68eb1006a0f8c605877d02b2308c4fa8ebd1b122d1406d8359008d01564928054808f349c31e401b95ee2be40068aff01c207bc662801b0142046200dcaf915ee003457f80e103de2c044c08a370cba0264055855b17b205c408c816d0906011c6dc8ca3016634f47208b290e4e395c139885f1a4e07fc66280a30d06006a023c9cd1601006e5088e951da2328c3b9800d160202cc69e8063109623b461988190b3a3c445cc805f18da23a47888a73003633f443f8bf71d522b6c4528b17008d02ae0068aff160202cc04c8af9023203840518cc50155017e1c78ed11422017a055caf703de09cc2668139124e2d94073405f9d2a017a051caf915ee003457f80e103de046457d8963153233b40398b00808f2c04788859d008d02861c68d8e81332bcc0068aff12ce16a404c89990e662ac204cc00d15e6024634e808594ae287a01ac27d162e05147588adb05c600d203ec1ef1a0601cc49280ab066a2adc2758827070d01c6006806994da2eec357840480ab2bdc5798bcd060100e61ef83cc806f308c613814d07c61df42888158806b203c6118034802706e45c383ac801b2bfc2d48119027e004c1cf800d15ee2be446c8a7880472bdc0f782731905004e09f800d15ee2bfc508896715f22bf40f78071001a2bdc09f802315f207bc5088afd099a004c52e83cb02a9004e02a8afb00262bd40118af9001a363457b8ca305fe32dc1678db9006e28dc346869d06da29cc31c8d3b027209cc0ad84631b3e01a201bcafb0d06004c5088e950182390472b8ca30ee60bfc65b82cf0f6a00344ef8c33173231b46098bed0fa2331457a802315fe2be44b385a91da23c8c4748c1b01fe09f458b8751019e30dc01b8f311e6623944fd841b0b7e243c2a48bad1ba2003457b813f03de36340098b87053604244b4824f1aea07a201bce57002604fc0608e4111d22e6457d868319461dcc17f8cb7059e1ed400689df18262fb43e88055198a2bdc57f8af903de284474a8afd0b523b442668f23007200dc75e8ebf0a823c441e0838d00e62ad4154821b04c501c65808073153101a610b8b7280bf306c07f827d01e5015657d86831cae33140098a111d2a2bd40118ca30ee60bfc65b82cf0f6a00344ef8d8d15ee304c69388bf146e1a3434e87dd0cba10841738e41029610a45678bed10321a4407c8039973231b476888e9030e047a011c02315fd00de1c78c1b01fe09f406c40339d2a306a011ccc30066008c57c40339602003457c813f02322bdc0f7838d15e613346818ad9066a35544fb812f15f500c65548100804700b409f802314222bf40068af703de2bcc09c84cd04e6082412784630062124419a8d55009a01c2018c13f001a3aa46dc80130046284474a8afd0b520ffc7208ed109c613a457b81ef198634f417f8cb71946340c78880271a4e042c56d8d75002604fc0118a111d2a16a41ff8e4115e6003417f8cb7194634f41118af501aa363457b8b3f07ea2bf476884e309d207bc1278cc31e4602fc69e8af31a4e27e431f841504fa3ac458b809113ea0a2c75e8ebf01b60e62016cafb0071009e57b8af304e6249c5f8846315fa07bc09c84cd0412093c0ad812d19f203dc03084810396073c15882a306de039458640239986003457b8a1115fa2bcc09f81ef04e604e4266802302b6217c4e18b6501ce00940a74023802600346c68d3d05fe04fc5798af51986284457e8d75017e36e457b8db3071a3c441d083a31d2a3b446518773196e0b3c3da8c1313be088c06a802d00fa395457d81ef04e604e42668209049e16a47918d27167e31e45d389f9183e03fc56d802311960cd42418ea90e2e0cdc4fb80251c82158c20a8093030a17ac0878d130065008e51b8af506ca04fc0068af31986284457e8af71b660e841d1838d099a07bc593802d15f604e413982090b520214639895b0962009c5728b65014608bc07389f7004a008c12883610132119422b846104ca289458682670d460dbc22a812908a20bca016ccc315ea003457b8af304e6249c09f81ef027213341048a1115fa36cc59380e7071a0cd45b2895b004f1f7442f8b2919de28dc32e8d050a4a2712006ccc515fe04fc01b839f0062003400985a9004e2be44b38119124a236402a800d027e009c0098031006e0e7c57c8371005901565808af5096e019c50680b4805b2bd42d485270a72200454187dd015a17445678180804f00dc018800d15e62be41b48b01006e00c40068af3027e0e7c57c811911b2362c1b48f110026259c2c58ca30ee60bfc65b82cf0f6a190c69381171a7a16a43418c131e4628dc01381f101ba2bd46ba88590f5619fc1848a830fba02fc74a80c31b72040c5d68069046e055c0658c6d01fe306c13e8a01101a3aa47588ed1162e2efc0b183e30efa03f479a88e1051627d42a0895d08a60ffc7204027802632dc65182ff006e00c4006813f073e2bcc3218d2702322be446c8d8b05ce0da4788817312ce162c3b982cf0f6a045c69e85a90d063c8c5618ea915ea19fc1848a8306ca32040c985d11b72298c0508b8d1da2147455b8d9b1162177c74a895312a2009c720810b07ea)))) (q (q (q (ReplayFast.packedGroup 6 0x36c05d883080570044579800f0d3a200452e859b0a7e2f843f8853f14ba2bfc2c5800b0d3a00ac2de8a3b0d8e0d044bd8a8501f60e043a48ab9044d00be580838d0d3a006c3488ba90d2a2ccc0ce400f96060e7c08c800f01ba2bda007cb0302320c240088af30d1a003c720860309da36e47688aff1a7619fc06f8f2301ba362c6ba87830c1e30cc40c869d01b61a0c1b88d27077a0cf44348b8d0ff600dc5808f11146e00bc72b88e9071e03fc56d8ea900662c5c5df88111002259c044858b0096046406d803710b22c02025ce9518363ac4055801115e61a74581830909da3b441b68d27077a0cf44348b8d11d21a0c60d8eb115e61a74066803b063e012c077806d0e22100a055ccb7191231bc3b480aa805f0044579811901be036c01b8b01015a2c0c27689250d3a2bfc4b18a5d1002162c29f863b027603942c5802f0a2e218453f820b0616227407d40e5958603ec54185a903c900de16a803681b72bfc0088af30d3a036a06fc11901ba00446228af281b72bec5798a5d03f9003e06f8afd01ba2c0c0088af309da003c06d800f05aa037c57e8037887600da06dcb01073e0dc445f402f8a2e2834017400f80222bdc57f8af315f6003c1598b00819b119c0e6400f9606037c57e830900222bcc34e8a3d137a004457980df15fa2c0c57b830909da2bfc0078167007e096c0088af30d3a2bec57b84ed15fe036c1c8888910aa07dc0fc80590a7a126c53a828704de2baa007c00f0c2e07c406687930aea1f7439e40df95fe22d406f403796060e5427680371335037e57f89470e9103360088af309da037c06684cf15f5037e2768323157a185a06ecb03073e236206dcafb15ee2bcc06d821f12d61cbc4e440db95e62bec52e8af710020aac29f82210a16265a066c01115e6096c0b38617049a21ca044caf70cd616e4400858b03f62b0a009caf30d3a295c0094037960605f40bd848305be0222019cd27077a22940198ebd1d7e1504474892312ba033200dc40d081e1a54689400d8036003457a803701b313b403e4037801a00dc04ccaf500fb038457f4037803604640068037013200e61198af3072a0aa425b843b124a019c1c58a0d02fa05ec19a8c53095a01f401c409995f6006c01b809902e6046406d82db05b213ec28b80d881b71d1400d40d995f6006c05f409981322bd457f800d15f6006c01b8395023212dc3818af3009a2a0c006883f0552006c02ac43b0b222dfc02a89b1015a345204cc099006e046457b801b01ab07bc0b984bd15f613ec05fcd550a85026657b8119003600dc1ca81ef096e0264051c17d02f6120c4834099803600dc033811915fe2bcc01b801b03de0e5425b843b0132028c5d44099801a01c657d8a61107e1c0c039892f0cda27c44f289951b6500de04c803715fe2bd405f8a83001a2b2c00d8b0101960034580898115fe2bd405f8a831596006c01b80ad018e0d9451b87dd0d3a29ec18789d7107601c4067c9ab16fd032e579864306ca25b45758a851076177a05fc00d02322bdc0f7846b003600dc57f8b0115ea36cc22c8981146e2edc4f780b3001a2c044c08af5003602d60638bb713a2046418487dd1536140429289c70aea18040c6816881672bcc0b9827316c60ac43a64037806e02661cf801a806f046457a801b06121f7457f809915ee2a0c580803702e60b2c0b3817d02f62bcc201836509060ca40838896806f2c0457f809915ee2bd43ee811900360c24006896d006e28dc57d8963107e29540a18071132601641ae898115062b2c0bf80c9119629f415f810716120fc201bcafb15ea00c4541803680631f8c01840ab8d2207b2051cafb003602860d78392813307bc57d801b0123046427d839280fb28dc52b850480e30034031cb0113022bd432e8bcb1a0a1b242ba839680bf1f2c09e401b80362bd2019c8a504fa19ec0194055960219dc52b8acb183a24c2026cafb12c60afa00dccc500362bfc0068a83013617fc02a811900be0aa44b380e10b522be45608bdf1666013202acaff00362a0c00687dd0b162b2c57c805480bf2bfc00d8a83001a1f742c58acb15f22c0402ac981088e28dc32e8af3013617fc575851906ca158428f84650d72016436c81d10381013625b838d16f20f7c2524037801a008e565858b107e24041ae85a912ce094c52a898117d6220c06482290cea0974498401b8182008c00d8af9001a2bfc070811912ce16a401b404792ce2a643998a84806f2bdc0f780359a062b02011c0a30046003457f80e102322be402a800d132a0242011c01b15f2003457f80e101462bdc0f7809904e604646618047009a3c4c72080a30d062be40068aff01c236e46518773196e0bfc16788ed1866363401a8d2705ce2bdc5cd860b01be1fec08c809903de006c661884b1032284474a8ed10d3a008c0068cdb00e218642c840239cae23a460d80ff04fa2b6c58b802300e600dc2c68ea9156e152475886310bb227d46668690808f011c0068cdb0c321644523404d82322bdc57c809904e62bfc00680e103de006c66180a3130202cc523804788c6133409c824f071a340c49383350906013408a81de806b046457b8af915fe0034070801b198601f4051401b95f2003457f80e10146046458080b300aa2bfc00d800d1602260451b8a291cae39046dc8ca30ee602cc69e806311da) (ReplayFast.packedGroup 6 0x170c39587f50265011e0bb8220806f00dc0238a1c844b1f340db87bc84471fd41f2422182de08fa10fc7390f9a08763de8b9d0f85086e3e785b50f7908560858214842f02f45ed4215833607c20ffc7f30d6607e63e781c4815f145c05741f78f9e16d40ff41d783f207da057c0af03ad07de0fb849a842707d426541ff8e561fcc3e241d784b6056c0ff41d18e5606aa0cbcaff12ce170c2d14187830e2bfa074c0f101d2065a079c0f30c91045e08b87ac81bb03740eb40b18162075a087cdc7021d049e6ad81d0803f069c093401d803a007a02fc65f00bd082e39587c683b3252c2d481d88413169c077403d807a0bc2101cafb12d624a20ffc27b04a907f629e859083f7371408741f19ab207420abc31902ad07b651782f2837f06fc6c041eb837e1d6a055c0ab151d04366e0810c83d3098c24082d083cf0bec59282f8830f061c1d741e58f9a2bd2077c7f901de2ee43df41e38d4e1ef20efc1a703de1ef208ac8b5022907664b3893e837f06fc2c740d3837e034c5fa41d7837e35c20e8c1bf1add0736581874716ae128a0e5c1a703de03ea0e4caff129616d437f4115929616d408a41c58b6a1f1a0e0cb33144104d63fa872b026906fe6b281a71acd06d62da81b482170b1c08541b985861d220dbc7350e6e097a085c2ff021506d63e987be83671f3c07d41b18e7203ea0d7cb8b021b2284086410f9142043a08bc8a1022d03ce45080f2835b2c0c46386968357169c3e787c6831f2634090415d8e560572019caf704ea081c01982008163063c59880b11ab906a63e6854e834f1cec57a41a591fa2f4447f41418a4a05020d1c05b06c105060a0814a83432bd454d8182833b2c042a58b0f15461c72086c10d0c81037606e8d5c831f02c46af40758e761a9c3e68126803f007c03a41538b4e054a07fc4cd01fd05260c78afe81af05245794005800a035c1fd419b822219ca0ccc1711621065e57d87ff160d06564c08a550251064e3e981918f7e2ef43de4147845e1c82054c72f0b12051a03ac0750151063e46286fe831b2bfc0c5c5c314f1062617b8b5f05e9061e2e585c904bd061614c8b0c82db05b457941818092098a0bac17505e905661bb8158812f1a6404b41758076098a0b6c049142505a634c86d482c7260c55f8a8e82bb1fcc08f40ff9606135446380fe82b30aa421d82f282af0a8c17d40978b86025a088c37d022103761be80dc81b70df406d40b186fa02c2085c37d037e042a0aac5ad0b62097a0a9c7cf0299053e57a872b13a905363fc86b30f8d052e36b89ce829306f45a881c4822b258c49f40d386fa04540a58d3b10fa0524069414b81ba034a0a4c0db016102a604680a8828f15bc20b4145887e00fc179413d8f762ebc3e0413b8d621ab412f41378d4a1a8412f41358f9a1a9c3e3413382e61f3435487c4825f05cc35480c0825b1ffc095c2730f8104a63538a371455049e3de87c703de1fd457b41218d4e32b208fc6990f9a1f0a076c17302f203b208ec4ef0241042e166810b0a1d03ce6e480f2822f372c07940d381a6358a08ac0d31ac102c60588d4a81bb02c46a440d38162034c6a640db81b634c2058c11501ba02c208ac0db1a69044606d8d3281e7376c079410f9bb2043a086cdd70219042e668810a81e70e0c21880f31bd1043e23b842301e6379a086c46d078a03cc6f240db877e036c690410b864a036c68f410984fe05bc0998110820f28dc33086d481530a3c054410384062bda080ca8b160503fe5448b0281fb2a1c58140fb8f7a2ecc3e040f995e605bc099836081ef292c51340f39bbe1ffc6ee40ef8ff21eea076c7cd0f79039e54b8a93161d03962638b02817b1aec35e825e80db2bec20083f9017a210403640df95fe24dc5e9893281a7037c06980db1a49037e69c8d3705d20bf467b842d089e037669180db9a321afc68d40d18a3e17ca066c5c30ff21882060c7d30f7902ee2da87c081572aec5598b0e814f2bec22e8312813f2bfc2da8938813b174c2ee862681371a743e987f90b4e1efa04bc7f90f7d0226579813908b60d8203ac0ed01de098a036caed0575017e574811c80b7295c52a8af300ae2bea001c513000500262378008800b0b04002400185260002025c28d0001011e0a98004806f05240024033828e0012017c0a7000900ae04f8004803702740024011812e0012007c0750001003602d800480172bd4005800d15f1002e57c8cc500222bcc007800b146e006c5108aff131a011a00dc01115e61adc3578aff0027259c2d481e080172c0c0058af703de046457f8b0101a1002e0088af308120044579811915fe003c5808a1100262c0c2888d3b0066349c1de833d0f9600ac754800b01b61a0c74a8f131b7200bc527801b006e30cc116403780be395c21983451e463b442fc8adb101a05341f1877d02b22efc58b88a518da2e640608e40805f2bfc0098f231602144469d8d27077a0cf402f8e571d522bcc34e88011d2a3c4c5818ed1006e00bc0258d3b1a4e0ef419e87cb0459012e6198433068a17e456d880d029a0f8c3be8159177e2c5c4528c6d1732012c720401b96020e3434e84b70552006c01781a517520f1c3868b3317f9012e51e8a22806f2bcc386870080272bcc34e880114ae19dc565896d0136004c24983d9180e2a146cd878c80672bfc08c8b0112ce)) (q (ReplayFast.packedGroup 6 0x1f3c57f8c5519b628442da8d55118e231457e80bd021f077c68140ff95f606ec12280f98d4e030610d8afe801f003c57f409d9b1a36540f5810e80bb28dc32e8121031e262c0f8400f8fea003a014c97303c1003e08c8029074a003c022812080531be457b800f0ffe017401481af013a000c35d8ba080cb1a9c04e40298b6a35543e7802903c612dc032405d95ee2bec02e8335066616d437c87ff0f9e01640f189f70375017637c8afb15ee003c3ff805900ba2cdc014c2530b6a1f3c3538a370cba077c0a08b0506720304244844b030615bc0cf802904d103060e680ff0959017657b87cf096e07340b180c0801f1fd457f86f914222c0457e84b715ee16d43e780590ffe078c0328afb0b6a078c57b84b703760174492800e818316d40f18af70a6206ec007805c80cb355402e400f8d4e2bdc2da81e303be27dc0078c82808b01142768aff043616d40018064808b01140978afe808b2bfc1cf805901822bec22e82d50b6a072457e80450df21ffc3e786430d4e153c10d852d004a06643fa8af7040e03e40ef81630906131a060c5b5008a1be43ff80590d4e0654060845b073e158c124820716c21fdc3f485b5146e1a9c32e89630f9e1bcc04381e1128a06cc09187250db1011658084bd15f62bfc66d8c55008a075e46280bc808b16d408a821b12c635545808afd096e0aa41ca843b0de60ecc1bc825f03ae0112086c1bf021906ce5878243036507c609b823081f700fc07d41eb9aea07aa0d9caa3089506be0b0815b043503c657a872b0f2e12aa075c1a70365034607580f101a104366ca810c81df170c07741a1845a2bda0a7c7cf0341049e0a78af48217042c0f88127165e09ba086cd7515ea06bc086867f1b1a07aa10ac37704c9055657b8849191d03460aa87d301a1066e693868d042903ce06980b10f42277c079410f9b5a043a086cdad0219036e06d8d84816302c46c240d38162034a085c10b033504460858110813b0274579408593020212113c72b04ed05e60bc822683271cd40c9405b94ae016a103c20715ed07960f781e481e707ec07942978d6637320dec989024102962f68340800b001405282f083472bfc4a885b51b0d016e02d846515e606f45a581a281ef28c407b420795e609cc0f78173040d0a4e353821e85232bcc23181390a660a0402b8ce283831cac3e481c085131aa434c808883570a2466241938d5a06aa021c6a703250036021800d01ad064e2da8192851b01ec1d3420795e62bdc22d8296805f01bc0178473040d00be017802b06b50a2e57b839f052d0a262538b7709f10a163598a57145509f6599842b0ba909be085861e84b307bc3e041b383662bd2123cd4503e1090e3fb88b281ff2a6c07f423d8fea1f0211acb0518c507063f487c6835b0a740a241a18af217f20c6c3e704b1039e31286290b1a039a05bcb0115ea2a6c51b8d050f9a068204ec13900b22e940448bda804b2bfc04e8af7004a091c11e85c512ce284457e8d8f013f231c347409d813a2bfc4b38afd116a252c04f409d813a2bec62a8aff118a09f204ec18d04de08f412380251586027457f81ad016e02e41218235124a08fc6cb814995fe07fc57a409d84de162c3fa85c515fe259c0e087c7013a052413e418d95fe0634580898b04fb09bc3fa827715e909e63e9827884771fd42c5823a84f31a9c0e2414f8f9e053a13bca83017a07e2137c72b15e9070657f826c82a70e9421281c080cb259c35d81e0804b2bd42e280250f661edc39c87351606019457983a307422b7c6bd4065804a1cd457f80650b8a09aa032c235047a00943958739160609c40324025831a2c0407e826f074a090c11e8235073e054c0e88af315ee019409c802506c2119450f426f95fe1714136c6bb0d7a09ae4b381e084cb120413242678d7a0782132c2a303cd098656387fd14a6255207ec0fd1605068e23281a280cb210c0328c82831b063457085c514f10216359808484bf2b0406f854315f906365088afd048e08f42e2818d160612dc57f84a315a5030635380c0843b209c383413d89da04f42e18afe83cb069c0f2821c81cb069c39c80e48253174409440fd93122a6c07e425d9606145c639414f95ea15d40a7425b8a722f0a0d0c1a10cba2b5c5db425987da0d8212bc7ff04f60952096c7390f9e04b2126caf308b626d207dc52d0bf5037607d87bd0f822bcc3ff805706c21aa206dc0dd1a9e02c406d864a818b031457941d9916a0762110c22115e5084e1098b0283ff1cac0ff41d18fea0742080c3a303e627fa07ecb0302022f5c07e420192e60932073c7ff0fea0802055c0e70155040e39186d0802300ac0088102803700bc00d8102841b00bc00d820c84ab1efc5dc87ba83432bd439c8af50cba1f340d0423984722bd2129c5931536073210cc30306a9084609c82810419058e54d8162803b007410882191619058e463816284672bcc22e8057046509465e3801c83732bfc0dc424f8e6e105a0e1caf303862a5441e420b8b86082a097c5b5025d093615c888d061909263ff86f08483000402341c9839222d457f420b8fea082a09ac5c3026908ee4b38502847315cc30e42378f9a197436a4233850203e2118c9bf04bd0316023823f00a60222052c0c5014908b61408494814b02941fd4229841e0c72113c1730f85088614080888267) (ReplayFast.packedGroup 6 0x10421b808115fd002603284e709c2331427680490e5605741268037012a0024015849708f62124143804b026e28fc0378afd06861572015c08d0e56194414084cd027219743e6820d04221e5c01580f10c22007457e859306e61bbc1a9833309060ee4036810100be0af2024c39f08b6137432884cd02722a5403284ed15f6258c15c82810cba1f346088049034e125c23d8849018a004400d825109561572062c095023e1be44ac409582da00dc131404988b60e7c2668139152a194414082050ebe318404a869904c601240e38711146e08da02fc11d00bd019657d896305720a0426681390cba1f34608845b146e03140b6803700ca098c279828f011a283c06f87cd073e07d40f98849093600043a282530051037e1088c8f01e21cac49e839315f9031657d80ff12b102de0d585930c21025e3bc8777073e116c26e82b9034a0682040c7cd073e116c26e86a90b6a03b40ef87390272132c5c28240808303f40408aff0b86003c22d839f0082057c06b808b09da03bc12a87ff0fea1d7c57b81f503e614c40624041801e0e7c0408aff08b6010457b865119ba025c57b84cd0272072457e892506ee1f3416a85c302ee1aa40b9816f008e212410f8483042606ac27384e1084e1efc25887ff18c227cc0c4809502e9025e0458af70f9a0e7c2e1845b016e13b43df81e5012e1ffc3af40b7899a072457e85c3097a01d41c98b27016d020607e804115ee2bec57f85c301020ebc57e4081801e116c1cf84dd0572010457f839f0b86080c03a812b040e0e4c0918437005d010657f8967033e04f4001402f8ffe0a2a007caff025e2c0c0ca802f00822bfc0978b03032a00bc06b84ed001e05a4148404195ee1cac06b84ed15fe1f3c096402f832a003c57f802f007704d457b402f825e2c0c0e48afd124a0e7c46c807b008e14cc0ae802e801f2bfc0978b03032a0b5422e89670b86003c0af803f01ae022c276825501de1ffc3fa8af7008a014c0408afd01bd003e57f85c3025e2c0c1cf819505aa11743e6865d03922bf41bb803b15fe259c0978b03033e04f4007403b95ee23640b48123011628dc03a87ff00760102040caf706ee24942a888490e9901062f485510e9900ee0978b03073e072457e88d9099a04e449283770cba1f342e1898105aa11740bb816f0266011c42484830426020437784e709c2109c3df84b102ae1ffc3f687fd18c227cc0c482f500ee00ec02085e9045e098c0a58a43148207541078095033a11c40c240af89da02ba045caff0b8609b2017cc1103922bf41bb865d0f9a0b540978b0315ee05044c08a370d4e17a436a855102b2022c0178284811728dc4c0812f16060a143e6865d146e1a9c36a828100ae072457e845d0466022c141848303ba094c131828f005100be16a8afd06ee154457b807b0502015c608845d0466022c1418483047e077414e802e8343304457e848302821d9c1298610805f2bdc57e837704c60794046802e832b065457d419f8b86088a0cccafb142a13cc41b80bc831f2bdc0f7813904e6118c0ad805702ca126466f8b8281132bfc4b385b50fea0744044826682d7013c0b5418d8d4a1e6a09bc4ab04721d9c09b87c2827b1cac3fa813c822701ec1bb849b035a08fa084c23f074e044c0844189845212020b4c6b301dd053e39a86bb0435034657f85791296034453740fd96061ce407e412d8b8608f2095c1bd05260e7c10340d7873e190a05dcaff0b922212053c08f1085024e02c84650dfa0f3a014cb010d4e28dc32e8d051615000e0068aff00521cac0fc800315fe0224009402994222bf40148b010f9e003457f85b515ee058c04983a5073e0482049c00d1b1e1ce413c4029801a2bfc57b8029014e2bf2014c38d0f9e00342da81630272133402c8d8f0b9e1ce405d812d066a0ccc6aa81f913ee2bec3758d90801f2bfc2da800d0052035c57f89670b6a2bf400687cf00b204e40078b01025e04ac0d387351b1e0e4c1f38085012607841e78003160904ae57f85b5001a1f3c0a7812a81af2bdc3958acb02d208ec46282268053062457f800f160204bc09c84cd050216d457e814f034e1cac39a8d8f0342210c1f580d704e200a459d418995ee2bfc395800d04f1053e57f800f160204bc57e89810b6a00343e7805902c61f040fc8d8f029e1bac0c6400f871a2bfc2da8afd001a1f3c00781631b1d029e57f8089014d060e047834b0dc105a657b8acb045504366c6810c82c7069c12c414f82e604820a0cc11051904be39c816282471a9c12a40ff8dca05a206bcaff0b6a003404489630a760782053caff0b6a037c4a58607029e048c0dc409d837e0272049caff04e60954001826a81131cd435d81f8801f2bfc2da8a78801b068c02c87ff0df2003c0d387390e562bdc02e8b03099a04e463080d713e6024c006808915fe259c4628a98811314ec0db400d811204e457d81c909020b5457e80a707260ac42138263001a062202ec00f0e562bdc09c87b10f5e1cdc39c81a70df21ffc3e7805915fe204c4a58afd00ba11141e7823480bb2bdc580806a801f068c0074045886e0222007c00f15fe16d45818a78801f1fd402286f90ffe016457b812f001e04e466d80ff00ba11941e740ff95fe315466d88c5042d003e57b800f0df21ffc02c80fe825f1be457b800f0ffe016458080ff15ee))) (q (q (ReplayFast.packedGroup 6 0x13345088afd164e0482008c6a70369003e57a85750186069c0714009998a00440d38119001e0024580813f071a2bd40208af71b6603e2008c119001e0024580813f071a2bd46c78af715fe07fc08c813f00122c041c6800f1b1e2bdc25b8c7306660cd42a982a915ea2bcc008827b13ee005402b8125004a1f3c6c88cb30d4e0f74183401580120464007801680232bfc57a85b50f9e06443534009801e046409f8f2319460444008801515f6395c341892515fe3b4400e8af7049613346d981ef07262c9c1c683a31e823c4457a8009023204fc00a8afb124a0044007801d15ee36cc1d18adf03de13345938275049605940198483052a006c0d18c7300fe1264205848107aa0fa41a4834f03ce07a413e803c8013349c0cd88bf146e1a9c34687d30cba0db405889df1c82289c1d584030d22002401d84650dce1f4469d826f013a006200ec13f0022046400a8afb15fe249400e8a370052069c0284029803a2bfc082801d15ea0d9409f80110232003c00a8afb15fe2a0c2e887dd15e6249435381a9004a049c2968029066a27dc0928cb2805331cc25d84b700510076007813f0232004400a808302910056008800f023204fc00a8a5d02362bd400a81ff15fd00565798011001e046409f8aff18aa232446280bd088a00545798af515fe315446288c9044e00340158af515e62bfc62a88c5044e003439585b5027e003c0088813128a232405e808714c6258c3e78037024e2f6c1cf801d087e076c4a0848b09e60b64419825d0a2e164c169803504d222bc121402b86ca00dc094401595ee2f340f7829502e20052008c00f02322bd401586b315fe16d40ff821b01d6095457b873707260042015c119027e00ac57d892515ea1f3c579846315fe16d401f8aff0b6a1f3c395823c807f2bdc5e68533052204e4023836501ba1a9c39b8c6280572bd4007813f005600fc57b8aff0d66355410d8dcd073e039201fc02b0d662bd40fb8afe80572bcc57a800f023204fc57f8c550056053c54281a70e5609c457b8bcd0529003e00780f48077045c0ff89de801f00fc08c800f00762c0409f8af515fe2d646818af703fd00fe09f800f007e2bec125804195fe2bd409a403f8232003c01d8b01027e2d6457a8d551a062bdc09a8afe8077003c09f8af509da2bfc01d869d146e110446485af0ade161c127403b95ea04fc08c800f16b2138c2748439027e003c57f84ed15ea10bc007837a8067133401980a7026100de5268a5919b62bfc62a88c5017a16d44098945010e1f3c39581c11a0e2c3c551803595fe204c16e86110bc6194c1828ba0801f2bd400786b3041100466318bdb0dee1a6a007cdb715ea04fc7918ca302222bcc69e800f0d4e00443538af515e62bfc0a78ba1006a06d2008cafb1cae1a0c02b8ea915fe3b440d18043029e16d410d81b51c822bdc00880f304ae069c39b800d099a04e4148804503f61f446308d271e822e641ab800301a209bc63f8cdd18c63a543a08b011e2604342888078806b0034001402b95fe336c62a81d7043500863e985a70d4e28dc0108cf10cb21c7c19c40218a4a040a00ec0b902d5006e63981830529005602781508023036c4ef400f801e042a000c00115fe259c45a85c31405000657f80010315003e43e8246800300045808afd15fe04d457b8b030b8601d44b380348013034c3d040058ff2064a001c5b1031900060d18aff0b862bfc000800301120464002829715f61acc07e896702d21fe40428af703de09cc0ad8139099a118c641818f18c216340668c850dfa2e0c6d08021042900163598a37046e1b9c5ed40038116000457f8bdb01122bdc07e8139099a16d43e7881303be17b42f085e70a9e03ec0028aff0b6a204c4138af70272119414082910126016c57d83050006053c202400592ce039c02e809304e61efa001caf7099a04e40ad827303de1d7c3a681530009000607e80411822003c22d839f0002057c001805700220004001804100ae0b5457f843f007e116c0048a1b0d761af454285b501522a640f680bd0402051a008caf7027213341408cdd0a6221245c140098002000c06b84ed0e560302001c00f15fe00041cf80411822116c57d89630176000c27384e10022000c57f800115f602ec4b18009086a286c05e86bb0d7a3454462821d006d004657b84dd0272133415c8a95002200ac0248287002a044c57e8959030e1bd402f401188b60e7c57b8139099a2a5426e82b9050210fc0af8c110e9a088412681c303ea07cc4248059039e004400d849b00961c5401d801c80bf1cd45b0404995ee0a04266813902be116c0aa8849011a023c5c18109030100ee1958076806f08bc0a2402b82761bac37684fe80131cac00184ed0181000e0078aff0002057c21f8afb073e02ec4b180411822116c62782d9000606640048aff00021cac0208c11073e10fc62782d9015e086a004caf709ba0a0442482b912b21d7a000caff00761f34007839f0082304422d81390502000402b81c90a620a2457e807b008e08fc2998c9902021c440834001801e116c1cf84cd02722a5432880410502137432e87cd18222bfc0048aff15f6258c007839f08b6137415c84cd0cba1f34020816f00561cac0bc87770ece1de404b8001057201ec0d28afc8003011c000804b034a2bf405b837708f6086416e402b801e) (ReplayFast.packedGroup 5 0x2bec004800f072a046425b870315e601345418007107e0aa40048054802b0054007811915ee002406a401595ee0464004800f072a07bc25b80a30012003c033811915fe2bcc007800903de0e5425b843b002a006c5d44015800e01c2007c015001e2bfc57a80191506001c56580091602032c0038b0113022bfc57a801915062b2c004800f015a031c1b28a370fba1a7453d830f13ae20ec00b80ce8033001c08c8af703de11ac004800f15fe2c0457a8db308b2260451b8bb713de02cc0038b0113022bd400480b4801f003c00ac39f0011003e08c8af500120c243ee8aff00322bdc5418b01002a05cc354816702fa05ec579840306ca120c194800f112d00565808aff00322bdc57a87dd02320024184800712da005451b8afb12c620fc52a8143002e264c02c835d13022a0c565817f0192232c53e82bf001e03a41f8401595f62bd40188a830029006e57d8009014100660f78afb0012024200bc00700c5002657a8aff00122a0c00380170d761af405e883b150a001c4b388fa802f2bfc00487cf0415002657b8aff000e038400c8b0100121ce400b87cf0b6a1a9c0ef806a801300645808aff02322bdc00380e10f9e16d435381df00e62bdc0048aff000e1f3c2da814d15e61a9c0e2800d0ac209ac13f81190ffe086c070801b124e120a00dcaff1a82001c35387cf038a16d40a68af3001a15842c887ed04c2147407b819712a602ac57b80e100322c0408c810e802f2bfc0ec8afc801300645808aff15f6002427d801715e5006600389810241005e00380e10b6a1f3c57d89931aaa04540068afd02c6340a00ac007004500260038afb1326002466d81fc801301a4003caf5000e04fc0048041002a169c3e78af308b613b421b808b0f7e007c017401595ea04fc003800909da05a457f4009823204fc003804115ee169c57f808b12ce079404f8392800f002457f89670b522bd400387f90d660014409825a800b2bfc4b385a9000a0782003caff19862bd42d4804115ee04fc4b3801915ea16a409f8075027e002457a800703a601045798af70b52053c4b38139099a005457d801680332c043e7801903de007c0a782668033010457b81d903a6340c57e40179026101435e853b060a17640734015800e2bd42d4814f12ce00543ff825504cd0056020800915ea001c0ec85a9002e053c09f8014802f0d9409086a71316089200ac5a912ce204c4138af715e62fc42318139099a234c02c805301ce01840f085d902c20c12003c967002a00b41228009027e284427184e900822bdc579827303de04e42318d9116561d7c3a680590922001c0138020802b010457b813f03de)) (q (ReplayFast.packedGroup 2 0x7fc57b81cb001206c41c9400795fa0722001c00f15e600440a7800d0006004a002c00700f9000657f800115e6170c00280a51025003e004800715ea0364003809900120464003800f00722bec004800f002a05cc08c801905b60b6427d8517002d00663a28008802f2bec00480be802b005457a8aff000e) (ReplayFast.packedGroup 1 0x32bd40008aff0012001400384ed0136000a003c007001e000c00285b50f9e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 5, ReplayFast.get4 done.1 0] = [0x40008000080040004002000a000000000000080044020000010000000000000, 0x40008000080040008002000a000000000000080044020000010000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008000080040004002000a000000000000080044020000010000000000000, 0x40008000080040008002000a000000000000080044020000010000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 5
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000080040004002000a000000000000080044020000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000080040004002000a000000000000080044020000010000000000000 (by simp)
  refine peel_all [52, 77, 86, 90, 103, 157, 159, 173, 186, 202, 215, 235, 250] 0x40008000080040004002000a000000000000080044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000080040008002000a000000000000080044020000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000080040008002000a000000000000080044020000010000000000000 (by simp)
  refine peel_all [52, 77, 86, 90, 103, 157, 159, 173, 187, 202, 215, 235, 250] 0x40008000080040008002000a000000000000080044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
