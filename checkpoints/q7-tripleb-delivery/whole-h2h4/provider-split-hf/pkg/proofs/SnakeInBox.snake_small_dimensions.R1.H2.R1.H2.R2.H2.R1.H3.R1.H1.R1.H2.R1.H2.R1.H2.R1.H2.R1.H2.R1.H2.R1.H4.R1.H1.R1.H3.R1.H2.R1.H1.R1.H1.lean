import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x10d1e3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba1542681d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1111a7) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x104177) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2b45588d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x103133) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1887092ac)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc29833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19431845) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346584d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6704e)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e1a1) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18bf102ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1101ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10d1fb)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1558fa)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10a177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15787e)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1181c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021f43a86d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x10716d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc778df)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x112a23)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d19b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x6b056)) (.fork (leaf 0x1822c457831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1101e9)) (.fork (leaf 0x114195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629c51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c6989b)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18ff1862e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2cc51833) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1548f8)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c32829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c45788f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5a034)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043f879) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a133) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x118a2f)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x188f0a2ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d459895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15e29c4782f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1101f7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11718d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x10716f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18c7112ae)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c49883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121ef)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11018f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21742d855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x184f022aa)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1181c5)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1131b1) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15229c52889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4768d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742d84d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1578fe)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10e1d9)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x105159) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc52895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x10d1c7)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x72064)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1111e9)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5602c)) (.fork (leaf 0x1622bc568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1816fb2a8)) (leaf 0x1822e45a839)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1d439833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53c0a5876485eb0efc60983c082d3040c0b442ef9fc212fc7f142eda07606d481e412d825a04d43b242eb840209ba085c10b033105a60b48198848338d41208e3685730ae45d542e997520ba460a836485d30da45d442e7862a0c3c0c942e5810219a45d542d99742051428b81ca82bb268c0ae89a885a3051425542cf83421bec3a486f284f309e46038272839f073c5d042c990d621b45de42c788aa0b162ca85668587283c50a8bbc858316645a38ba4856f26c415b42bf940227ec5de42bd882a0fec15dc395072e064a15cc29913160ade4da8198856b2e8453a879481232e942ca809104610ace2ca8597105104160828107032d0ac659a856e855f253c4a98194842f085c156c41517390a665d5898702d2262a145cb9d08420a2603e80e284db2e74210808101c509ae1c98391032509a61b78375032d099e82e906c83db07b474c426583da3a5a130c1ed1d29097e0f68e9284b707b474841b98372369212cc1b91b4509560dc8da084a706e46cf424f837236720a4c1491b2d09360a48d94849705246c9424782923642121c1491b1d06fe0df8d78847b06fc6bb423b837e35d2119c1bf1ae508be0df8d70845707cc68c422983e6345a113c1f31a2908960f98d128447071467b41e383c6339a110c1e319c907ae0f58cd883eb07ac66b41c1999207d40e08cba843f07d465b421d972e19aa10dcb9b0c7108665cb862281072e5404142178cd2084210ac2e5117e2eba109c40d07f508465ce803b01c5083e3cf87010ed907ee36e86df1779012e025804700921b244448ba083ef067c331895b0cb907b674680011d1d07566bd87091af9072e0e58ba0839301f403b4039974e0cf401c834483871a045d641bf9ada06846b741499b1636340a3c1470e3205245d24147828e2e820decd7b17e235f20ddcda71b5205ce0b9817f173e1d145d041b99b3206ac6cd40ef81de350a005c00b1aa6350c0dd800b03de07cc6a981b91a123464695800b1aaa34cc69e41bb9a3a2fa468f41b99a8633fc5ef8d00801707dc0de81f31a3607bc68681ed19fa078c67681d5037606fc0e181c90372002c835906918f9002e0058c8a837306e464c41c98392328a0e1c1c3196106fe0df8cc0837706ec66841d583aa337a0dec1f303de07140f181eb1a5e34c468f8d191a12342c6808cf919ce33640fd81c1037a32e465d8cb51952031465341fb99921ad466241f79a6635020fac1f5194a066c65341f5837a32a20f9cd0f034634420f7c1c503da33ea0e2c1ef03e607140e081bd199633346628cb9197632d465480b1194d07ce0f58cda83df078c67441ed83da07ac0ea8cdc83db078c67541eb99a6000c66a41e399c2067c67141d58376071466741bb837e06ec65f41bf838606fc65741c38392070c65041c983920754834906718f507560058c88839306e464b41c58376070465e41bb837e06ec65641bf838606fc64f41c383860714833906518f107160058c86838706e464a41c1837606f465541bb837e06ec64e41bf837e0704832906318ed07060058c84837f06e464941bd8376326c0de81bf20c2417c63941bf801632020dec1b9191d06ee0dd81bd20c6418463a41bd8016320a0ddcc9103732e64646400b972a31fa004c0091866002a0dbc0091862002a0dac009185e002a0d8c009185a002a0d6c009184a002a003c009181a002a002c005179a001a0d5c0051796001a0d1c0051792001a001c005178e001a000c001178a000a0d0c0011786000a0cfc0011782000a0cdc001177e000a0cccb9b172e2ee20cbcb99172a2eda0cacb9717362ed20c9cb9517322eca0c8cb830015063e5aa800a831b2bac005418b95ca002a0c4cadf0015061e513800a82eb23a4003416d91c6001a0b4c8e1000d057e46e800682bb236c003415b91ae001a0acc8a50005055e44e800282ab22640054153912e002a0a8c739000d053e39b8006829b1cd4003414b8e66001a09fc72d000d04e63958006826b1ca4003412d8e4e001a093c6f100050496377800282471a54003410b8d26001a084c691000d040e347800681ff1a3400340fd8d16001a07dc687000d03e6342800681eb1a0c00340f38cae000a078c655000503b6329800281bf192c00340dd8c8e001a06dc645000d0366320800681af18fc00340d58c7a001a065c60f0005031e3068002818b182c00140b18c12000a057c0070c0e0012056c0070c0a0012055c0070c060012054c0070c020012053c0070bfe0012052c0070bfa0012051c0030bf20002050c0030bee000204fc0030bea000204ec0030be6000204dc0030be2000204cc5af0011025e29a8008812b10f4004409386160012045c309000902261828004810b0c04002407b85fe001203ac2fd000901ce17d800480e30be4002406f858a0002036c15b000901ae0ac800480d3055c002406782a60012032c1510009018e053800480c30294002405f8146001202ec0a10009016e04e800480b301cc000405780e2000202ac06b0001014e034800080a3019c002404580ca001201ec063000900e60308004804b016c002402380b20012010c0570009007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x97e1848fa484ab095412f839d1d71097e1d58ec684ab0ea476a425384a609541ce8eb684ab0eac762425387523b4a125c24b04a60e7475a425387563b0a125c3a91da1091e123824b073a3aca125c3ab1d81091e1d48ece83db07b412383d91cf9091e0038e8a8467099411983d91cf508ce0038e88844b098411283d91cf108960038e868443097c11083d91ced08860038e84843f087c12a80b71b06092a10fc1bb1b5d07d60fa8253048e08cc6c041f5837636b2028c22500a20e4c11081f5043e0eb224fc70b1745127601d8b9c88933dfc20b8f7c82530684224812f02510b2e00082d5088e0b2a106c2010419083e1078b9e858f0b1c5d841f78d4e1f540fb40098a32002421785bf0bc1126e1388bfd04e912665d188151872204a24bcbb10ade308c2b54495976215c4603856a82bb05745d6448d8f362e82244c56f1761121e2b38bb0890b15c45d8448390562e92240c827174911ee4088ba288f3203c5d1447790522e92239c825174911c63cc8ba088df1dbc5cf43bb87762eaa236c001115111ae5288bae88cf06d45ab41b7836e1762073c0e7173911960d1869688c726ac5d64457934a2eb2227c9891755113600082ca8883262c5d5443f834204a21dec3bd17550f0e1e18baa835b06b422043c187822eaa21ec1ab0e7501de0cf807681c303845ce40eb81d62e72071c0e3173903960728b9c81d303a45ce433d867a2e9a21dc19b004d07460e88ba086770cec5d34439893e2eba0d8c1b10a7907360e68ba0835f06bc5cf41a983522e7a0d2c1a5173d10de0d086f2846b08d45d24237846e2e9211cc23917490d161a28ba686870d0c5d3433f867e2e9a21aca53175d10ce52a8bae885b1dac5cf44278eca2e7a212c76d173d108e3b38b9e883b295c5d7441b836e2e121b5c36b17510d861b08ba8881f26a45d6440793462eb2201c00917210fe64068ba287e329345d7439f8ad22ec211dc19f0cb9089e00485e083d706843ee82010de61c5c5d2403b80762e9a05bc23b016e35846b18d591aae34cc5ce810d1a86351c69b81eb018734740618d1e816f089c6a1839f173a34cc69b81eb1a3a02dc68f43ef853a09ea1a3cf53068e3d520d3c1a7173d0fa66ef87a71bc10f9e4e589d1177901160228196875b0eb46634227844e352a1bcc37920610f961bc902e873f089c6a64393873e33ca028c3931a0500d65d3803500a20cfa1f1d00b0a4640321bbcf0106ee3c0a1f0ce35107238da1efcf53136e3d521eecba7067a021419f43db800a065a1ecce73054239c21e8ce431c8a38d471b8e29181238821e7c82317490d061a08ba687972e740718be101c10f260a284b2855b2e9c1a28bd1068108461568b9d018208421e3c2bb0ae50f1606685c704f5074e0e98ba0877f26cc4d78bbc87732554162c2c517610ede203842b08050ed628d816709c50ebe3a4874f03290a86150888f17490d9e140827084530a041388223841608240c941f3886210cc0f7c67f0d9107161e689b7175506fe1b38ba8837b1d743af819483732ebc22584ed092d05260cd861681df1d643a9819481a7256c4ab8194801706f41d781b90292078c6c481bf0452088c00581c503de07cc6b48d571ad6347469980ef1a3a355c67780d3173903be67b8d0b01de347c6ac86af1a0103be68c8d071a2e34b469e80ef1a9d088e1118d271a6634ea114cd33045234f46a8800b1ad50ebe0dd8db2837b371c6e283af1b6a06f46db43af83c636141268259047b06ec6d841e3847a0ebc1138d5103c608a469f43af9ace089c6a58d431aca35645f68d56844f078c6998d3a83d7070469141e38382088c69441c1844e0ebc1da81e303d60eb40e043b5873e33d21d7c3931a090eb65d483ad198a18dc66143ad974233140278cc2800f39fc0038e8087573aec0028ebc87532ea476483291d950e9e7c682ff1f1d0e8e5d383a707462ebc8008acf20050e9e5cf90010a12400a1d1d0010696400a1bccbb1205a0de481543a1a09a06dc827422ba0aa002482b4229844634b4115839303de3422111c22907420e7c11143a18726341a1cfccef174633c41728b9c873b2ea475782f71d5908c61188ba487371c1c406439399fe070c680438d8332068c0cb415b975e057c0ad8a4c870f204c5d143858e0e204a1c1cab715490e067f084c31fc50dfe5d78a5318be29521bec98517550d264058ba2826b2e841a481350f290dee5508c4f15510de62bf835b175d0db62b68bb086d322143644041975209a40cb804105d10d965178a3103290d8e3b48b9e86b72ccc5d1408b819a10c41fe4039974e0d1401c8baf093e125c0458069032d064627384f11775061e25d84bd032d054e0c3815303222ef205cc0b9017a064a07cc6cd01f21b221acc98717550d365278bae869714145d343498f262e82098cbaf097a04c424e4347938e27040cc4339934e2eb219bc36517510cd66f28dfa805300a45ce4333931e2eaa17ec44505f90cc64d68c3f13550cbe07a80fd0d9d0cb680a81b1202d0c66601827085d70a6c175430d888a2eba185cf251e750c267cd81ad1f390c0681b8300860f30842b74305905a2e92181c44b0ad10bb6176904086030bb481f42f585ea2eaa17fca1b17590bf62be857085f71b3c61b86d0841b2e941068ba3106620b217cc2f9173d04b60968b9e85f3)) (q (ReplayFast.packedGroup 6 0x4cc5cf45dd975e127c6be43e387c62ea2028c051173916062c08ba6889311245d345db83c602da11dc69b0cf208ea023c0b302de011a2ecc1710baf145427145d587d236da2e9c515095500fe143826707f100a601f8029087517465348a67033117360ca80ef0b99150e2a18bae8b9b1a7c31981488b9735640868d5683d7065437f80ef174606541b281ea81e3104420240c581e203140ca45bf8d361a7c0ca45598ab22e92023c0470b7516f65a384848b7700ac21d40df81b2037c36545b78df6108a2dac0c501621b222d9c6cf01ae1b220bac15f02e908765d18833043916c61a58bae85af0b5c226c2f3089916be017843a8b5b1b6436b8bbc8ae72e843cf8715091902362ca857280ef023403b457f853615fa07dc0fb02121b2a2d5c79f033103d607e80f50d9507a66ef81e91bc116261f48dcb044111e65d188350cce11e223dcf331e8e3d7223ccba308f2310c23d41c19a660702133c2810b122e8a028c267007601422d4cf0b0b4f3b8477a45a59bbe1ee46f045a39fc229a47f141e19bbe07846f044af895e305425945a1936a19d4207459f9f863f521b1c3630859048e7058e1281ff048c07f8440827311dc09c83ce83ff0c9c190819283fb07f40ff81928b333f3c17785011fb23fac2b44597830e12c22b3c4b90acd164e71a88411c6d163e142827f177516263838b9e870b0a045cf8287070a2e8a2c3c2e501c516166ac8d57022604640cb414b82960e1a03ccf4b1ec101de03c80768b073d847ba45819d36018c74e457f82fa09ba2b8c04902c9036e06d80d50d9515be15b840e8adb108c06e842486c7310c1b1456b9fb23faa0e2c1c5032d15a626183a705da0f9411e830104b1159e25b8bba8acb08045d28483187e08322b1c835033115861528bba8abb0c9c190822287ff0ffc60e83fa8ab7384c714417582ea118a085cbad0cfe103c0ae810b0d9d144e25b85130965156641a867708ed155e1a6814b083915561378bfb04e9120e5d287151066120a2a9c151027e120a2a7c6d3187a1b32106c201041a2e922a6c67b0475143e28784e28a971d0c3ad8367173d152613f828f04e9083638a820c86b72cd41ad8baa85c70fe407f8386842b2ebc27a8b9f0e0e2b3c21940bb817602fc0c94063842a0b8c5d5405f80c6017c0744547974e13d401b833c8a8b02ec05f852e8a871c1453483f08a83080429a453f90ca1cfc4304031973a00c408c80e4835f2e7c0d48bef035d047608e811b1775117622e8bb08a7b058421f453b867e30441a1453981f60424367416d886605b41a6421d8e0a11e2040cbab0102087229bc8650e9a218229ac0c10a4d02060408b9c8a4b0c6c05f8524852b0a541558bba82cb00ac05f816508750bf617e8bb08a6721841008881174914c61038205032514be22d8459032514b60d28bf9034d14ae0ec81dd032d14a65d382e10a060cf2293c29b0502058c13d435b86b616145d74525805a060421d451f8d3208ea10ac215174d03ae5ce80eb17b6039228cc197030e04dc25844c1973a044c03f80e689533cbc7a144a79e0e3c72252cedd1de10ea676e8ef684b7096c1d444a39c76393a1ecce3b1ca90eae7078e24873b383c715424f849e37ea123cdbb1ba906ee0dd8dce844336ec6e74007800e13047984007800e12a478f4007800e0f647844007800e0eac7794007873a088412380071d450e761ce8ede8443128411084a71ccd12861eb84a51ca10f5e1d684a31c790eb61d184a11c4d0e8e1d183ad1c210e8e12783a31bf9093e121824f1bcd090e0dd82431ba107260cf801304d607220ddc22f037636f2013c00f001a066c02382e7004d0e86449862a87272b743e3437996fa18ea0fac5a307ad021e2d18086838307046a381f50742357a117c1c1045e0e4c6a4432d865a0de2261c4c306f114367ef8ff08a173f747f845059fbe3fba280cfdd1fdd13ee7db8fcc89e73edc7e544ef9ef20982275cf4f1ecd13a67a88f6489c33d3c7b244df9e4a3cf226ecefd1e25136e77f8f1489b3095477441ed9cba07b226ace331c8d134e7188e4689a338cc72444cf9c0a386a005c00b1be513360058df0838313340e08d24899b348469c422ba08a08aa12cd043045509368229048847b410c82440b7816e376210fc0b71bad002e05b800b1bb9078e10f8dbe816f133411e8259049a02dc0f18d86899b087c6e144c5843e3702115d04704550bb681c82ec86f3409c1bc43e5a0460f92196cfff0659130e7fe832c84cb3fec13243a79ff20992130cf8b04c1097e7c4825e86133e1c18483a71f290c261848fa289833c6c254cf0507b33bbc1d5c39d1db50956755825484a73aa4129424b9d4a092a1d4cea1048d0e7600383a907563a7c1ce8eb087570eac75f43a987523b320f6ce6f03d908ce7368232844b39a4112425b9cca0882003c4a704b6001c73183d91ce9001e0038e82894f3934252ce390947388c250ce0d075b37e41d1cde3049f3734121c1bb1b7108be6ae81f483770e840dd824f048635fc6ad822e837706ec6d543a19a8a0e4e6908d3480a332d4028426799660142115c26704560e84829422b8456416a133c26707260e84828439384564162196c32d20260e8c804432d865a4072132c26520220e8c8034265865a406a130c261074e3e62130c3091f4d097e12f83a71f2d) (ReplayFast.packedGroup 6 0x160412d42338b0208ca0f6c58103d90d2e1a58ba68d2b0a6c13741df8aee15ec0ef46938af606da2bfc5c50afd192e518864a8247390c1e883e1024517ce26484cb032d15fe2f98be30afd1a466ef87c11bc1164e2c98ba28d1f390470483aa8d1b3ee47e145f1899617c231dc56d0c761092345c97b12ee0fc227bc4f7174d04ce0998ba28be313242f8406580ca12d2344c79f08591a1e0bf82ea8d0b2ea41b58bd7037d1a0e1508274887b1c04419879f08791a065d48521009a0d82284c52105a10d2e1a58509175e2adc5cf42d997420a6c0be82d88ce30a045cf8b31007d1606730828d1cbd02de2c080b70cde374a05bc0b71bd919be6ef8de11b9630046e4466b8db61b840cc40938cfe16ca03ac07100ea0f02044c09301120f02144cb9d032602ec1444669973e21942cc42d18b2a0b421e5cb9d084200dc1e546658d321a740ca41df83be076c5dd4457975a101c63284568c9f2aa46268a9e839b008401e81cc88a3088c228843e8c1b36dc1238b9f1bd237ac0f08dc9044117ae060828106330c6413945b78882105e20b8ba688ef0a8414d847689ab2e7c3cf87030849104e2098bba89a313542688e351c6e38b47108c091c3d13ee47d8aa089e708042f5443b8b762e7c0cd843b032a00ec2db426184c213ea125c26109e50896112824a843f087c6f64581816e37ba27dc60d09f5097e3068fc884ab097c7ac8f7284a7094c2c082551dd5183e1298ee68613094c772425f8612183a068cf7704bd033e06780d08b3b2eb45a3859d1749148e2918ba8851b193c1468b9c8c9f2e7c4378ba28c6b1f643a688650a6503be1b280ee8acb005432740a3814618d21c4c2030ac90b5e190838905ad19862ca8bb0850f0a0414382670849197e140828704ce108a2a5c44705ad15063ab854a8a3f171c2a0421589da0852287c7d50cc6147a1e4c5950791072600681c8872311641c844c792ca143a1c0cfe11fc60e04263453b8a762e9a32ec063172e2302041c2e50105091e0ea82468cb70a84440827888e711cc5d2465991f623e40ca41eb83d62e8a32bc4ff09f22eea198c331175919567ba825e8ca705ec328c049087503be0ca80ef0e2e1f2c325464f8a5e1132326c49d01d1034606881928c971bfc21b46498bce0d12323cbb10b8e0db2229cb2f08350236100808c88a31144229819286532e8c19483f8807f2e8c4378707065200fa311c623175d12565a38495088a2ec2322c4310809190e1b2837a87af0f5c27946398486093c19a81e11b9118de31c8bad07be2eaa027c04f0c6e2e82320cf5d0c7f183c7b883088c7b297c7f145ab8f4616aa31dc14f033118e67a983d31ea9160e7a5858304bd18d61b2862f916211b2315c8f90379120623b8c4909010d6e1ad8ba28c4f12f409e84ae8c4b05ac0b781928bfb17f45ce46238e0e2adc1a6432998a60d2208bc329175104462b38111022e061a259cba51c3e0f847148e3e845f2e74699822e80f712ac03d84b288e32e843cf871508e118864b0896503290e461c8861f85a60c3c226431f830a003418f802d0c390f4672283d11c3e38a213bc27717c609ba30ec193017210ea263c4c71775186e71a86011c6d18665cf828103510d065d38341181e0cfa099c1330e122e7a01ac3dd006a065a30bc60d1f8d18562e88613828612ba1dec6a90d4e065216fcbab05be0ef224fcbaf093e0fc2031c063174d0ef65d583c317b60ef2308c089032d0f3e44083ce8bc317845d742e585ca2e722f8c5d10006065a2f0c46b188a10722e5c8cb0955153639f8424826704cc24f8bae8a1f1a6c2a642038bc2080c5d244e581c6017407241f989ca143a0f8cddf1bc207c40fc819680cf069c03381a88b332e7c3838ab7084515a6442853e86072ec42be8302809f013c5d442f785ee2ea2117c1c1045e172c6a1450d974e0cec60d834289df2e8409d81d903a10f8e1f18fdb0a1a17c42b444c587c61662224c3e30ad10f5e22484ee8613112418441d583aa131212dc58104b5092e2c0824a80a3075402883d71ca9094e2c0825289b3160426c421f83aa087a0f1c1d503c502de0ea80b6800f01442c081d5000e3d0a1d6c1d500a20eb20ddc05103aa06ea250c1d500a212822eec05103aa0f5c727424f83aa0144127424383aa0144121422f83aa014411741c183aa01440e043a383aa01441d18e2a899f002c26744c387c6130a196c3e3065909961f18264874f0f8c1d344fb8bba13ea279c5dd09e5097e224825e84c311247bd82608c1f17747d9460d8bba3ed2305c143087d18260bb817b0325181e0a282388c0b060c0c281928c070f447048e128c0321144208198835b179c0d68bba8bff22143ab88608bfb03a45e780e68bf72e9c016853a8bf32e9c1ba803306850b961728ba2863b0c5c18e81928bef2e8c3338843069117d60b583668187030c5ce45f382fa0a6c13b45f19fda3f3c7ea45ef916e06622f6cfe10ba23f8a2f5c29d016609d22f4c05103aa090c19a824f07d2372a2f3c37106e62eea2f2c26905e20daa2d0c5a11759052631686190291178e1bb8ef51dae3b82239c47318a60f3a2f0c7d11745012e025843a8bb721945d144cd91620d32005c1d5099a17846e485df0bb6002a2f0c21f0015177e0f08db48bbb3ea422e8faa83ab35ec2ee8d7b1afa177c0ea8ba28bbf))) (q (q (ReplayFast.packedGroup 6 0x5240ca404d809e013436443a587660e941cf4231974a16540a282308c0f2e942ca8606876b13d41da4589848e1c642c486488dfb1bf41a6474b910207ba25ec13b097a12ba381cbaf015602bc381863b07e105e60bc819288372b2420d4525809214923a4c0bb057917262e48bb08e4738fc11946f986121be2339c037082a0392259cf0f09bd102e205856686fb22dc1be444d9c2612ca201c67f081d0c8650a8b451116100a182c32108990936339830484570934115444989c2112219dcba510fe1f24241405186761c8c02847479eba034233cc0b30cf1191605a86448e8b183c77c4483974a1c5441984828e8330fc182473f84460a0413d473d8f9200bc24c4205840a0b1a103c207058d151e5d3831b0a8d1cee3e4802f102d09660a682b6847b08f412c4483860a30fc241473989661bc239bcd590cd6355a39ac5b506c91cce333867708c91cc6615839e8e5f0c44322416582ca0af233cc28102c619e2394c1c104411c4e33580e48df33be423dcf0f0c95033e1ca8397019e11ea2f8c2bb0589118e01b841501c50f1611183c4823b356408e8d56886f28c43f086f90e2610da048c20701210aa64da846281232e94154809084f3189413c45639fc217c47f144d987220a2c0c94451833e14ba226c39508990c7e00b801308a1094e008800f063d07b60f6825285db07b426c424d85da093211ec2ed0479137e2b184de8dbf158c79c464b8ac63cda10fc21f0dbd02de05b86de8467396411946499bd619222e6c6590b9914ce10185328147027c05145658022159211dc95b047511ae3e5864a888f11ac5d742d7888e0b5a10dc04f0435009e0b7802684b71ca412d43ef84020fba002cd591aae00142c2472d871610441ff43cf974a19fc1e745dd8bba096a200c311082a100461186b28d1f21fc3e48860847308c402d82388ad738fc19d43e387c61a3a112cf3f1e8d084e1c5821280a3014411244499e9615aa1cec50108910cd619a839c84531894114472b853a08042aa47299c1217721d0c3a1118d183630686488dc73c3437147278b0e08743354725973a00dc14080e48b03185c2c046a7888a2ec21f7c62507dd182e5cf828102d604ba2d7c6a70cb10f8e3918e3e83fb064c0fe860a863b0c742d742499ec23bd432a8f0b04c209241f1470d9ab2355c3868584819323ec47c80ee804f03240134679854609ea287c6790a1d1c8e1f08e20800b0014335447b8c4a09c2124c6e308f618fa122ce351c6e186c124824507b5015602a80e284bf097c7ec427d84fa09ea390ced9174e2ea4776837706511c7e0608366822b04540884047864e011a38ece57046517ce7f085f31fc51c6e5d380370dc91c666f486488e232a8c6368a9e8477198c11d470f9e161b8a386c1ab0cd51c2671f87088e17088419a423b8f9a08ea384cef51ca60894770456b9ec20f5c32a856a8df70cd470a46f7866a0eaa37ac34b15451bce78586e31e651bc672982248ddf0cd470a8e28868b0d145d34413974e0c4420946ed819e09ea2d4c5a90dc50d161a28bd306851286250825a8ad7140430b84498ad61122375cfe10dae3f8a374c1950cf719ec28744a786ee3b5a194c4a5094d031621180c506511b9e3e587cd03291b965d3841506790e6e5d18b3107351af671a86bd1c6d13565cf8743156e1352237cb9f0f3e1c0423746c1854209da35fcba316621c1c19441bb9b9206ec5d045a99dda2ea45d38ed906ee16a2325c7530e2e192a2eac223090d06ee0dd85d481e703cc0ca46bb851e09ea2eac3350baa030a346c8b106b118e650b89f887cb068c0cc430187ca0c022c6cbb10aea163424444c58aea15e45dd43e38d82097c1f184c50d19030e35d80c30c7117a635d80c30bd1160636084c488931b0422444a78d7e129a028c0c30d76014226fc6bf09bd0c2e35f830a800f1afc06186bb0b02001a1d6c0c30d760eb20ddc0c30375128606186bb0941177606186bb0bb9093e06186bb049d090e06182428383030c0e043358d760cd21d1c6bb01860e8a267c6bb099d002e35d800b1c0a3872176c6c105d90c0636083008dc71afc79046df8d763802324c6bb1bfd158e35f8f22890b2ec42428c05073d104e2098648805f20cc2b14027805e009a2a3cba7082a151a29ac1fd0a691b5e2f981a30ba111ae099846b18da127a1eccab70e9a2a8219dc3d9044904be5cf8037025d0b3660b833a834f2e9c0cb8269059a0d0a097cb9f025e140c0d346c7956e1a8a362c8810f9214da09bc2690a7504ae09b812b087d1b0e5d3850306751b06819859d20691afe78b86bf1e2e2eb44aa8f188d7f2eac1c78f1887a338bc1e8414b82a2052a35ec83904922e9235dcdf5040637da301cba51c4238b430143fb818210541fd46ab97621aac243403d807a065a200c41508011ae630b8fd88d6f0afc19941b9975e0b840dc44a38946096a21ccbaf05c215f421c46b59c6a091471b46b3886202d41fe4401886202d4200446d832a1884236422f818608ba347ce151c521a3a358c94d17591abe1848ef88d5b216472546ab98520db2354c7d30faa06521becbab06fa319c22746a5856e264c4cd85b28d472a9c6318aa4886f1d7421b469982f2060415d46978856102c1fe44138812104a1e1c2251c7e394a035c06b032d01861dd8061078508962c0822484b7) (ReplayFast.packedGroup 6 0x4e219ecba10282072e29081ca859b0b3419e46c19762165418345f18be22ec2155cba904d2148415585b6837f09a417881be8d6f0de410d467b86de19ea19ec34b0c260cf235acad3155a1a8a21ac41d188e10d234ec7070ee11a6670480508c371ad400243db8d6a0f6c30d452989da175a0eecba7084200dc29440439742077402146858b3a1222339c6bd0ce519ee16d83428ce70f8430d8ba500061ad40cb46518a8e1b0423940bd805e0adc3998198802302f4016801087cb19fc50b88810d421b3a0d7c5a507ca06ba29cc3110a71011627280450a7511361008ba31c1211320dbc285036d18be10182c48bd705bc2f54467966220dc4e68a6108cd0d8e5cf87430b560d8a315c3470006007a035c06b0276065a306cb9f175e1c1c55b80e9075e0e92139c2a110fe09ca2f4c59d060d0c0e5d882230605179618d83fa890b213442a86c8846b0e2c2e1848481d32ebc3838ab702d9038e22782e501c5039e5ce80e701d200ec32f41c3838619fc11a45d98b2a111431345b78bca065a2d9cab7050d0d9e31283668b131824175458180120ed45cf45718cfe16d2296cbb10e620db228dc38b0805049e1178126818717a40618b9e890f16dc031833c843f087c6ef80b703c636dc6da8bff1bc108665ce803b043110ee28d8baa81a718ac069405180a22e8a1f1c3110b650e8e21d8b9e849f093c1d1401180220f8a1fcc24f07f108161028b9e89031c0c5cf40cf9846033a0a8c13f02a1118e3398b9c876b0c4c1da431f88c62e72007c00f063d0c1e5d88307090d0c3e2408ba485970c3c1654327864e15c2182c459060904564a9867a803f04547a9401b8b12183200cc01b003206ba00ec01f003a06ba1c1c7430705034e3af81bd0eba034c317436b975e3eec2c043618076038a012c36b004a0d821cfc52d173d0da6101835b073d0b4e03182d317560d645988ba283a703447ae8f5f07be3cac25441bb81822e72093c1bb0bb101ae0e9802300d503ce09380f2839f12d45fb84b0838b018c1dd41159eaa18dc0e241118c661a741b440438086073a087c111022a043c0c3464f8282064a31ccbab082201f41dd402383a6008c0e54613956e2e7c01b8ba6821b1b2408686d485970bcc16545fd8a5e176e17885088b632b3c2d8448586b612122eccdc917422e7c6da83e90e15019603284aa8b1f165430941818302121a2aac0c10e590a5614a8196820f2e74019810701c90fe61d186f083b30b942ed83f8820b065c13482f10d0901865ce81d90a56041403f85fc8073018401c4547974a2204239451b877e1ada0a5c2e302960662286cbaf11f619641b286fc89e32e7421084e484f302e42aa820b04f112760c982e707c5109622e864f189e0eb418643e38c121942091ce130c0638bc0914279850209e20b9c1730d8d03ae5ce858f01d50176231805d0ce50e8e11781d51ba61c6470a83a307c62e8a201c4110c890eb655b8aa080a30eb402842af9746198c35f41f18d8a058c5cf41e9975a285c20141af9bbe37840f88b9f07d22e840f482ae807b06bc033803c878b13d42ec43b9975a06042ca8ba50cfe154a160cbad027215ba004c32500122ec214ac18705e212d210ac94d0c71079e15183c48013002428d844b0b8605f427184ed174d01ce19b807306c1075e0ae802e83030b045d6415f8d421b12004cb9d0e822eb45d1867b001101be50b8552801301bc5d384150bf2151c39d8bb10b862ebc5d18b310e0e21941dc851b08aa1d3455b84230ada109424e86e50a1a13c41b88009174621943a78bae80132e942ca814505a200241e483510dae0fc410a88b10302057c24486990132179c14a81e703ad1d3e21d88810f921d3a3a0cbb10b862eb41cc894d07f62e9a39ec30b09c11cee27386e986e60ab22d9c415057619122a9c5b3021505460a887410aa51b4e43287070849172633388168ac30a442b045658cce1cea21dcbaf17461afc3838b310cce0dfc0b6863a87732ec45b98455173a0c942e48ba70a360ee4276817d09c50ee65d18865174e10045d683250b920ed43a68baf156e1c1c549842317462ebc598837f069a05b4458863b0cea0b8c333884d10aa1aa41a480b102121b4a103c58f04f508165d18701084a053424c41798e021cf20afc3250aca081410380bb032605e40af43a58c7610ca1c3c6d118821b2a161c42b05d10abe0f281968557010c19b406f80de2ec2004c59b05560022037c32500dd096605d8415080901be5d1806300de11742258baf1662188a037c5c300dd063e24c84250ada0962037c51b00de2e9c608817d09c5057e024843a82ab0abc374406f975a2e8c43280630a362ebc55b8b310e0e0fc43a68ba7076a1c0c2b682b700de25340aa82030f920e945d2844f02be0f22037cbad00c62ebc28d8ab717461c1c59883f1069a1d344328ba7076a1c0c2b682b7173a063c03783fa831f063c5ce85250445063e5988063146228bc54983a50cca1b145d283c907721d442e8415f8cce17420aacbad129a10940c6856d17462cc417183870c7617440c7815502be0f245d28331142a0b0c15f8b6308a51d46333844e83030604299474f90c2060634e836482f306040bc463d8c7a3f823a4cb730cb227e229cc42f07f9118606d80df085902162d985390ba101c60388085037d0ece23087488293)) (q (ReplayFast.packedGroup 6 0x21622e830680c33b8426e830b0d5e178c2708f4b0491002e5d48bab1c1211743608e1f060e16442c5838b0a5a17a479590211f721f245ce88810cfe13d409c822d05661ccc2a381d5016e0f842f0800b09a607843c58dcb1ba61c647098e290e4607b4253830b146228bc332867f11022ea42908eed0af62e742088fcf009e2dcc50b815f03e236dc25284ef0442076c0ef862b0dee0b0c270856b1dae136c7708f4b1dea3d84387824b1e663d1c7ae80d10c2e018406081d080c33fcc1ce8fe11fc61324042806b00c1151e060872c89eb19fc16281810a8d0746192838b0e5a03c40af817d08562e7c0ef81d082cf059c27a4657973a00dc2a2845b03e20a04145831d863a14ba1d2cbaf173e1d3455b870701d20e922d2cb9f1b6a169437841b18cae06c2161cba90622179c161408d888a0232252c04f028e1e2c0e84375894a3cca176ce210ec100ce5d3831106ea00ca11bc2ed046e183c0f08b9f1b6a091c00c472f8622171c03582128a9b2e7c3bf854c8c1f1bec397454b976211542e185f083cb06ac0f287c4811b0e2c2be808c882f1c3c30743238646152a0e2c41706b6071237cc6f906d51d9e25e82948e5f3884714872f04651d965d5842100fa0eea3b1c7450bc5136e77084da8dbf1b7c15e47618df61d82340c6fb0669136e26d8680803338847148ba50e4608cc00c872f9c121bda35bc8810471172635b862887772eac170857d077503fe5d580ff0b91192e1008bb0881b0e2c206872e8bbf177c7e145e388f6178c32547619c5202223afc5910b162eea3aec75d15411d6610586048daf2e9c5d78bab0afa103436b43a99dc60ea2137c2a1110209ba3aac22304ed12b62568c2b096119ee33d8ba68127285c350888101251d4e13382708e9f00241938b9e863f0c7c5ce474186b614b239dcfe114ca3f8a27ac4f509c51cce5d3837717511cc65d3819704d200ce20a80328de31ca437b46999b921a62340c64b1dda3bd2337c01103250ab65d3836f055907fe146886504e106e60c28028826704cc3838baf0afa06e200acba9002e00540ff86808c930c445d3422f845e1c64324866f04411a4606682a304dd02267048ba307861a441f08e210ded01d6044807509591b7e1888ba88db30d6c1b646d38e9a19a231fc269006700cc29d45df8c7e18ac7ae40c38dee177c06141cf8a2a073a366c28d04ce0d22154cbad0cea0aa21f3cbab1662113a026ca1700990a5e3698b9e847f0f9c2d542378756180a047c297047e023c11b46c59762171416646bd84421bda02cce290e45015602c80548383070438c86490cde1ca234cc2ed1ba6192420c8db70e51192e788864a8c1f3c4436f44df9e22137a26dc60f1df50c2618484da8467390411946919c821bc210fc21f1c3102de05b8e16875702dc70c400b816e002a061c0c30755091e0618e14845f08bc12341d5845e07520e0c1c1048d11b6236819480df01bc5d6402380462e82127c24f0d3116de2db8ba88a0f141c5d846458b8e1b62028c24f00a1101e2038bac8027082c009441f8622191218ac6c51759004618a8010825305840944101809e0a8408086cc8507107c141415182a22e92274cbad1362232419843db80363b620b8c28102e10bb60e081d4803713a40f180b7045e006c3988e1905da382409142dd974a387c1f085e080331af400c869107b5057e5b9815e855b0b7415644e99b6e08bc0ea80b7001613a420c8e1909a20bb470481228e63002c70c84d089d308bc0ea80b717621cc45d28e1f09d20bb47048e171c5a390c1f08ba28e63147c6da458387fa07cc5d644e99c3e2e9400584d309a20f847058e1682530504094431f85020c7a1b5cfbb09d20f5c2c1836a8637105418d83fc8daf2ebc5d38bab05c20e2c01c459b8b8e15520fac1f50241089e2cd82268c3700ec01b84228bbb1b5c5d844078cfe285c20345d58baa2ec22c9c4a30bba164c30d470b8c6622142a7447388e62e92371cba30cce1afa252c6e31dda1292322c4150c891c0e28e822685e70bcc28446ed942e07ba009c0150026171c37644e38636170c27146fd851a219413a46d9886203341c584048b9f08f42e7822a8daf115436044a79dda2ea426d84dd094e0c22359c311174d1a5620a83110d651a065d484310d0105c60b8831888332e846e483e90831119636c84648d27182434a464780c61b9229fc48b09221b92283c5310589049e09383aa89771aa429f42f185e212ec0e74283850616e4283869289b7136c7768ef8889b07fc28d4221845e08820e5c145039508b62ce822c85fb0e2c17e44359c96113437844199ba61c6220bc435175d0cce5d8838b0c8d00d65d38b9d006e1084278803481c70ccc20b80e2808b03941ee8044851f0a3c14f8bba88171064205403d81ca139401e46c99756253419945cd8192190a2b8c65917522e9c0d08391032514a61898528813f027c44485cd142e15c2236c8c9115611b2239c8890cfe11ca2f0ce2d1c85111e1b283ac887b1c5421e441d81822e72166cbb104021b020f7c88903dd06be34881ae80d703045ce405b8c260d2c1668ba680472e940a280230c0e08c402d806a873f111c2f0841d06960e7a363c34b09ea1a8a340cba905e61a02116c147045a0f3a0e5c1cb174101be440867f00dd1b1633f8a1702b904e65d288810cfe) (ReplayFast.packedGroup 6 0x17c222862705e21cc20e2cba917622e7c383874d033a003c5d38311082a069c0358b310cd200ec08480c107f904262908b9f10ca2eb417f8109074a111429d834f05a1069e2008ba6817f2ec40078ba9017e0ffc20a8ba6831f003c0ce8b31175214845cf8ab710ca1c1c3a6856d175a2ec43e480ad034e06f44aa83a5088a0b4424c818f0cfe0bdc40e8338801f2e7c5d2815f173e219455b87070e9a15b40ce8b31174a02b40608ba90cd200ec5d68bb1034e0e5c1ca81bd074a19243298609032605040078493091e1b920decb9f01821d343348bb1145e28c45d3841508020c441fe867f1102055417f85b4834f03041ff8415174d06765d88bab0b8e008a024c311174d008e004841117522e7c3a68669007606745d281a7009219245d3867b053606ec01141a7976215545d440bf817e15141798506833b2ec45d48b9f0182057c39640098012170c5d841898076191a004c00908aa2ec2004cba7001216045d441098cce19d440b8109070d05e645b8a6707e100265d38009076a2ea2004cbb100122eac11a838b173e1c1c4328ba7082a145c2ca862f0e9a0f2455b81d90ada0b8c1dd85d102c22ea430f85250a6202120b2c56d05c608140cc40e18c761a2a004c0090b862ec2004c16517522ec45d3800901c22e7a0b2cba5175a2eac5d4817902ca285c035815282f30c9428d8bb082cf1d3c192858108be0eca0b2c55517610546382815107e102b6056856481232e940a2809080931d5c5b98b9f156e0a5c3c0877b0d461c445178a3111f616bc25d4023976214841c8802304ae05ec0bb84d880472e940e58023009214c20b0c1c50865054e350874a825308240944059974a387c1f08058806300c42608196827f1584103412f8c7a1cec0fd80d282573f847f185a309960012092c48b08d2125a06cc243018500f65ce8b9f174e00dc281803d062210541ee40d788b604aa05dc317017502be43280a7015e05e206ac063068902ee01b850305aa1b92046c5c7011900f65cf8b9d082a00dc281812f017600f2005c00b176101ae0058bb080872e941f08e1f0df638a42b58e090ded002e0058b9f10ca1d3455b87070ada059a005cba700862ea45ce8327001601ac5ce831104120af2069cfe11fc618f42f680d194ca16b202dc4bf0791010e0218ba680ab20d412640438016010c5d58b9d17520e4421080370502015403582090939010e5d3800b00b62e7401b8b730016013c5d4852101a228c451783bd047607c41408365033618cc12e806b09de082c104822300860b9c20a84e5034d03465d480e1173a00dc005804f050210541938055175a03445ce820907c503461f280d1129a14bc188841516e61a840f8823b0a4216745a28b3b01aa034c0de80010c9e172a06ac5330182082430e80d50b0e0c144ef82d281ab085454f8aa10312054a068c093027d016e5d2864a802f0e44337400b802e2e74005851f1749005e5cf88650e0e2adc3a6856d02cd002e005804f01a22e9c5d48311175a0f7c79f8b9d064e0ddc776805b1fe600dc0f080d51a8610547b483db1db20f843e488812042059400b81610282116c095853d1c12035c290838b076e0c1c29684f50b22077c25240d79e5203646db8535045e384c0ea80b71c3e0b7406b83350dee1c8c092416597520c440608164824b15ac03040d98f9221941cd819d0182161a06bcd33173a1ca41218dcb0906001206ac401175103460e880d901aa04945cf8b9d01a2074406c80d5024a2e7c06b8bad03ba0f92068c0d1174907460e8816683b721943ea8663101907465d68b9d04362ea40058b9d174e00dc0e8828103ba0f9409f87c9173a1a845b9828103e22ea45ce8037082a0c9c18881db173a105401b8b310a8a161c231821d0cd60adc1be41db83020aec1f583f30256076a10dc0d1174908662728268827f19fc44087c9142e253408a86a1166207a418a840702160b0401782f7086e20bc2848749027e11742228973073d077633c8b9c83b7139415541d182ce07445d64167973e21943838ab70e9a15340b3866883a32e740688a17001625345d3804f174a1f24440867f0582057c5cf86a116e6195c2f44125956e049200ec01d000906a66998221173a1bdc2c941678162172410c40d180d6149a065cba7006e108417081dd182e1b0a005c00b01aa032c06840e188aa0ed2065cbab174e2ea4397800b0c5a013c5d68b9d174e076c5d481d11755002e5ce800b01962e7c4328ab70e0e1d342cc854d0162086431483790435032e5d58ba705c2108401b81dd0d86305c5d4400b80162ea202dc51708aa059a005cbad17562e9c3978b9d174e2eac210800b06962adc02d8613173e0b6c06581db174903463698b9e81972e7c3508b73173a10840f88281035214ac03f83cb01c2044c1f2400b974e2eac1168b7301a2032c05884fb0cd2021479f859500162e92068cba7045a013c5d5838b0e822e9c5b980d103a2092428f8b9c84932e7c43287070e9a0f6431180e9084623e432e83a1043107461c58b9d0622100c3508b73072210845d287c902be2e7c1408327006e195c14485e9034204e40e840d1810a16742ca80d1174908b60278455076a2e7c4328ab70e0e057c2a682d91749076e035852683a31884037412590ca1d3434e40d18f92220409c83cf0ab2066409286210629)))) (q (q (q (ReplayFast.packedGroup 6 0xa046da81e3016e054417582dd0e3a3bb43488d430382384c39c804900f202940f684a7061613847b4865504c22e9433f8277054a09fc1428fcf02aa2e9c5d480090b362eac2e380c102a20bac0a6849b050238247768277054a1a446a18bad07be3cfc7948db503c602dc16e80a51c961c740f684a7061613840e08e130e72012403c8f690caa098413f82851f9e0c4434b83810a0216a47998f470c82097c7f5800b02723fcc132805b02a505565d78fbb088a0bbc35c80bf1fd605547f9832503f21a5c3af84c50ace1a1425781470ca105561d3813882a73f9c7dc859e82a3171c0608ba902ee05ec15d83ff082a2e9a0a6cba9174e157410480c10b8e003415e408f8cb6023a09cc09d0271002e7e78f3f009201e432a82611e663d1c00540df81be036c213414b83ae11da0a4c2e30c1903ce2df814881a705dc104827681232804436845280272e94048820100321a4a005c00b0c823ee412f82ef0025002e79f8bad1f9e3d1c05a86550d72142c00580d2807b2ebc55b87070c460fc422e8a31145e0d9407981810c4219f40ae814a80732adc2d8803880632eac0068391029a1d52009c50101b1002e7e78feb1fda3f847f185a31faa132c2ef4009801200f428f8bb0801300245d7800b175200cc5cf815f007a1a9c0a2803102a22e7c005803d00122ebc5d480330d4e00c40a2801280632ec42ca803082a3080c5d88595053608e2009c6a116e614dc5d886610c6a004a01ec00b174e1a845b98009175e2e940af81f1173e0a0405d803d175105360bb800d17560e4413587650c1104ee04d822a81a7027c0694139813608f2094cf470e661bca07cc4b1027603e2084cbab00fe0f4c17a40f9832e0f3416f40d9813e3fac069c23d074e026a068cf5d04a902fe30b8504816b3d347b140af9e9613aa056cf4b1ec5029626784d0813f4084261409da0420cb204dd0210601023e0a88bae80fb0dfc0b04075814a02b2039c179175d01ae0f28ba080c30bf45d8405580aa2e9202fc09b013a027a02dc4430a5101660578ba2809b0cac0dc4011811e2e92006c00d002101263b18ba880172ec42e38ba701822ea41888415001600245d78445028a165425784b90032144c29c83ff0d2e0e5c100829b0c12081a005cba71752002c193831100122ebc2e380c102520af2005cba7174a2e7c2e380c117522eb4005872d1e52059c7f98f3f06ee01346da81e30092350c0e083ab05ba0f6c81083e11c3e0f7c7b48009175e111425e8eed09ba0c2c1b5847b1c1202bc709800500b238a43a2856b1a660362026cdb503c601246a181c107560b741ed8415175a002c5d290210182171c33f87c907be3da4004859d02721ccc79f8ba91dda059c39683ff062213747f98f2912aa0ff418582ff02ba1cdc699824700b23b6437c404988022ea2018c5210ecd002e5d4859b175500265d380091762147c005401385421ada005cbad174a004c50b800b016a0fdc035815280172e9400480130d420a044408bad0cfe285c5d88463021a171c00540139762171c0608ba906222eb45d88013174a22040358401082a002419383fd07fe0af42c182ff12aa0684332800f09d21f2401b8b3105021c9c392402385ca1afa00ac1450b2a14845d585fd00fa01d2009c0091762012401186a1175a285c0048ba9064e2dcc5d8828103e2004c2e3806b03de00540f340139102008c5d486a1175a19fc0268b7303e200241408a170a422eac20884ef006222040118ba90d422eb433f804d16e607c400482811756004c5d840498a3e2e92018c15307ca002c1fa83ed07ee01cc01840138546171c009833d0899008e0608bb117562ea42e3872c80331164179400f8cfe0e1a004cbb10b8e06745988ba90a422e7c3a6866900762adc14b88650e0e15b45d68bb1001e165400c894d16e6002422e8a2f14620f2416883bd05ee08040ed84890092196429f8179142e085415485d103320fc40a6898106910026004801916e62eb40ce894d1762003c2ca802316622ea45cf874d0cd200ec55b88650e0e13ec32483ad13be23e40dd82010d52076c32980ff032a0e940d084450a7e0f1a00cc00f175a00245d8859500463ca40ce83df16622ea42908b9f0e9a19a401d8ab7052e1c1c6da8ff31ed2006402d845d145e28c40de83c90bb6408479f8ba71db20f6c1bb84010622350c1008155038212240638d330a7e1c440bc8781035e1c346e5824f048608dc776806080b70064007819d16622ea42908009173e1d343348ab70e0e2ec41d680c700b62ec45cf87070e9a2ea40ce800f034e2e9c20a864900d62cc4334803b018204241fe405b8d5222c41a68a59088a016a00ccf69001e2eb40048bb10b2a01ac0118f29033a0f7c5988ba90a423f3c5cf874d0cd200ec55b88650e0e15b46da81e31fe62d845b49021031e02fc1ca8f3f00be11745178a310792176c5d38ed907b610041888d4302aa19940e0819b0756180c6998531091214fc7dc8179035e1c34123824300320c2418581650d5a2134176854f09b6034c224405f975a06745b48b61001e05145d8859500d62cc45d48521173e1d34334803b156e0a5c4328707034e2e9c18881c504062154426854f00be15141e484890a7e0dfc1d2818d01a1017e426885504062e9c18884150b2a2e7c43283fd05fe121407c81c3074a) (ReplayFast.packedGroup 6 0x1bba00ecd431b6a1ca42d28d430dee007406141458d020222018c65504be00c205bc079016e0f7c0a24155824e02dc7a381d281fb03f45d5415383de18cc0774151888a1b0201ec2610079053e598830d0561053644286a90a6d052e20e85c7042500c6130803080d73ca403541459e561bca030cfe7028901264448a170afa1114166814b07120e2c030849500920ee20a5c8890cfe14b42f4838f08e61c542a94149885e1c0a091ce09024500f6280803c82771abc23d80790496140404f823d0136050435c86550e8e3da47a38b730de6392c38440dd9e8e14043a3803c8063142c018406b8de601aa05fc3d70caa1ae405f809d028204ea05ac141013501ae7a380b50caa1ae4035809f047a026c0a0800b0ac603742cf40538a3a0a7c029400b9fda002a0a2cfed04c902767f5809c82833fac005409f9fe6027a057c4df015d04fe18580ae827312cc270412d8df60f42093c70f1e69044e1b08b9c812b0a840e3809481b3032406c410f88b60c7206fc5c501bd023e2e3808e802b00545d840c38186049a082cb670209005e55d8016817702ec5d3410595aa0c82081cbab16621a3206fc45501bd03f645883e681230c44204809081f3181402d40f3890e113a070c7a10f4a08fa06fc3130789037631b864081b311ac1b2846c81a72e9433b8835061d0336518875c81730a3c13e8bba816f089405a40a5975206fc0cb4097820a2ea2003c00701a10256027848c812310ac1fe408f819a1032040cdc917422e7c6da83e90d7901f655b8743154d01ae7e7850a80af087c301400180022ec2029c42f0b82089a01fcbaf0c4622c4306403d8d7200c67f980d8803315e40db401796be024200ac5b90af60db2006c1fb0331002e7f983a6801319641d780f28003171c5d48009000200340058ba505360064069827704f208c4303860901722e7c0cf805709361bf400a800100122ea40058ba500320a6c11882770c12015c2ca86aa802b2ebc5988267156e004c162845d0c1a199c42286cc802700c45d7400b8012000400a827705460a84006800b04762eb433f8a1701821c7c24d8b9f002600540008ba9088a00f42ce81810d0a0e541cb80170cde2e9a01ec0090002030424d8285002a09dc14882a505362eb433f800b001a253450b8ba90a42194422b81e9028e0bdc4db84ad097212dc205810f0ace10ac0d68ba680272ebc5988707156e004c018ca2f0999005e0a0843f08fe12ba00ac00d001600040bf816302ee2ff40bd8b9f002e00040bb817b088a005415d8180802f2ebc55b8b9f175e1c1c5d6894d0012030415d849b0dfa0e8c33886e308ba06040f4831501c100560bb817b057600345d6867f0016285c22b82f700022ea429080090182126c142827f174e10541888015080a06cc217842b0ace12b200ac445082a0c44202842f0856159c25a858b0ebe179c0d84013973e0ebc5d78ab70e0e0a3432f85b50dce0d940a4400d975600040058ba90a420024060838b0822126c146828104fe2e7c00980090002030424d8281173e0a345d5838b175a002c50b867f001a25944b089f10a5a0d6c2be8baf007e005400080090182126c5d5838b00162eb4006852d06b60a045cf857d175e00fc17289f113de27ac4b2867f051a104450b8ba902fa05fc38885b30b32111c3c0818b0076037432680b1174e0434206831110f61b4433d811302321b6c0cb808100d60e4c33640158d2209bc1d7832f0b321cd43064013974a004c14d80190afe0bac0a285950d0e023411886070b1205ec11c8baf00a62adc00a874104ce02142d9856d02e601f40b6834d0f02053c31d860100c60d2431c83c102d203f42bb80e7039a02541ea81f5023d00365d6867f00120004060849b05022e7c13f8285051a2eac208838b0016285c5d48521002e0bac13b869104de0a945d3831101e210ac0188bab08220e2c2908033001900c65d787530e822adc01f852d01be0b942bb85e7027e00c43e6803d0b3a021403e834d00c60d0c01d861b05f20ebc0b48157066100f65d6867f0ca207a418a8407028e040c17b8199095a150c0968097031100c65d78281173e0e140a5802f0b3a02140744017974e00245fe817702fe2eb433f80010182126c1408b9f04fe0a141468bab08220e2c0058a171752005c1c8840d00620c4412c81c900a62ebc2178741156e00fc133865f0a5a15b430d857701ce179c1a18063090200f41f8869f016205d433586d0800300045d3404988e61c5c310400d97562eb4222857d0b7a101c0f482f70212061c07c400184122ea4105866f00022ebc1ca82ca8003002c104820b1752005c337800d009208041018bab16622eb44a68001174a19fc50b80c105760c141f184150596018c0478281006e196c071858706b208744f286a50aa5023e5988ba504762eb44a6867f142e2e7c1d78ab70e0e11e4311850d07e228c40ba863b01e60a3404781988093082c304817b04122ea415d80a51752082c104800b175a01244a68bab002e2e9a024c049174d02965d782cb174d01260b18b9f0e0e2adc5d4820b0c120c14031820902f60aec000825104c605fc5d68201174a19fc101800b142e005c1658bab04762cc423c850d0c460fc4518817501e6066410e814f042e10b2005cbad175200242cd8bab07be3cfc7948e4b1c12171c060814d0936)) (q (ReplayFast.packedGroup 6 0x3045d78ab70e0e01b45cf8baf0e0e2adc5d88ba9174e0ddc0088f3f175a00046da81e308322e841f48dc911f623e44f589df004a00fc5d38ed900362ea41bb80111dda13745d8802513ce27d44ef88f918c623ec5cf8baf0e0e2adc7dc8ba50b2a080420a81171f9e00046da81e30832372402b8e211e7e2eb45d0874307d203041c580850c8a1d04074807d1c12350c69981130e6e2b542ad80510102053403f85a70466392c3578069082e00f201fcbab1e520f7c598809910ca03b435480ff014228c401f406d8e5a018404583fd17560bfc598801300da219414b8669022a22140638365032a1aa41d282cf0ee603d2036cbad17560f7c79f8f29174e00045cf8db503c610646e48ba107d22ebc5988707156e0ddc04c40699a862e7c710800117420fa46da8dc91a66096a008cba51762165410080691752014c7e78001173e36d40f184191b92015c7108f3f175a2e843a183e901822e9c76c8377003602245d58f2907be01cc17785d9003211142c6811d092e38242ad807b1f76027412085490e460c2439e80b51e7e2eb41ef8ed9174e006c184873d174a090470485d905de0c4420a85951f9e2dcc057801100da02dc39840af975a0f7c7108f3f1a8634cc12784a109b602ba05acf690d2a350c06e407397622e942ca820101122eac0a78bad07be3ca45d38ed900362ea41888377082a01a40008b9f1b6a078c20c8dc900ae3cfc5d0874307d203045d78fb9156e1c1c05a808917562e7c5d78ab717622e942ca8201029e1c1c0098bad07be3ca45d48ba706ee01a479f80011b6a078c20c8ba10e860fa46e4894d013221945b98297019a15b421287110f4a1e843bc83bd15aa14dc354819b0be2163c03985ab0cce17dc0b740b59ed21a541ff83fd1a860e64394860f06121cf41eb80fb10ca0a5c2b68ba1110a219417f8baf0e0e3ee45d68bab07be3ca47e78f3f1dda1abc23d80790caa1ae409f850b0efa027c083823d0bda02d207dcf291e7e2eb45d583df174e00045cf8db503c610646e48ba107d22ebc3838ab7174a1654100814f06ee026206ec7291dda1bdc09d856b015902de29186f5055902be1d4837500f2092c06e409d8b2a111424b858d174e0c4420a85e70bf617c42c784b708ea11f4209407b974e0c440008ba1173e1d0c0608125092214fc03d8413007619a42a440999dda3b6400d80570442183c184873d1f723f3c7108e4b05da136c03c824b0b4e1bcc7a387470d72142c04f823d013605040058fe11fc6167c264807301a219cc25481670e4102265d38ed900362ea41888377082a2e945d88595040201a47e78001173e36d40f184191b92015c7108f3f175a2e843a183e901821914396808d1a863bb45d78fb9142e1ca406184dd156e1c1c04283ad0c1e2d9c5b989f716be1abc725807f1c1202240d485a702c600f639080af016e055401e407b974e13e43744069974a2ea40348bb1004901a65d8806188aa165410080c1064a1a5c28a805300022e845cf8743174e0c6c2f28497072e0e5407c8605175e07fc271804d156e1c1c0c8861b0132073c2c7835d0c39013613f86ba804b11545d2859504023bb45d48515064a00045cf8db503c610646e480571c423cfc5d68ba10e860fa40608ba71db210541bb85dd058e125c5d58f2907320e5c1ca83eb06b60f7c07c8605175e07fc55b87070ada04f41108e090c1e1bbc04086af08f601e4030804d0bf2009450b80fb00c60bdc2c7818707e101865d380f91f723bb476c801b06ee137439e824b175e2adc2ca820108aa125c1ad870700263f3c0008ba10dd60914280856b0b4e1bcc7a387470d7202742e7809b00c2167c06884a90e42128c725806903361aa40bf40698c0a16541008455092e0d6c28a80fb03fa163c0a1806900e601ec1c64187855217420bfc6a10ad105ee10082c482e725345988711027b2eac15b89e305721b2433385ee81f72ec4100854a80eb1c1c432807481eb03ec07a8816816f1ccc05b412f86aa1872089c86d0835041e07a80fb069103e62e280f8812f041c272809680db165422286270c7e05ca033c13d00ce1d6c3888523095a01a403681a4801b16b400640c98476032203fc12f00fe0bec001817a80ff2e7c2f986eb00fe1e8c2168287022505f65cf8ac30f4a10b20bdc6750bd900d65cf828100ce00d430c40ed975e2adc59887070026219447d86590d5207dc076880c82f334cc028416f857e0ae200cc42909fe16e400c416b806e0a040b5816f09b105de7a98f55068e26f44e2843d14ba0b2426a416588d6188450b867f17622cc411d80ef002611140a885e902ca15ba0bacba10e861e7c23885b30d050576140803705160d9a06cc0d90cd502ce14e820117562cc44a680011742041405980170e8613cc37e85b30dc61e943d085ab116e10ec59d8466804f02cc0138228827f2eac5d78fb907062cc435c850b013e08f404d81411fc6168c2f68a43056e1d4205fc31309da02fa094cb9f0e021a2205fcbb1089617140ae85d6815b3ca426d80ad027e02fa056cf2909b6169c79480ad025105ce313829482d32ec422a86c482c309cc0b041678946382437b4165974a1c5423988890cfe08342f4411d8b0a047428882f082c7105c3994161871209c20aecbb1030a060c13583230605030e34c8dc917422e7c6da83e90e52) (ReplayFast.packedGroup 6 0x29404b817701620bfc2c286af0232350c09c867f07f21b3c2d3800b082e3da40a583d700d500265d38415174a2ec41008005035600045d08b9f0e8603045d4831100a600240098007003221941a5809d08de09fc01d804480132ec45d38ba91e7e2eb41bb8311174a165420a8201173e0014380800117421e7c0d58db503c610643a183e9018237245d78ab709aa0a5c2d9812903fe084401d84e504d20cfc1a184d700120ec4199400997563ca40a783df0131001e5d38311082a2e7c0008ba103561d0c0608129041e00ec14682190a7500160048f69175a001c5d583df00222ec479480231f9e0f8479f8ba9000237245cf8db503c6106410f8ba107d203045d38ed9082a0c4434a83fb00360ff46a1839905fe1ca4096801505de005c7dd801d00022e840088007175600245d48ba70d2a2eb45d8831107f60e6420a80c107fa0bfc00b8fbb002a0bbc6e48b9f1b6a078c20c821f07d2350c394812d1db2006c1bb8f6907be3ca40118fcf07c23cfc2ec80051c123bb434084dd0e461cf409d81790159007670f80c30e460c2439e83d70a02027c11e809b02821ae432a80790086136a00bc011175a001c5d58bb1174e00245d4869506220fec1cc841501820ff417f8015088a0bbc0008dc9173e36d40f18419043e2e841f48d430e5204b433f88890a720ddc76c8f691e52008c7e783e10e862adc3838b3108c20adc20780170b3a2e9c00c82010b1a01ec34240179c3e030c39180171c9601d42878111033213a40774017975a0f7c79f801b06121cf41e184db00f200c43208f470de63bb42d34015975a19fc0008ba1111210545d58b9f0e8603045d78ab70e0e2cc423082b70662103c0ad8b451676066401780bd0cce119436d867101ca00ec30d817d059100265d38ed900362ea41bb8bad000e2eac1ef801117623ca40118fcf07c23cfc0008dc9173e36d40f18419043e2e840af8e4b1dda137439e800905de00540088bad000e2eac5d88ba700022e845cf802300120bbc1ef8f3f1e522ea41bb8ed900363bb426e873d02be392c7e783e11b9236d40f18419043e0fa4091871d04421abc23d8079002e02cc70f86ef0786169c3798f470e8e0984280809f047a026c0a0825f01a212a439084a31c121bda00bcbab16622e7c3838ab70476285c33f8889129a1d0c02f8461027a173200acfbb02461c74357847b00f2092c280809f047a026c0a086b90e8e3d1c37985a7086a0f0c0098e1f1c12156a009cba7003203040298549013900265d5823b175a285c33f8889002e25340828743175e11ac55b87071662032400980090b7e03bc15b81730c6607a41988ad30daa2cec0ad800c80171a6c4fb85cc800f2ea4060803f17522e9c1888411004600445d68b9f018200045d08bb107161914078805f05fe001c04684450afa0b842de84730e2e188438b8bad0cfe222402f81050e86154c20381e913ea1a6c4fb819502b22a7c1bd8ad30f122aec01e8038800f3b645d3801b00222e7c2088ba906222ec4322815f1c9600046e48db503c6106410f8ba107d2350c394812d0e3a0c245d6867f111203041c580f105fe0ddc0118fcf07c23cfc3a18baf1f722adc38384611dda34cc1a386af1c1204e40a286810b4e105c03c824b000e3b640008ba108222e9c1888645175a017c5d78eed0d5e0ddc00d83091e7e04e43838ab71f72057c060838b01e210bc21583e1059a08042ca845d0e8205942968549002a188c79585770bce0e040318343027600b422885cc800f387c00e84a30652049c0aa8f470d72142c04f823d01360504005812b000e167a01fc72d176100f636582b70dba0efa012c05f12ca27c44b0804901de2eba011cba9064a00445d6800117422e7c3a180c1174e2ec422a8025175600f401f8ba7004a2eac5cf8017175a25340088001174204145d48bb108aa1d0c444867f142e008c02d818503060aec1f182cb044606040f483150b420adc070863101b60ad41b140239756004411d8bad142e19fc0008ba1111210545d48b9f0e8603045d7846b156e1c1c59880130b7e03bc0a9819b0c660f8c08682090306039c0ff8022807f0fec34a831b07320e5c1ca82ff01f21814444867f175e2adc3838b3108c20adc198840f05ee056c2ce85d3033200bc0a3866700ea1b3402a820304e100f65d38ba9175a00440128bab173e2ec422a832500022e843a180c100c208042ca817b0d620ac41cb83950c0a03e40ff85d7175e13dc2358707002615b4062813d055e1a3c07780b300bd00965cf8ba9175a00445d88455082a0c940008ba10e860304396838b0c8a05a405f813301e2017c5d782ff111219fc2358ab708c2188401e8415064a191433f80c1071603c4217842b05fe02fc5d783910e5a11542ce85e90b7a17543ac8577005a094c2eb804b009e139c4fa85bf0d361b2c0758a2f004900f6203810b062a16fc0cc8a2f02ae034c1b48622804b11b433540118022045c5d28ba900a63f3c0008b9f1b6a078c20c8dc900ae388479f8bad17420fa40608ba71db210541bb801b176208042ca802505de054435585d9088a00647948397072a382431584970b1a027407c855b00f609042a48fbb0e460c2439e803d00022e8447d8c6311f227d40a6403d9ed2022c6a180dc804b2ec45d384150022045c5d28bad175200045d08b9f0e86))) (q (q (ReplayFast.packedGroup 6 0xe2c06080370b0e2eb40008ba10012000c19d8ba5072a0e5c31283990016004c0548631001e011c39f80f708c5003e5d58baf16622e9c188801107fa0bfc007401387162eac5d68115175e11ac5988ba701be0c441ca83970c4a0e6415b80fd07ce03bc3328063116e066c31983430332088c15d858303e60dbc0d180d700820042007c4630cd6003a001c00505022ec40608ba9000617640034003800a0a045d38415176200341c58bab018200dc2c38ba901be002418882010b2a053c5d68395072e0fbc08a8625009a0e64005800117421d5c5d7801107fa024400180130156029c1fe8baf174e16543128ba108ba31b41b2819b0c660af40fe81350286185429184ab093e0d3c06a401389ca0052001cba70b2a004c001831f08c61394370811f0242021c0414013974e0c445d582b701c6018c45b834303320d541a9834f0346043c032826880232ebc5d38311175604543ab83eb16e61a8400880130356118c272801504d228c4174865900421c4429185b680271a845b98bab056e0ae407180f313be118c45b834b0c8619ac38540118c6200642a7400d9752030400683ff082a2e9a006c00d175600444a68bac802300145d48bb1001200445d28017050203045d38007082a00dc188841f08c606ac202853b175a0f94009842b085e0dcc08d84c50929005e0088ba5001a005c5d5401197622ea40028281018200442ec800680232eb45d7800d17562ec41008595029e0024005800117421d5c5d48005050203045d38415006e0c4420f80df0b0e00440bd845d09ca0052008cba7062210145d5801108ba05ea003cba700ba001a009c6a100dd0036006800901822ea45d8872d00022e845d287c9000a0a045d380cb006e023c231826d175e2eb41f2805f098e0cec06c400d81822ea45d8872d001210440008ba116e602345d785950402021435986a101e210ac17f86d900a62eb43ab800505022e9c01b828302d6037c13d86b5002623ec47c86a9029a17fc14584f104da00d443384c7069613f43638571032a02e456a85bb0dfe06d4080816d002a0032009c00517622e9c01b8ba9018200045d080090e5a2dcc04286b307b20dec1a58034801700240008885174100265d88ba9000a0a04060800900160824105855d00260e5415d85510abe18942dd802b174e105428185fb06a20d5c032804480272ec40058ba90aba082c1048009000a2e9c05d8415006e0964312812f0a75002e00580091762001414080c10bea033c00940198dc2118a009c6ab0b3a2eb45d88ba9000a00045d08ba70176105401b83110a06096429d871b069e0d4c23981470a5a11f4256400b800a2ec40048281018208042fa80cf0b2a1aaa004c00b17622ea400c855d041608240048ba5175e004c5d68005050203040008ba1174e105401b8587002e0e641ca82bb0aa2157c3128027033600a42dd804f003608ec37681eb13ca040a00dc3fd06ba0d541af8345096a01942728610802f00045d08889002d002e0048baf175a002a00cc009174a004c5d88005050203040008ba10bea033c444801700122ebc5d6800a802f2ebc5988bad1752001414080c100022e845d38415006e0c4420f83ff0b0e101402f894d01920bfc11d867f01de0d9408180a301fa13944f28997002a154a004c013175a2ec400282810182080439585eb02e217d413a80cf0542005c0608bb1000a2ea4004401781822ec45d386df01822e9c20a8ba9062210140028281006e161c0008ba1176208042a08baf166205ec22e852f00ee004400acba7035609a41a2833f00c60d2c2ab40118d6a25345d383111662005400889f513be0ae414c86310e26153a00ac94d16622d9c4f189f716be04f414c84410c6226cc006854e80272eb45d88ba9000a03040008ba1175610441c5872d00262e9400a857d092a005c104820b0aba11340788473028e111416b80250c4a064c20381e9005216ec17b810906be165a00bcbab176200542be838b0a5900560028ba917622eb40098bab175e002e5d280c117522ec4396838b000a00045d08ba7006e0c4404780f100be0bfc33f80df0722057410582230c4a16ec025835500160d2c1a04013975603040044011974e13941d6837b06960cfc134834f00cd0026140831902d62e9a003cba7082a00dc1888136800b001c0028bb1175a00240008ba111120e22003cbb1174e2ea479f800503562eb40088033003e2e7c0038ab7069600045d08009087a12fc22284391e523b6400d837706223bb426e873d0dae3f3c7dd80190e2a1e7c3a180151762016400940158676392c00a82a1012a11c453a801708620a9c14982e90bce162c2ba8496802f0bbc1ef8dc9173e36d40f18419043e2e841f48d430e52048c38e86af08f601e41258501013e08f404d81410d721d1c7a386f30b4e38240a2401580222ec42228ba700322ea41888415000a00045d08b9f0e86030437e846f007614ec1b9837104ea09fc3af849702921312008cbb1175a00240008ba1000a00444448388802300045d08bb1174e2ea45d68b9f000a1e7c3a18baf156e0a5c00480c10b6605841888415025200ec0d580ab014e1394134833f09ae3b6400d8e4b1b9236d40f18419043e0fa46998221025a1c74184834301ca3f3c26a8fb91e7e0ddc38a86fd02ea0a8404a852315aa15cc19b80711dda) (ReplayFast.packedGroup 2 0x1a543058b7302fd003e5d4836f176211141888005006e10540018ba5001a0e541cb8625175a002414080c101260ff41aa834f06a6139428c861c800f2ea45d38311000a002c281871b00c62ec42228281082a00341c580c1006e161c1cc83e701c60d6c0988006801700145d48ba71762037c1408415001a)) (q (ReplayFast.packedGroup 1 0x2e9c1888005006e10545d8800d175a00045d0800900060cec1c58bab001600cc29d8007056e00240018ba50f922ec45d4800500022e84007804707c6) (ReplayFast.packedGroup 0 0x5d18b9d0002171c5d840019752)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084000005000000000009000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084000005000000000009000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000005000000000009000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 156, 159, 204, 206, 230, 235, 242] 0x4084000005000000000009000000000000080084000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
