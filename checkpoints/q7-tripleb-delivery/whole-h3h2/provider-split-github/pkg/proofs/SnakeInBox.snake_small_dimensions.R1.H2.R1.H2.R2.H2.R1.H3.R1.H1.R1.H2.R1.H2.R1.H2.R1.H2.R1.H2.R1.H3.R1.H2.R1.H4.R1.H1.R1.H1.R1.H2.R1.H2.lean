import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x112a23)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758723e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3646b897)) (.fork (leaf 0x102175) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3545a895)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdf5b736c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45788f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb0d5a2b2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x20220430841) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12681c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1a228448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120810)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb4d62234)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c4e89b)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe05b9370)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1942682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7506a)) (.fork (leaf 0x16a2b452825) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239471865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346584d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c4f897)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x111197) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1141df)) (.fork (leaf 0x340580a012223846010) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1cc29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb5d64234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1101f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1131c7)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10615d) (leaf 0xd65a5348)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758730c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b634c6585b)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc4f897)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdfdb824c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10d197) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb155b2b4)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2b45588d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10216d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1161a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1121df)) (.fork (leaf 0x1a22c448889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10f18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1d239c728e3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x20220438841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc5582f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124898)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc8589310)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121fb)) (.fork (leaf 0x1822844f821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d81b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123896)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b924c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16625c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x114197) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121812)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x131832))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba56d236)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec578ab)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc558a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b1360)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1111f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc31e81b50372206c3f1884286d71a4c575869086d305040da436194621e5c199434d843228ea10ac21514750d1e3db8782868728f416e8aa905b10b7616e8a3c867f1fa44214333946224342d085ce85430a8414d81b0863f0a9c18f433189fa1b5434d432d82a60fda195c36506c206da194ca3b03b2061c10a43278ba628c2188c4a108dd0c3e187831103610c8e2eb8a30863f0a8c0d8431b8d9a2b9c36343198942128c39f4317821e04440db431593d211da189c4a508dd0c36237830786160c240d8430389121c8a173c30105fe06c2172cebf1d9d09461288d2e85c7094469642d384a234aa168c2511a510b3e1288d2683bf077c62142cd83be3102165c1df187d0b260ef8c3c858f077c61d41eb83d630d2162c1eb18650b060f58c30857b07ac61742b783d630b20f9c1f3182d0ad60f98c14855f07cc609429983e6304214bc1f3181d0a560058c06852708bc5d74291845e2eb2147c22f17550a361178ba8851707dc5c6420984122df213fc20916f5088e1118b6e8467088c5b641f196be08cc0f88b5084f308cc5a64273945e20020abca2d02ad09c6519809107660402137c29f085d099e32786ca84c328f422a828905a9097e368863d0d31097652087f1133a256212dc7f1133a206212cc1051465095e6a08d4304ab0a2c51e42519a460004692424f9832191460d42418e8e1d243a5874d037208c6429885714a5089e03e8078840b2e145c381f98aa228da04ac56f012a28e20f9cc0b038230320f5cc291856055632d865d1472055452141e998322a2c60d41e7988a311c33d41df986e071461c40cd8b46033451d40ed97ee2fd45e48a85179502ee5ef80ed17c1002e0058bf117be2f8407a800b045a08bc5f880bb173e2ebc5e0800b045e07dc5f880bb17e62f5c5ec8bc917962ef45d68241173903d65d98a83176902ee5f08bdf172a29dc5cb400b849e02ec1178bb1045a2e8c1138b9304122e0c07a81e703d207ac0f981df00163b347658b128017002c59041df83be2cba0f9c1f9167107ae0f98b4683d307ac5ab41e783ce2d9a07ac20516e902ee117822d03ee08241118bc5178e2ecc5da8baf173e2e845ca8b97171e2df45b780f503e207a45a78b5116962cfc05d8b3c81eb2d7c5ac8b5b01ea08c2127c22f045a07dc5ed8bdd17922f2c11c8bc1175e2e84120cb8d170a29c45c3423997962f245d98a7f176908ce1198b3b03762cf2119c1e9167d08c62f38a32845f2e940e18ba6845b07dc1138b9083ef08b411781f703e207a45b08b6316b62d3c5a88b4b167e02dc59e422f84462dc2116c20916fd089e1138223040a2dca113c2091701088e5b4800316d508265bb81bf16f108160f381f716c9079e0f581e716a907ae0f981eb168907ce0fc81f3166d07e60fc82051d963b24588420580162c7a0fcc1df165907de0f381f116a5079e0f581e7168507ae0f981eb166907ce0f981f71d923b1c58741f780162c720f9c1df165507c60f381e91681079e0f581e7166507ae0f581f11d8e3b1458641f180162c6a0f5c1df165107a60f38b3103d207ac7618ec1161107ae0058b1683d3077c59241e783ce07a47628ec3161507a60058b1883cf2c9c0efca2d1645002e5148b1480130024561800a839f0024560800a8397002455f800a8393002455e800a838f002455d800a800f0024550800a800b00145318006838b001453080068387001452f80068007001452e80068003000452d80028383000452c8002837f000452b80028377000452a8002837328bc5158a4e836f28b45148a4c836b28ac5178a4a836328a45168a48835f288c00541ad9442002a0d5ca1d001506a650c800a834f280c00541a593aa002a0d1c9330015068640b8006833f205400341999022001a0cac80d000d064e405800683232024003418f900e001a0c6c805000d062e3ef800282f71f6c00141778fb2000a0b6c7d7000505a63ea800282cf1f4400141658f92002a0b1c671000d0586337800682bf19b4003415d8cd6001a0adc669000d05263338006828f199400341438cc2001a0a0c62b000504fe31480028277161c00341378b06001a09ac581000d04ce2be8006826315ec003412f8af2001a096c539000504ae2998002824b14ac00341238a52001a08cc527000d03fe292800681fb148c00340f98a42001a06ec51f000d036e28e800681b3146c00340d58a32001a062c4e9000502ee2718002816f138400140a7800e137c00240a5800e137400240a3800e136c00240a1800e1364002409f800e135c002409d800e1354002409b8006133c00040998006132c000409789760022047c4b100110216234800881070a64002407b8526001203bc291000901d6146800480e7097c000407184ba0002037c167000901b60b2800480d70584002406982be0012033c1370001019609a800080c704c40004061825e000202dc0a70009014e0528004809b0284002404b813e0012024c09d0009011604d8004806702640024031812e0012017c075000100b6034800480570194002402980620002013c02f000100960158000804700a40004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12fe51d878115de1e120f9c2ab056206c2064ca430952290c0a981f28187032406181b0897731e436c8c7a896f00242604107820e28ca133c6d104cd050e18d81430daa06e223ac47516b90a3e1478be887eb0fd474944b587ea3a42259c28f17d508161028b88888f111c5cc44b19472024412681ee895f28dc3a5872685d7364c1758d94894f332c3a78ccc89470acc15688f2893b1edc28686cc893300140db44979a12090c683449599b2336c6658ccd197e2a7c65b44918e7228e2247c7b70efd122600082f7083d121e2d7877e89031e443c0445f88be28f223dc28907fd10960a983fc87df115c16dc42d155a109214ac311148d092e27b884284871eec51d8243049628e43e28a32852328ec11282168517076c0ec81b084b315b42fb42398cb21b0a117c0f902462102116c2db147907de520843907bd07ce23183ee83d706ec27741e9946e1cac571872683bf219443181b4821728cc12c8a75021503ae1b1835f14a1034e6c982f31b2902ee47a8b0311e1002e0f4847b03be07ac1048c2703e60a44145800b03ee08b41178c0717ea30245d9823901762ed45d98bf717ea2e145c380d30b7228c205dcb8d174202ec5da8bb317ee2fd45ca8b9701d6176c51940bb975e2e745d68bc317ae02ec5f6428b85162ef414a80ed17a50a4614a80ed05222f5c5f7800b181111ee0f38c5083d33194631847b18a607a223dc20918460b1416682b583ce313a104c2b508f60a3c5f7820905222f6223dcc05051e2fa45ef8be118062fdc5438bf4851f08245ea8bd30472088e0f88bb8841307c41458bbe83e30a3c23d84810412088c23a81f0890308145c5447b888e2e6a23ac47514662d6c2888b5888eb2d6401e8b5a800f34540038d1688e7353c0028d5088db35741598d5e88d338441cb8e1288cf119c5208e71138239ba233ce6f066639c21faca471d1e0fd474644619d5e073c75842939d6e002475c429185162f0c1498447045a2e7a145c29108c208141454461888e2e72102cb85170e08140408a3083df07bc51c44598c861c8a228ca390cb21ecc3a04447972a024c5cb444597ea2fdc312861f0371110e40e890d09ea210a21ec90d09fe206c421441f85020aac131441d89f21a6a20dc64f0d9110565208193031a254a209c18d0371104648a891314a5103e1fa8478881b1ca451b440b8c861ca2203ce550836395a201c59109e613ba1fdc12503710fe63908a3682871b0c0a186c684df291422a826e87eb121c1f58a4087e311d452343ef85120fda1f6c05905a90fae4f38a36826328cc2fd813107d3181c0dc43e5948a11040b8842687c7175451843dd82a207ba1ecc405080e06da05ac0b5017206c21eac435087e29421e0c85110b606e2159ca45056628f2098ca330bf604c42fb439f92aa29021cace551342395a1bdc8f915ba23ea199c43d14890b86522842d155e109a04aca3b048a05ac10c405f85f20e7a01ec05f147900ee38387050073206c0da40379d2a12b474b402d8cb2290a012c45505c1008e3658acb0d91008601c803b006e28c4015803d0006008c012801f004206ec0168333021204fc1bd8395012a28da1ddcc7f19290b8614482e0821304245194333807200ec01b803d0006008c01280210376291c09f8a3106f624341ea8397072a0f0451e83b30b2a0ccc1dd8a3687ab28cc1d98a3c879f28ec33b87888797291422a8342876b27341a24379948a115c1a14217842e28ea1a5c6390c650d162128a44868710945224333825e04d42fe41c99cfe072474042d99bc60d9c6f241e59caa395c4d389a9037107760858a32805b008c012813f005a00e401b8a31007600f400181bb06f628c404a8a3682831efc3e18258820b0be423a40fb946629cc0824095921a15241dd402d8042009401b8a31007603ec4868039005600b401e80030046007c0dd8333079628ec0f28a390f8628f416e834305b2290c4e6837b0b9e17341a2834b027e024c5218a390cb224341b5859b012a06d440d81dc827f0de45224095947204fc0a08743076a0dda049c093012a28ca1b8cdb71b99079651d8a3114e607945198371042d0f3670e81c71c3d0ea674c83a8879700dc01e836087932acc23b43c38e8628e207dc39701f50ed61dc83bd06d1072e0e58ea28753072c75043a3933626645294397876a28f207dc023004a03ec1bc8a44872716542e840fb8726008c0108a47078200f401c803714620e4c04a80fb072e0ea40dd800300760e8c1e18a31026a16542e843c3877628da1e0c7bf0f6e1f1c1b98a38877f121423c43699322290a0c5c18b06d10e9e1d385fc877b06640cf88408777150c1b643b9831a063c42043a38b7a170c1d183a7959617fa13bc277074d0ea62dd85c10bf90e9e3fc8a4082931a540a48692874716f42e185fc872b0e5451843a18b1e14ea1cfc48508e50e5e1c98037146200f4486836f0f3e28da1cac90d06f60dba1c9ca7514650e4637f863286ff27dc1bf438f8da61b5c52943859caa102472b41cb9d3a072c74f4333866628c21bfc6590e710dbe1b78a3086fb166c2e743739476074410a4333921a0dcc3cb833283bb291c51c8843108a06541bb874303ba11ba1bdc79f146d0de64e3842686ef04ec0ad81b886eb1b0c57586c486e728ec518821904b20dc63d4836f8b9e2b642e6436d86d6)) (q (ReplayFast.packedGroup 6 0x18c29745bf89d61e2c0e887b5147116f652384a50a5e16ee0eb81d5036115be1368262875b032c1d68380891b08f4112816b043d0fae1f5848d1481156e020818309c1039e51d86770f221352070ca3101ce29bc0704559948612a40a883f68aaf37046ec45559ade360a236cd6f1b110b3e167846c89733344673449799a233b2240c2c7197511d66528cba88e7329466041e783ce31c215ecc5918e109fe0f38c6a84af31646354007800e125c6cd4007800e11cc6c2400784ae09fc15e80071a71095e12b8d7084ff119c13f855b19fd119e233855919d1119e233855719a5119e163855519790b1e1638475194d0b1e1638467192d0b1e15b82c719010ade0f382b718d9089e0df801305ce089a0f3c29703ce316a150c181147606142404035801e00340dd8059054200d21c8c683127e070432a863b0721073e3d081cf122a27144f18a1a88c3273c401444b940227fa223ca1513f90fd625c844a83e307c42b7423383e22f94119846117f90a5e0f88297088e2f9a0e4c1c907e911a623483f48b73394473145ab9ca639822d3ce511cc1168e7188e428b3338c472045919c020b4a2c7cddf1be516366f08df08b17377c6f845899b6e373a2c3cdb91b9916166c78da48b0736446d245819b22369a2bfc2cb1af5094667982508afb33d4128457b999233722bcccc719b915d66648cde8ae73274658400b801632322b8c00b191515be5f2829683e315bc0f88bba8adf2edc5e842939d4e0a4a166cea505250b167538eaa856b3a9475540f581ea31d213cc0f518e5002e07a800b18ed082613c8c5c81eb15bc15a82cd058a03d41048c248adf09e4630455d84f2317a149cea90525072e74d81ca87eb3a2c1fa44b59d1212d20e4ce6d039111a673581c885c7399c17142d39c1e0b4a168ce0d05a10f3670583cd08d2385a1e6c3cd1c45125e6c0847384ae35b2165cd3f05950b2669e82c8858334ec160446d9a6e0af212bc00708da11cc69a82571a8911ce2398d5288db11b46b042519a0a094214ccd0305310a36680828c859f33f413f40078ab60b3c0038cfb092e342a003c0071a31156e6728559999e155e65c8555994611d6649846798fa0b1e63482b783ce315a14bcbfb0465079e23081e7058e0adc60e8bf9052d079e0f38c4888c32f8c223cbb7179908165a5820485cb2d24102429385ca0a4c2308eb485270a4c75e42e585ca111c2308eb2888f0a4c75d41c9839239f42338e748393072474242e385c639ec2338e7285c7072474142d385a611a470d42d3879a389a168c2d108d23862168c3cd1c490b2e16582d104ae3532168c4731ab50b2e2368d6885930b2416582571a950b2e2398d58859311b46b342c185820b2412b8d48859311cc6ab42c188da359215ec2bd0582095c6a342c188e6355215ec46d1ac5094612882bd092e344a15ec0071a410a661718299092e344214cc0071a3d0a36169828d092e343a146c0071a3909fe168827f092e343213fc0071a3509e613c82cb01ea3084160427983ce3132119c23305920af414c8c1e8467079c6254205851a111c102827f046609e423a45538c8e28da2a8ce7708be39e2186ca47093e0c322a0ca47094a0c3209cc1c102fe053409c4291947605d4148441b8da2106a23dca43093e11ea20fc001083d107636a841c80f306fc055808b00f114f602c8a3c88f3291c24284788a77291c17c848508f1017e02f8a46880706ec201434b83820d2a0bec1c102fa053c09c43a1837e0e8212dc00504b50c461888a4685b70b6c522453986ae2aac1ac40338066014c1aa453786b629d41aa453591e62b6c47d4533946e1cac56887288a6311e452340fb81f60422054c1c3015111de23b8a468a5f11bc523452d88f2291a1fbc3f7148514ae3a08a388a531cf451c45278e4e28da292c725146d148e39f8a388a431cec51c451f80021f8228ec9571481146e4c68a428a3326545214517931e290a28ac0051031144e4c58a428a0f264c52144bd839e12f2071c0e3146114162e78a308a03173451844ef8ba228c2276c785147513ae3c08a3a82af05540ab42638002098a274c093145e15c2273c0030a59071e0e3893a87bf0f7c52044e5838204e20e2c1c50ce5138e0df807881cf039c51840df81be28c2070c0e1146103960728a3089c306ec01a43e787ce29021f0c3e114810ffe1ff8a4287fb0ff4521442d885a2912213c427148910ae2158a44885310a452244df838218ca0fac1f514710b5e16b8a3c885f10bc52244dd92b2290226dc95b148113664ae8a4089af073c50d42df85be28f216ac2d5147900260048a2689ab1e1c51d44d38e4628da268c9531481040e0818a328203040451944cf88e2291a10dc21b1475087610e8a3a8433086451d44cd8bfa28ca265c1bf0a7513262fb8a32898f17fc51944c58f1228ea260c5fb146512ce3c18a3a855f00242604223948226fc1f5839e81eb0abc07a8bff18022fdc5fa80ed096603d45ff80ed17ea2fdc600860d14662f845f28bcf04462ecc0668bb4896728c408b8a3317be2f945e78223051f2ecc2d98bb481eb12cc1478be117be03d41478bdf098e12cc262822317a22edc1468447040a09fc119847504f22d245348b4a898f0a3c5ef84b314622f2c5e784c5044503d65e48bcf01ea088a262cbb301662ed2261c23f043d) (ReplayFast.packedGroup 6 0x19e420144e38182138a13fc27f14751e0e66587331999138e04684e28eb302ac05681b0881310242108a43036e269c3ac47818e7a38f226bc795137a135a19ccaa306711dfe521845707ed105e20b89a114851dd62db85b503691dc60808a7b02051d8651d85b70ec1154e520855309a10d561ab8aa706a91dae19e8a6f066d1d8604d80990ec228ea3b4c7b509211d7e3af8a408ecb290c28c8ae70a2d1d8e02a80fa83f31e4c51b4081810207e23b0c7910bb613aa3afc51d15c213623aec14f07ed1d6e3a981088eb3000c0dc451f8ffe147a3abc5a1121a23ca2e8c81b0ba11d5633b827e81cf039c51d46fd8cee1a621b0ca3109fe0d82073c7b301cd02ce05985b31465074e37e81d31471184621986108dcb291c0e883128c0b0bd405e83ab0dc9131e1d9809106a10fa630283e8898328cc2608ad3098d1d4e089811514a11d4617b82870b85020e04181b68e8710e4520864313861a4a317c7b70bc911c6523848508e116460768297022e2f7a1a3ca410fd6088a13fc5af068d093e2c984c4840b093c6338205179609fc1dd84ba8aa31544317439d873a16421e6c39d07991576127855c859f19b416742c18cda0b02164c66d059115fe336857e84f3093c13c4209849e08220f3c205049e079a07ac24f01e9120612782050901001e102824f0cda001c6d74741840a093c13f4467849e081423342b7849e081415b4297849e081414b40ed849e081407642c7849e08141638cc08ae7002c2b944698aa211a20e4c55103910b8e2a882e28b4738a42d145999c521662168c39d05a10b4e1ce8e0305a51cfe7148e2c8e7b38a4717448f891e28ea39dc187031206c239cc495193e32a2098ca33014214340984729883a13e436a87288e671d5c3aa81b88e6328dc37b81e98e9607a2395c69b0e532b8434a4727948a11740c183428c1b2fdc3068bf48e4b28ec0c0823d04391c8e27987218f3e1a4a38fce550dda395a38ec205049e0adc25d83ba88572914220816f08551c6e6bf8a3d1b42368c38cc2eb1b0e35ac6b94711839612d41d487108e2b1484578849083e31ed438381f08dfb1bf451b470f9342106452145718f2228da005c24f0ae21c5463381bd0e1e002a38ac279001506f60de8c52849f093c51b45518aa229121cece071c0a0e7448d8a308e233ab4149470f841203d22d4c5a90ace132a386c1750deb115421845ad8b5a143c2eb46f394860a24378c45507ed0146028802109c11bbe523849f077d1bb64db89b503711ba651b8a390e961ba411946eb946e28e43a584af0dd304bc2914095947602bc04a411797ee045c5fa41938326141a373ca410fe2212c0cf84d08dcb0e2c1c046e38b5216b40da466f920a19ba312c62514711b7e02c86dd807e138230dc4cd01b21322303ca310c0e13ec30d86db959a13ba30dc61b14611b4e51986050ac213321d0c56707410dbe518879f09fe0dba363ca370e921904206433393820cca35dc9bf0c860daa199c33314811ade13686ac832b21140ca884282b7134c0ad85268d5b0a0c13141938326144a354ca3b044a05d41a646a7948a05d421d84268ccf199c42542ed85da06da352c6d10c7a097c564869a8d4710cc5284649947608f432446a18da206e234fc1550a5508ce51b852515be149a0f8c567092103b60f880ed04650b963218a36840b0b94281820481c735cc6c340338ace06d2015c0e301be00cc01581b68d1f39544db8e56837b31e40de8c7a8d17193c28381610d951a1e71c8e4a8cd308e432c86688d033284654467394721934365815f078519c651c864d0a56057c365466f8fee1872336cd3104ee34ca1cece05073a381a335cccb0eaa3332334c0db0d95197e3a3865e8ccf2b2442445e794721d242f3412797ee2fd40938129036d199626f81b482bb057420646618cc228ca331c1bb0515198612281008cbf1d34529465d9bb637b232dc12501ba1b3232aca45055a17fa325ca3b048a19260c082148c8f11542174285850a098a1b9c23f06e518e634980fd0d3118ce71e86319c9a3972317c46905c6072c25a82b507520b3204aca3b044a0252316c74b037118ae33a8679036918a66548cbe8b8b17145224601948a115c30046278a9a220a312c74b0aca148a311c001036913c651884fb108a17ec0918acd07c507ae27881ea8c4328e432687490a55051e0b181470a55187e3fa861d908603fc425461b89f6181c1f14619948a05d430bca4508760b822b1ca330c0a158c26645ff8bfe2912309c4ff137e210a308c44f0861182e518891709fe1826518854f0f3e1412300ca4503020d0a2ffc18108ba0d0a2feca390cb215b44fb8490896328e42548153096117ee09180ff09dd04de2698137081917e651886050a920c9a2eaca410b8e17522fbca410c86270c26d45cb8b9628e22fac791079d17be29784a5147117a6481891107450f6e1ed852c8bcf194429545e58f22178e33b878a8bc313d40f545df8d0a1a0c0da45dd82e206c22edc67f0cfa06d22ebc4f703d50d2e33e834a8bab290426c84db0fe219040dc419989b606641cf45d3927a24fc0da45d18fd6147a2e7c1810f2219ec26245cd887217122e5c5610e9617261e18ae90a4507360e681388b8f26744cf81b883f307e451845c5884e2a5421745c384d2098a2e0c28704c50efe1df8a4680c7))) (q (q (ReplayFast.packedGroup 6 0x11f4249852c809f013c270462d948e14b454e84ce8bb3164c1f485d880871d243164035808600d2003c82505f602cc6bf80068e2300dc0e48710882f105c0e186ec9053203c2f7482799ae328423a450989520b7a24bc50903d50ec623a8327892e0a32157c3b1055d00de01b832714863a544fc8e96806f00dc51c43279d2a12ac74b4323998a12520b1c327158e0c8a0aec16302b907f63a781fd1471209664781d319211ce651c8cb719861ce2411ca47060a12942974819948e0bf423847e78f02393202fca47094a017a384ca370e1220623b2cc9f0fcd011e1cc804683ef290413a81f68bbb05e42ee44b989720b3a161ca4104ea12141f34047808e0b0a3afca41133a1d7a0cfc18f033e1d922f0c2b30bc107ee66581fb1999206664f8ccd0fcf32a43d441a1847e05d411280af043d06460c881a10ec90ade0598a3317c2045c15b4633947a0ecc02e8a3d08ba0a7c16a4297856617fc51e428f81660a5c31940b397662ed414780b314651c0e6558cbf0fcd074e0e98703147504162528104902f1d446c54815890a11c454e852c90271ee44e580089023338c3bc8ce0901f1bfc38081b4852f0a5c076860d17c1203651d880b83a6133a07bc81d01ed034606883ab0fd9202622084288ebb290c144875c900f0da457e8506861f05fc0c1830e8bfb28e43df85fc900b0a2425484c6900728ec3c984be8cdb02441a944af851a3354675435386a22ac41a9415b895e056a026c335009a0cf2146c66d05190b3e33682ce853319b414c457d8cda15f2128c66d04a1001e336800690030a2451e47fb88aa28f213dc2f704f6098a3fcca43051211ec03583f68fef28e43df86590ac21c5201dc81d00751fbe1ad804906a11fb61c382f507011c6e199819509fd161e518891709fe14121fecd731b1a1c6c2c08db50b0e37242c58ddb05e237b42d387c907fa154238dcd8d0e351cce519805d0cc11c3e2c987930f151a0666c8495094e1a02085ca3300ba042a20bc4170e1e06da2cec50f0b391c963998a368ce729142208175084d192651d872514fa1922338ca390ce62b5c33847e799ae327c23a47e59486144c583851a8beb1bdc51d87b301ce2b742fa40d39b26365406982ec8fc729143238a9107951a6e34d8ac90d3119163228a3680d328e411f81f500d207ba1ffc06b07fd100622a840080db01b41f347e18cf60b82264c5690991166628785988eff2914220817505c11bc63788a4285bf290c0a9877e845b28f416f8a6d04590f066c983c11b291f7e31e87490da207123eeca3d08c6017416a432d9486118c19647db948e1eb4242466d99f21b7c67b40f58cda03d43ec8c6e81eb03d464347d998f231ec54c8c6685f736ac6d482fa881339542048e568b3b16742f047d79482190c3fa861589a22c1c1cf4119823206e2307c60f0c2a06e23a1c74306851f5622f84550a0d0cb652184a106591e8e40e81ea85cb05e4172400d8eb2003228eca410a3a2be426d47038e0628da3c2c181043d1cf614584e48b47077c3c2437393e600221acc3731475056e0ad81b881d70be407583588a231b4431f8698807b144401e8a328b331efc11c457b9476085c540821c8aeb15ec2ba8ccb199a330c65b8a9f196913be27781350a090b4e16985a285830b4c2cc428d851a0b0213cc279190d19b607a8c888b471cf42d142cb8e7a38fa164c2c90cda0b2c6be4795859235e23a8c2c91aed0b466ff82d081a3033c068474388be29122cbc0b30b2e28ca2d9c0b30b6628ca36fc7a3146d16c605985b11465039651881110eb20392345c1f30f2a06c22d6c68b1485093e2208742826328ec3db824e81ef19e42d640f1813e04c200fc0f7003e03c407042e5815a1b7a115c22504560b9434945f7887217da2f7c5f51475173652387030dee17ba2adc2a70ab5109652282a50b99089e52184a10849003600682268d5b0aac35642a385461d42201c50f0805102621184088fa70bdc136841e842b085451d41f183e228e215ec55d05791f4617b835c8f9f090c11f87158e2a28e23e6ca3302122a0408145a589fe0dac19982e0817f23e41bd834d0b4a02fc51847cb8872109a3e4cdfd05a11f1e32987c481a303440d847c58c76137a366c1930371036608c80d90d990fe651b83f909a50e761d78380819b030406381b0816702cc0668a3085e30e742cc42ef872a290a0eec2ef05e22942083ca33020e29b40ee473f9bd20f3639f8df907991f0e4d68e568d431b54350411b8e0e1c140da4019803600645fb8bf5024e046c518860d14651eee2598af509d507961c281e514850bc66c982f11b291ec606e81b885df36546c982ef14790bc61788a3c8eaf1d5c01cc81d00711eb652384cf156a11da294c52315ca14a22c8c5910b4a2ed40768be117be18340578bc9052d16465188bcb01662ed42c847a58b36150c37d87a487f32bc41fc47ab947232d425387a9997e3352390c4ff0e4118ce5188bcb0b210ff639e863280ef0fdc03b83fc86ff0dfc51c47a790d221ac0da47a590d615ac265426985fe09a414d86ac8f13062400682a700821e22351c4370d45125666d8495196a32fa3d0c845032a196c0dc4215843a29f410a479d8b8e141a1d3c3a714651e5614082f70add1e3606384e08f1306c405a84e08f0f28c448684ff09dd1e1648488f28807) (ReplayFast.packedGroup 6 0x1c422e8a3704ee245448c842f07a20d140c1817f060e249a038c929030605fc03883070b9901c651983b300ba1174478879111b2090c038808d0f722442038c45d11ce01c416a492988ba0d1246cc18111b2173a493c62d068a240c51c4919948201ec4f286430c29245652180c91472240c1e549138cf60d12488ca310a9e0d82481c5af1205241e199842e8273075409c49038dee1ed42e748e78306239a3fcca43093e1fe23b8ca3300ba09343b848ff9cca0b8a3e1c7c31ca917462db85b50ba123f601c861291f7126c52848f99486127c37942af89360aba404c16f10111ea665487a9051923de15e84bb10ed1d76521849f0eb901ee4e1842e80eb01d403d82d68ee328cc1d9877091e319ec1a148eb88ba1c9c1a188e782fe06c2239cc9f195211cc51b451999aa0a621b4c51915d20da22e4c5c91471195e521893f0cae141a22fc45f14890ade5188bcb056d23966d0858891c728dc24084a70971238630c8a3c91bb138c51948db9472290c32c8669028f12440a3852a85530aa423346a9815e1aa20a3c133028d236656e84d4832732a43d54009924227d43e08008828f141c0c9814703710a4e2b083c28397072c14948d7860e20ca46ac28b02d5233e51d87930b4222da465c1d30a5d22b60ed88ac8c4328e43d986f70c4104860908bf6873b0a6416442d19bd20b420b5c0af02d502c6058839c91231edc44848c992de1b12463c7951b1501e60eb80788c4328e432687490c4122b60ec831e8c4f22b431348c58f661a1428782388ccb177c3324373941a24941b948c395ae0f0a2e8c5d30ba206d2460c0c3073922fe0e983f0917b171c2e985068c7713bc0dc439f836a174c31d839e91771bdc021853288e711cc43e48b983aa0c42084c1d7062102ae51980ab02111cb637b80430e590b3632c87e4856b0ad4166464f8c9e146a442c307110922de51d86f70f66131245ac7fd0fc9201e5198923100d18861e18ad70c41220e3d5828c8c1f2fdc3078bf482631e4c098416b844a05ac44148b381da095a458cda1105d1c3e37b870e915f35ac4154109811a0422455c2550fc922866ee8dec905711b44188d7f0aa91e2664f80068e7b005c39e417d83b205f2006c013002a00322bec011001e1e22164c57d0591094612882c88aff15f42bf42c584a215fa0e5c1cb05890ad60e582b48b1320ac2c4488b9056372a417c82b1b9109e613c882e81eb03d4417429999e20a62416cc85105912b62558a4313f212b451c40d1853a0342443c8a1148d17862cf85e08b7f074c2df4815910e28ea276c4ed1475121e2438a3a891f123c51d441f883e28c21acc5b306b106860e881a08a131424521471b902a291a082c105148d1676342859c8c8f191c52245f588721c6a2d4c88b14750e8643285a884f7150c1d0416382c628c2132c26504f50d2e2fa8a3a84e71c1449f8657069505ce12a8272806b05cc01a4861909e213432f476394721c1c2b587b306fd07ae51981110ec5049e28581ea800b2fdc5fa8005024d1e663a8847510c11da651c856d0ed11e3e3cc878f074522a6670828c911b28e44fb87b31119229e3d988a58dee1e2a26fc9f109bd0c9e66a832690fb21f438148a1890a0b9c3164807946615b452189f70da6133430d85c7100e146432887fd07d1226e24287ac913339145218a411c660e542a843bb877611ca448c50f0d85223e51c89f70ada1efc446c6590e2920c66cf88309117164c3da84ec9113090c26a48878b26123a43ec87d19a904765fb811d17e921c61d98870806b031c01a488588ce16f2441c245043d22066b5803682432fd408fc11f024121fe2e585e7037121ce4398a3290fb129c65b4005800a183a3b8c7711465121e3da848690f70b2c72642218442087a43cccef053113b637b879309d921de641882c90e30c2c43845a98a8e16a243acd9d106121ce12682708df7095c1dd45a98df616a2438c08d06a121ae328899f0c821d240e24861864e00da42fc3bb1955216e1dd8474904f35d46c347ef9b3a20c46e245ad8cd216b2318c7811d0e18c2388ccb50f5632fc413428d99d60a32366c3bb195632fa1adc35b0fde020a318ce4d1cba0b8c388412182422942233c28104c50b3e23382ce8b5b16b436645518b4e1e0431885508843108421181b68f4713ec422455b8da218fc34b405780ae02b42ad42fb85f606c21c6c305071a02f41c0477181221dc2259c50b0f45123e3db848f15e612ca42cc2eb1ad51be637c86fb0369215e3f9895e8f731dc45194459946e279422c41fd999607f466644df8f720022133c65309bd050e13381b90a1a050a42aca3b0196192a189c305062520fe51b89e5106f190c1fc48358daa13e434a43598b4216541ac8a328ac7319c2b14833948e127c2e08825851614ba2b1c741096b0eec25d404f8ac606e2010c021009d107e2cf84f50a090e8637d83a087fb269c0dc43a98cd206e217dc307083d081625a83a8806f0bec01b83fc816702cc41282048e3b2094059871c8aa300dc2a8458985f616221b8c2fb06e1079e05981e6890302cc41284808e8302cc3a044678166209423340ed816603b21ddc82507750b1e41280b3058d15ce4128572801720940058c9d1965072e01b81ca875300dc1d4483185f636ca417c825193520b64128c9890570bec6da447d948e)) (q (ReplayFast.packedGroup 6 0x9e613c8c7901ea08246298a9718f512ae52184ab13f511261998448821f00e4087439f873e290218bc93d062d161e37b880c84c3098451e41498292291208cc2ad023104c60988a3a8ae3202452243738f7a0dca084c109148d14a645c8a4689bf272c26f43c98f6a1c3a180ca47079214ba043c529147101e6180807880ff01fc0434287850e29122a6ca39118614aa03bc24300ed0b9615882e48607150c18140df8a06037a2a5ca4506862a4421745478baa12b420744d38f2e134a2a2ca45068619643ea453783a612b4297453580aa042a299c61b0371149e39d83428a3f28f40b782b308ba0d0a288c79f146d142631b87208a03181c0dc44f3958e211a271c07d09c513ae3cb86770e51134e33b851082ff29140bf82da898f291421c85c488b3098c0d8407980fa01e21a8c29f1479030e0618a368023005c0088307094a0d42215c333084d10161f5862c87ff21dc25d43d78cf6109a1c5cc6718a612ec37d436583e60f2a19cc3ff07ed0c5e3f5851e85e728c4486860685bb21f451b42a1810215c4269428788ba0a7c215408d811a00320aec13702ba06e2120c4a5098d089e523849f0a61056e113884d0481014e51b852710c2056a025c339066d01266548739198a1a02018c0310f9a014c0258336806300c40248336849728dc3cf8836821f06d437185d681530bdc1438536810f0d94043810f015107ae52182870a11078e33b86a483c313fc4df869c81630e2c05841cf8e02132a0d7c4350851068e2398298827b28cc5f081170e81042e51e82d7155e0b72080c2b30c8e28f2047c1e303c2040203bc0930be2040203ac32b0ed501c6220870c80df291c179829f146e0ab448880710566241404785350ee228e44798791039e01bc08c85b10dee01dc3f486670cee068c3b88a390dee28cc02e839700ea024c32c87b30b9212440d782268157092c520408f85e60aac158886701560bcc43288630bb6219c0378071146e24443c882ab0562117437b807705421eec187878b0516133c51982430a5e0fac04780af02160abc09e8113022a1a8c21640ab8b7a28e203bc5af015616bc519805d0b6a16c42ed877500ea070403b40ab876628ca037ca4305e60ab451b8911120a0acc038845d148e07ac08c8535072e28cc02e806f0ff211ec3ae840503e60c5c05542278cbe213c120406f946e0bcc155829f055a2414159807103d623cc2d8891102320e5c29a806f14721e44520864313ca26fc30f86e7117507ae5218a370f220bcc038845d10ba218c43285db01921d7424f8289147207cc4388a3301f716bc1874077811a07ca037ca431466017422e815301f607ac1268227094201dc08787b900de06da179c2f3148d0f4e518891709fe1402037c08b11ce01ba130c3b304c10c562a2858685e701c418a82f3146228dc37f83d3062a28dc37b8a3903a6208a1e9c9090b421824279880f1036168a179c31507a628dc37b877114710bb617982ec87a70c5403883d310ce0c1451b86ff0e02241401c853487a70c542e68a36862b01c422e831514621e5c2d089130bfe13aa18aca37062a1dc451c85ff069501b603683de80df01bc03581b280eb198403a43158b5e01c422e8a3705420d12187c7b511490aa61b8858a8293004c00b88ea8187151c22c40738a9a1cb2038ca4700e2117451b80c3146e1e4422e86f70a660aac4888073066610b433d890307ae28ca061ca390192129406182b1055616f4185830711ce05340ea842d09ca1eb418a83d306661f5a061ca4708ba1c9c1a1817f110901ce33b8a4700e6052451b879115ba0c3c3d6848480e7030c299829f120a0acc5068a0b03e606fc154867f0cfa176c03981df0fd204640d1884a855328dc0a48533056207cc523830712220aac37b879115ba152c519805d07661d6404682a88a971bdc3c88a470f6a131414584708a6728dc52380710a6624420a4ca370f22291c0388a41107e190c4f2854f146214cc159829f120a26fc30f81488a671bdc3c8845d11e21c9c1a1817f12060c1c519846707af01741d9866e861f076445b42a98cc20aa2039ca370dee1e442ed87e90c3a210c039884a8553131412187b882931b9c45d4119856624141bd40c3948e234c4768add055a117447883d10e4e0d0c0b7817f061e0f5c5188797023205241d585bd1472030c4818a36818728cc06187ec829311741568343061e01c415441199462161c27f87870a96052434a819502310f5e156845d06860c3c39388f107ae01741d785330b7a28dc51c87910b9a240c3374533861e01c415443d7855a11741a1830f0e4e01c451982a90b7a28e44818a3687a30ccc217424b93ca04f208dca3902361da20afca370c7a1a640af8532806f399401b41458a9e1162038c071148d04f652089bf0fad04e640e824a80eb222408040718cee01c2039c6890a6622ec427865e80e301c4159829f0c4e01d41588073027205fc18385bc80eb28dc3c8807100e60a7c4888a390dee0ac422e82b30c4e0f44519805d076619bc0a280af048a042c399808d03e604f403a8316828b0d2c51c41398b7a0b8418383d7027104f609e81450e7919be51988d911ce090c04687b887a31bdc2d789030f6a131414582e107a21eb2313c905146e1e4452089e50c8626fc3eb86e70cde22ec0648a3885ab21743134071946e) (q (ReplayFast.packedGroup 6 0xea6108837f948e1b9455a830083db195451e419f895a05540f681f0832f0a042e141938626291a0c8ca45032611740a681a28153291c0548a390422129418041638f26243433b864309fe0d840f084ef0a861a843f888fc8277290c3fe8191033e096a070c79302c502a60548211148e127c18040a98b4a1c3452180a90bfa28ca054c4cd1482290c05482110b4a007c38686fb042616c405780cb1462196451e87b314862914583893f127a1244099856b0ba6065c486813b148a0b841998b05113a1f9422f82db0686110c15980e10945065e521845f08ba146c3fe85df075104ee170833305b60d0c22182b308ee038627a87f10efa21140dc80dd0bc102a652185a50422007c38680e101521ecc32c8517113a1242054c13b146602bc0658a4304221334109820b0b62080c0cb845f1462290416d834301520acc4868699017e1d9c43684cf146e1a241f584f10ba9065e108801f01c2290c32c85068277290c2d2870d0bf9038652185a50422007c38686fb099a29042d8899d0276133452085a50422007c38686fb0426082c2d88203015e032c07080af146213345208a43133a169438686fb0f660dfc51e856503721dfc27540e1948a28c44868a43133a1ecc1bf8659032e28f42b28037037213ec291876306fe1ffc44e8967112e177c05f851f01c1148e3f2874305661a6442287670bf504ee51987b50ada148c519856d0f6a04ea2a2ca45055a15122d2c211148e129418045338f261a220fcc1b9008615943a24197946213ac3cb84ff0c75064e1708a45044e117427281b30c8a07e40cb85a48277064c491813b0a651b263648a448e1b1bdc51b46fb8df6188451b46fb8422291c25283008dbb291c25083008d931334520821301960ab432a8a330686117c22a8a43118a174a075c1b5007203aa353c7f103711a9631f81e08d3f136457184dc8d3323d458288f28cfb190c34e4477921a11da338c3330ba9193e0fd84990f050cfe48b833e82c715240b145d18bb617064df86430e4116de44d8a468a7b0a643cc45398872117421845378cfa1422290c4ff0d25142e3e58a44899b084452387ad090912f622f854a896f26fc26844b58f221aea061ca370f22030a24ac67b068507362068645039a1a7c27242678c56099a1d8c6430c4d07f625c81fd076111ee576869088ef00e447a446f9486115423d435d85f20cac1ae44678f6e090c3d98271147109ae1358466886b127c23741338a5604cc24843fb878614dc290416182c221041de83fa88530eac51e43d39462182c3cf854f15b20f4a1eac4ff0d750ec625387831472000c0fd81b686d31b5428586c8869b143436a831a845326a43274227948a07cc2ff41df948e12b44fb847703a228e20d1ca4503e60d0a0c9ca330ada248c3da85af099905ae1b48a42827b074408aca37193e064a089c229097903ce0e9829481df090c3d9834c81530ccc22f842c805b28e4256849f005a1c52006c00d148d00fe22080a8806f0ccc170401f895a0c02006c00d0b4228c2006c01f001a290c0ba8a3d05ca0f2c155828b08520c0200fc5af146500365238037003e05ac3bb876d0ef605d42d785b50b6e28cc0d0837f012600fc0068619147900365208a3d01c200340ec81db03e61d0a006c00d0e860acc0f981c10eea03ae3d3831681c328e41bf856513ee196433886690372171c3fe899681530a7c37a403f8ba6290430c8a3c806f1684518401f948e16bc51985a11462007c5208485007e02a41728a3c803f16bc2d08a331462007c1728a3c803f1dec3b6816b1ba2007c5218e45007e16d42db85af146616845188a4701c212147198c6704f22f84076855d18de0ffc6578bcb027a12d46558cc5092a002c2ba817503460b243bb85d3146e068451c87c70e22327c1d887750f2a00dc32c848305f208942d8828b043e14bc1248237095a236c248845f012610b451e84350766174412a80ea806f3a1c0d08a390cb20be41ca82d902ea23a40ef817b1bea36f407783950a7a15f46b5803681df0a2c743852f0cc2117c73282db1101038652385af0b4228cc518803f01520b9451e40a985f20a2c267403f80021dd400f8a43007e0e4451b403f94821f4c51e401f896e16bc5198699003e170401f849f148d00fe0548321044d007e34c86a50d3212dc2d08a31044a16bc51985b102ea1b7401f801f01c2044c08a80f301de14e41b183d5093e291a352c429104a291a214c49f148d0f560ba83d508a61a921eac17508520d641ea46a587aa109a34cc2f9148d0ec651c8cb5094e0ec225bca47093e0be429781d903b607cc51e43b7948e0a2c238416b948e05ac51e4359876e12da0b5c5a1146216bc519816b03b607641ac8a4303e61f8a21dcaf910910d662d88175148e10ec0e8848d06b228c2344ca370a921cc2311c5d30d4e290221dc43b148e05d42d785a1146628c40b581d903b628f422e81f3086110ee51c8a470eee1dec21d8a41147a16bc2da85b70b4228cc2e98a3105ca196451b88d50f8a188a340ca3d07660a243ee467f948a0ab43f143cd879a0b646f445d78cfe175a337c28907660d72330c4ad093e1f92313c5db0d25183e52282b10e4d09365228457085906ce126805d036513ce279884a8c13124c47d455994860a242ac45c583aa075c0f945a3814a028c08b860f1465) (ReplayFast.packedGroup 6 0x58442080dd0d8900ce01982110f5a0fac523838f086a290c2668a4104260dfc17c8a3714721e4c34482e105b61dfc199845f09d60b340f68643082900ce1c784351486133452085b1006628cc0578a370722058a019c213086a290c2668a4105c20ccc1c7890d04221eb41f5803b124a247c23182b30b3a00cc1c784630566167410984351486133452082e1148a0ccc10887ad148e174c0df81f30822253c17c8a370b9a1e4c1814411899a29042e98b0704221eb41f582130aa61394180837f033e28e2019c4110f6e291c3f5830106fe28dc51c8391006600b2208c61d09b2171c3c7841088c7084c21a84cd05c20ccc1c782110bfe1d0c51b87b7121a291c5218a4107220c041bf82f9095a00b451c81ed0b9a159c32c88c50ba606d401c814702ce1872230c3eb0f590e3e10887ad07d6291c51880af146613345208435148600ec2d8830106fe0be451b85cd0f22190c2068a390e9a1ed448f89250cee1964317802d141617ac32f838f13921b3a157c56308e9022623282ae808b28e4044804503e910d6108812a87a329041e88643031902ce5f08a331462045c059441385f206c414584e2878716046bf8d8a8753327c02443a7948627dc45a81f8801f003c3078377002a08e21c9c7f103190dde522845d034500461d980910502004212bc28f04ad0d6e183835a801f003c00b823886af168427642bb8b42200a143ca410fe226741014273947232dc0e88c9f19c21ea212cca3b19c604f41464239851622a42dd8114841b31bc43b420b90f20a6409e8ce084071a7c52041c18eaa28ea0c9c7b30bc5063e51883e90725063630a8a40831728ec3db83ce82f7290c231875c82ef291c24f853a82e71efc2b68714825b330c66c410b948e127c17c8530818319343ef400597960a3c2ae8c6718de0ffc5188cd505ba19ac0fd8005016500be5218a471476291409581d9005e08341b28a3c817f291c17c86ee812f291c0e886dc80b728cc3df8258808b011402d83568077291452384cd1482084c10885b10752290c01d80bd0196064c1828a31146628e429787b70cb21b4c25680f103e2171c02986c91479014e5218545147900ee1d4821100a613341098a3d017e0acc2ff8097015e28cc159874302ee2904143803b06fd025e2c8855d01ea002c51e80bf056617fc6338c6f07fe32bc2ba82130686113c22d83a914861d0c029821101521eb417080971cca37d42668a41072a39146e88e330b622f2406082b30bfe05dc520828700760dfa060ca3317c2030412a810b06fd03066b5812d0f5a3a1c5238dbd05b20dfc23f8a39196a28dc64f8121094e01242b180c0825b28dc30540c18afe062a01dc81d0f6e290c51c803b0cb204cc0f885df0ba616b205fc213147a0b8419983a91486084405487ad07d6014c2668a41041616c410180bf0422084c26683a900a616c405780c10f5a28f41bf8a430cb228cc3db82e106660fac096870703e2159c4bc896b074e186c1e184d909b606341bb412d948628cc5208273148203dc0da85d308ee0d1a060c37f147102fe518837f14721ecc32c812d02e606fc06086d301e2171c486859d017e23d42e9817b0ef2199426c81b50c6a104a0b9ca3106fe290c51c86590f662904143890d0b3a07c405f88f502f61df40da81c1086a117c0d1412d86fe28e432c87b3147a0b84199825502160a1c48680bf11ea05ec3bc8491026604b4274857708c205cc0c6818f09e5042e51e8a33076628e43d982e10cee0a7c3198743047200f415d810a88ef190c51b44359486070449f8705044e236a208c37f0d1228e21d4c21102550b360dc89bf09a50a1e2568300839b110c2e94119895a179a07cc0f9148903861f480e081f3117414f8570817710d45234053947a07346b58a4504260b841998e6501f2319c13c800b015237442668e33148208442d88a471d0e1eb41f582d906020dfc17c8a37193e12b424f8a39196a17342538cad14861ecc32c8cc3026615e40f685e708a233643a189cb13920f043a3874d1afe15fc15982ad0b0a37d42c8855d18de0ffc65487ab05321d446c58da10b12162c17888990f9237b46ed882f1b7a1fd408c8411017621bc30f884b0ece282c02941ed948e1b942978a390cb219820e6ca4504261334520821105b6117c22a81cd14720dfa0e6ca430cb21f9425683008317327c239853c8257291c24f830081f307b42c8855d01ea002c51e84cd1482084407c8c5311ee32bc2ba8a451cca17fc037829f1b7a35ac51b8c9f0f22190c0248ca90afe291c74387ad06020dfc17c87ab05321d442e680a9093e28e41f582d91bea37442668e33148204dc36383c10b060dc42c582f111321f246f68ddb105e36846bf8d8a81f308441d48a470f5a0c0417c8a370b9a28dc24f8a43095a0fac51c81ed147a13345208213041616c41018a450bfe0a5c1438037055611dc3b78767141628342f386eb01f2243405f812b146e28e42668a410426084405780b5146607340ad84f3108a1fc427d887e825713c42ea81b90fe21b9c22184f3031604ac02940f9899a290451e8213006e28dc52183eb147208442d88a31015e02d451981cd02b603e45218a391202197c4e482cc81f3212c42287f110fe035407c84c088ef1334520849f148612b451c85b111ea2404485865908a2204c33089c90cbd))))) (q (q (q (ReplayFast.packedGroup 6 0xd661838804804f291c17c8026862328f40f983ed0361009e49e893f012e28ec3ba8a37004e042607985ee804f291c5228a37012e28ec51e829506220424294871b080a17140a2842f0666190c0c682770d5a0684014802708cd0d5e3cf83d4869b13dc35d4313948e127c180430f84ae216a181c4f707610b0e3fa890510950a5652284551479092e51c87b30921020e51b854f13ca092a036c4ff121a2112034c2c300da020a02bccbf0a31001602b8c6700160014670834b061e015c002834b147219dc3c88a47147a291414f8c6706061f8c521822106a208a45f08bdf17960a5409887b7069a0b9408a8701101e0c4c27f8791121a0d5c051806886af19dc08a82950c8626fc2e987eb0b8e11844af43139482185c0b88540861f0924187430399c2314c1a584bb041208341894057800a0d645228a47147a03e4629835701da2f7c02b8303053e11742638a41137e190c3c8814900f206c4202832d11e2063441c869286b30d2c51c40ed81da21dc41687d911650d5e51e80f918a608240028ce10482327c109435189aa0882109c57304250c6e11e82410aea04b42714313847a0904187c5750e72138a0f3c4d503cd0b766d1882e858f368c44542bd9b46162214cc79507850a3e3ca8d8c851b1d441e1427f8ea2363213cccd7053109ae66b828c84cf09e4656424984f232ba005c279001503d607a8cac848303d4657423d81ea002a115c28f057908a6147855c81db03b415e42238666117c217416382c628c2108c9bf0a2906160c288d88343084452341918df2099a0c5c29f0a7105a64148a3a828b0d94522413d828a28da098c18b147504a6156860482230444522411583a204c2083c313148d04161ab8a3a81cf0a6c13540d784920d6205ec9e109ad02ce1148a42805b1294016408b8d5228ea022c38f146100fe04f8240800b00fc629820901ea0114110831b195e022c01f804518a608241108115007e314c10480450442291c09e80050ece28f40598a45053e142c0c481870a8102ce6298209044229041ea8bcb051e0e2c239408b873a327c0244069814a13d2022ca3d148a0a7c2ff403f948a0d443394005800a00fc07c8a3c807f00fc5e5828f0aba03d462988f7063601a401f8bcb051e157407a8c5311ee32bc18d87910116001452380b303a61bdc38086ff0ee61ddc51c8cb70e720e7438480d7017a0112034ca3317c2045c38e849908e60e72022cbcb051e314c47b8cb70e0628e411e8791007228f447a8699072e11d42528069008a2f7c38e8bf717ea0cc4094864f0ec9035e41e883b0d2502f652281810e1208f40e980bd084a0a943c28c9f148204fc1bc822b1952290c41c8cbf031a33543858ccc81671edc2d785e4811700fc5e5808b0f2219dc13f408b99c20a3c2ae80f505ee0ffc26c86f701cd001601f8bcb051e157407a8c6718de0ffc18d8caf01ae00fc5e5828f0aba03d46338c6f07fe0c6c5238005146602cc24c8cab073a1eac16e808b0342291206bcce104a221e464f80488117319c62984bb0115001601f8bcb051e157407a8c6718de0ffc657831b193e32a4024839d022a11cc1c58005148e0684522400597be001465f8cb70f2219dc07d408b94662f8408b82c6807f291c3c984e90b4200fc33b85bf061e28e41bf403f807e314c10480f509d2291c5228a3317c202bc07688f7063632bc04585a10f261bdc0c9408b947232dc39c81d1047e0e7438185170716130c06b8a3d020e022c0c8403f8b4213a45238a450f2610a42d08793007e1bdc0c9403f948e13a4522838d0b4228f401983c917be03b42ae80f502ea00fc521829f147232dc22281d1091a08843178295195e1ce438086ff101e0e74311875702d21c2430c8223020910a651981a114721bdc0c943c9834228e433b83c8871b13a45228a47054a10a41c6451782ea06041c545158c86171c3fa89e512bd141e33b86a10cf913d62a485d889d7206c434831689d3168467084e909d62f84076855d01ea0c6c657825110f2327c02444d986361362274c79309d62f84076855d044219dc45384e9147113ae33b881487631e441d842138aea084a26cc25109b221e2274c7711479138e43c82508427084c12844d9995e1ce226ac0ed0ab912666578cab064504b651c8cb5094e04b2222c00b0aea327c656431b801632bc2ba42f794662f8408b81e6832f0bdc0cb42538c1e221a08ec72b01aa0c6a00cc019023a1264222423b8476094c35144d39466017443944cd8d2a191419983de80eb0be403a418b8b5e062a260c4d515ba1312251c825148d05ce0b98a3888f728e437b87b50b9511de3ce8a4288eb0be45234267836a18dc13344658a4e2912231c8311afe1552227ca4503120f2a196ca4305060cb221aca331246016a208c47b0d2d0d9e3f8851506cd102e522816f04990f8e518854906c10f760aa865911f10ebe4b388c8871f1b6c1f1413183a604c451b430388ba05fc17342cd813602644df84f70c4d086e36f8791043509f61d780cb05fa0e02120c0a70e4906de51b879f081506be6bf8a3d0786161442c87508223113c0d7410d947212841ee4069815e28e411f81d10482024425283b304fa01a402281b7022201540864295903a167211bc28b0521088663384bb0419084e0248878842316ec14a4161846e088201dc09d09f6) (ReplayFast.packedGroup 6 0x28f407c8a41121a13fc4df823b0a3e065211dc9bf09fe28e43c982950a0d047e51e8a45077602243c983d51481040e32187930ba60b6c1a185430566184c0ca894b0e59022651983b31472243435f85cf08ba0be45218793007a12140c5834505c20acc1998433086e17d427f80dd1086010c13b85c90626024c1af8363047602243dc8103023e1e1a1ddc6bf0f260eec35c84c487770be437243b188c637121d6cc6f0051046608c847881c30294070439d8cbe15320e6ca41121a03740dc87f1039a0a1a06ec0dd0f450e5e4df8393921a174429b87eb11f901b6522890d08ba0b841a28333056601b42fa87b0871f159c2e4438d826e19c213cc279094e14621c5c6b30df909e642f8278870f21d416343738d120fac2ea436785561ada13cccb7197e0d9c13c404d84ea12140264335870e0a74460407d873201f419a42dd918e0b720fbcd7303ed0da642f83ba81b7036c06a869083ef0a3c0fb4367993e216a152c2a5070e0eb21b2c3ef1489046e321811a816f02dc2e94359948e127c296433d84ea121419e433584ea121419a435586a2053e6338bdf14622f243068741029d0d4e36a849c867f291c0c48a41067e0be438d42dd91621c6416e433f94720d2c51b4337947616bc2474313867a1dac19b8a310102246c3c9850482e329140b88616862328f422a8310861b124c23f853085af04b465080488573291422e854a84ff35cc13f4015807a005214ac533146d0a0e35081b909fa1042138c4b71481042e1f5810a84d31e440f142638aca021a12dc1db0e7503860708a30845b35d4236422b9caa26cc72b40d381a628f20fac1f50579087e14484a9076619b210bc0910cdd07de16e81f59afe361a0f7c05f03a2291a0d8ca3300b209c20d2c45f085d05fe36f8791042d059601c833f0369057e0e8805e829f217c25d41498c8a190c520848503ed046e4df8520821f291422b874b0e9205bc28f840b05b60ccc486815b108a212c27d86a68167290c28d80b307f9042645e8a42819b08ac43b882d0fb2095a047cc9f146e12bc13584a7196e216a03dc15f026e06e42e3885680ef29043f8875e80cf28cc5ef860d0e8100a643b81bd01d9009e14186f0804b28f40f986808027004c51e4017948a115c0bf401580ba1b0a009c12b146e00940338017004e28e45238093002600542b5893f004a074c2e981bb148a24f43f182ab051628ec3ba802880cf009c00b8a39148e024c00980150ad6174c0dd8a45127a0c0c32189bf14760a2c155828305fe1adc14a8262805328ec32187910bb61314397840c804b251c4a581d3004e005c51c8a470126004c00a856b0ba606ec522893f127a00a415982ab053e0a2c09c8a37147613dc480890b13b61d843c887750bb6211c50684c5004a19f2014c027002e28e45238093002600542b585d3148a115449e854b00520fac5238027002e28e40498013002a15ac2e981bb148a11541a1806705ce14b41f984950a96251c4a5856512fe24fc4bb828b0c0209a41b4821f037200e427b884710a208b2014ca37060628ea012c1a502ca294a00bc013148e24fc49e8017048608fc51d877505f2042451b4017821e004c1d98a470942005c0138093019a023c52380270126043c0668013002e12845228455127e24f40e981d103ae171451b8a3b028a1254217807b0c861e443ba84c5004a016418382fb080a09dc1ed818c804b0ecc04980770f720094014816305720bea047c0bb061a07bc0fa830b00b2023c0148144821f043c0138895002e15ac39b87350aca174c08d877109a628c428885b3148e0f3c0e8831282370a2400983b3148a11544be897f12ee0dd433c803d0d960b5c350885104b5043e52380270126004c00a410d893e0a2443840cd83aa043200bc01706ca28ec01380130bda17c45228455148e25fc4bd893f12ee24f424a86c3021e0524307856906b207c200bca4506ca28ec009802712fe25ec49e82ab05620ecc1448a47093e024c17c835303420e2c08d4015893e0ecc1448352802728cc0098365127a24fc3718a3b0f6e05a451b4013946600541b28a3b013224f42ef8977127e28f4013893d0dc6005c1448a47093e20744bf8365147629140668013037625ec448849711ce053c216803708020f1c09585bb146e28ec51c8ad30dee14ac262887f0e2e1c4c1c940159466009c0d88015071625dc4bf802714660d9451d897d127e28f40d880150376026449e86e30126291c4bd8b07093e0c1c18685bd06aa28dc0e98a3915a60dcc29585df1472207451d8497090e21fc505815b06cd0e2e0dd8a470ada28e42dd86dc83630d9451d8a45019a06ec0d88099127a28dc181854b055628f21b2ca45148e25dc1b280270ace28e404b43658ba606ec066849f06ca291c17c43658dca128c51c8365055628f21b2c601092a1662181c9bf06050a5613b818c843f156c05b841a819b115451e4027946e009c51c8a3d052a291c4bf897b0e2a090c066834b043b29140ba854b05c20ac4155819d05160874019821e819b009c51c834b147a0a545228a470716291c522897f004e25ec38a82430c8628e451e8295030e062417387bf1466033403d8833021605dc13b836487170d0c15882ab051604aa1b2c3eb031903365238a45055607cc14580cd037e086c35d84f70ba50c4614483b30621)) (q (ReplayFast.packedGroup 6 0x2e005857882df08f42ba41699d0e11a20aece870391056e743820482a7020426540dd890a03720a7c38d146d05363c8850680db0274036407380e6290208cc119147104c617c830c813302641814125898228ea089c355146503e60a78a32804f009c52140f38536065a06ac2dd1479029e0f3887680f30d1c40740738fe626d4268406d814a01ca004c0091489003e51c86f7073900260048a47001e28f415c85c5094a0c02007c017001e13ac1c88775148e00240b78a390c42223c3b1888d0dee1ecc4fb8a330bbe06d42b28451096628f40dc80790fe2131438b8713006e185c0c6400f947a01b400b80a71472291c0048a3d0b5e003c21a80790695029e51c8a3d146600245238079069502266ca80a71042207c07c407985ca235415585fe801f003c52340098f22190c00b8089147a1aec0f1867709fa1a6c36c86ab0dae1ad435780090f22190c166839109d6203c0794009948e19dc5228009148601e45198097066d00265228791017a005c51c86f7069600241d381850a9a197c0ad804306ca0a5c06a40f38eea179203cca43065a054c22e807911ce06ca044ca450f22190c16689bf002e2b7450686bb0cee0e2c27e869b0db21aac36b86af147a02241c884eb036a203c0b481bf0ec6173c0798a4508ba06cc0a68226811302f400b8a4300da28e437b834b0112153414b815b0086035432f40f39466248c26440d58fe22404333406d948e290c36e860f01a9003e036800e81b704943484057947232d4253805680c713e40ae4017947a291c00b80db0256076c24f82f900c629140c0814480f7174c03d40db8226005c52382f90dca28e42e680f301b629140c08a3d026211840ec81db06ed04c652189bf0c861e4409b86c7031a1fc41414113802e291c0898461040e28f400b8a4508ba0872089ca4301e6005c52382f90dca28e406d89bf0b9a190c3c8840d026e06343f8804309fa141a087c333085903e62e3820280f718e403d40f3948a005c52385b703b2076c0c083771479038621b848b0736044a06dc017148a290452381810b6e07640ed83771479032615b85a10325005e0648a4705f2036c07987910262036c070801681b728e41a540c981f216bc5238a43021e0be406484a50f22036c098410f8192291c252802481f3032400b8771147903863b88a3c81b729044df86430f22074c37f870107e200e41f5818d0fd6203c2ed85d709ee1acc34e40c9869628e205fc27705f502f650580bc804b291c17c8478802f03845218a47093e03e45068a0b002e291c07080251489005e5198017017e074c18040bf9486291c5188a3d01920be405f8a3906b229041f580db021e06da00bca451486291c1b280170306240c1838a3903d6068207cca310f2605f40708a4301f228c42d08793097d05f60e08a3281f3074c37b84b081c328f45188a4705f20d2c51c84a50b4213fc23c8a410722058c07c84b481b728c41b089bf0a860e4a069ca310b26028c07040c587560a743f640b18f8608ac529403f88f60f0200ecccd007e332a00dc01d0036034a053c09d013e0f02037c0a5014e0f02007ca45018a003c0eb806f030628f447389bf0c8607541738405065a094c0c68277091101be00780c5147a07540eb8376801f003c5228a3d08ba28e448180c50686291451c82ab05620a2c1a540299472129c65a885f197e0c9c64f885a801f28c400787711479003e0cf80db001e290c51c89f70d7a1b0444688a30fc9003e0be8d6b018a2f845e58a3104520bdc0148241025a082c0378dbd147a29140b78a33001e07dc11e857505920a341b880db0c2e38cc7328dd105f20b642c58ddb016237b46fa87c905823a1c44c419f8f22190c4df838a80df28f4522806e831735ac457846d058d036e51e8a45146228cc17280c50fc60aac14580da82fb291451e8a39053e17fc1a540bd921602f208fc55f0a7e073a08dc2410752082a08cc74b0525040e3e48e870aa1009651e8a43021a05ec01240d5865a16ea062ca45018a129418040c58206031404e80a101aa1e444df850682071e444df864307150316062816f05f228f45218643137e1e4451c86f70c2e133c06ec3eb031a1b1c09b86a681b728e41a540c585f202ea058c2ad016100ae197802a80db28f403685a10d7e291406d86f70b9e0de4155860f0112031424f817b05f205141df81bf14820e5c06e849f094503762768a0b141a0d6408783eb036d036e51c8a3d00da128452280c505120b7a062c2f900da127c35f87930b42291446580890b9e0de4126890d05660ccc06e80c50d7e01b42d082f9093e232c3c980970d721312062ca39077e2904009837306b1018e031817c811329142e7836480db28f40368a4500dd01b6523806d05f21732036c5a1148a1afc2e78a3d05f2290c3c983bb011211ec0368a4101b62c1c081890d05f2290c23d806d148200dc35f845d018a03e415c82b301ba0aac3078a390f260a2c2518461095a1b1c43f81cd0fe206fc0cf855309ca0dda081c6b90989036e51e8a450d7e173c01b83bb147a291404486bf1486173c17c847b00da14345218287147229042e385d5008606e457186510d660712062ca4108f628e43c9811b09fe26fc32180c501b6171c08184dd050e1fac021838f0ba101b652186bf031604640364089947a047c52283bb0112) (ReplayFast.packedGroup 6 0x327c1028a3703a203d4096857f0226015c14683710b1632d465f8a31146616540ba81d903b607cc1e58e651482062c51c84a70572073c1938d7303ee07146eb8dc5105612e4671839102c5062e02d81d903b607cc3f18a42817f06ec05f844280cb01940f9417d9ba20b6432e406580ca1bca0b0c44907ea056209dc2350309041e4df87eb0879016e52385b700b503e60f18a44814f03e451c4089832a029a02dca3700b60224520812b14862b741c8816281f3186433b88b681a7034c28040a789de13c40dc405b8b6e016c51b8a3106ae290202dca4500b628ec0ba857b147a28ec0ba82e10339016e0538a3b0c3228f2027ca431466248c51885950f4a013c02d850f0ba5029e51d82f90dca029a027ca431466248c5188595121a1efc02d89f7100e04ec358886b009d029e0538a370256290c4478a32814f029c17c86e51475029e16c8a41146e04ac52183951c8a39940838df51ba238cc6718d6b179208a451c8cb5094e05f416280f919c635ac51b8a39094e2f241148cb502fa0b1416c8a41146204ac52183951c8a39940838df51ba238cc519860d17be029c12081b310f20a340b088831ae60a3c0fa8103146e338c518812b17be2f24519860d014e08a412081b310f2290c6b581f71b7a02aa07ccc6702f603e403382410366220c43c8d73051a0a3c0fa8103031612e464f81a082c3327c6544107820e39946718d6b179208a45228a371462290464f8205058a03d40d8832310f20a3416c830501763744519860d17be28e465a8883094e35cc14781f50b16058451e8655147505861578161097236f4457818b1b8a375c0e241f9947215943a5808683d727dc32c87b303f107167198215148106ce64f80488113022451e41b1979232a4089885502f502260448a37122228ec0d98089146e0f4c519823f1462182c2cb81b1148a0ca42a0416589fe05940e28508836706cc52087da836728e40448a310105058651b8a310c161fd448b88ef0c25022604482f9094a14ba065c161146102260448a4105f211c2044ca31146e29140f5808914660d5c51d81750af606741704089848a28c406585951afe28e43df8a3705e632d45e48229094e05f46b581eb19c60b145228a3b1bea36f41ab817511c238cc12382b3103a206c1e58e650df2290c72285fd0b960e546e882f9052e05ec12082d710f20a3440b83710366365403783c10112208440f80431472291c328852b13f2103c4b1847909a2190452042479462032c0f58a3b146e0d5c4708e33121a16546bf82f30c1a32d45e482291472129c0be8d6b19c60b146fa8dbd05f223d434c8dd10176290c72283951cca091c518879e848f17e42e382470176391451c87bf196a08a4253817d19c60b146de824d0be600b4297424d97be029c12082d710f20a3440b837103660f04060424782f6090416b8879051a205c1b881b307820302122ca4105f211c20f5ca39146e1bdc51885a10f26064a065c1070195013e5188607009d058627d84f10bf610ea06bc4ff0f3e28e43d28495120e097c28488350072065402182630371032e51c8a45055a0bf451b8a31103229041ab80cb146e28c452282fd103228e42d4859505e605d41228a3705fa02ec5218a390f7e20645208a31127e14bc01685670072174c20140cb946604140ba80cb04fa04440b081eb071218241f8847f14a2116c06b410594761ecc08242458176290c2978461006e12b43fb85d4847b1f541a1423b9462150c1be42358aae0f32113c2d91141085632e82d104290786368863f0cee078210ec6d10d49044e5188a330c1a2f7c5e48ca9014e044a10ac2c100b9081e0b3851283d70e940f541b39b7a0b640d9420581ea05ba0a3ca390f7e290c32c83750a1a051a101c4cd0d3507ae1c1838083cf0ee41de851a83c7177430b41c589fe19e40e241dd9462166c18a41cd98ce07320e7cbc9039e28c2033cbc900ce28c202eca431c8a01720e7ca3317be183415741cd98a612ec18741c9830e0d0a0e2c67502c9070617a82a48343216c25d4181870a0bba0bdc22904410256133812c808f0ba402340098012291451d8181147a05ec04a80ab0c1e11741a282ab051616da04ac009147629140c08a3d039205ec10a8235048e04a46fa8dbd012a070467181c51ad639940d08d7f05f211c452083950176391471982d9196a28e4253817d058a1eb40988c9f0906077407a8585025a0dc443c88171162040c4478dd0839328f40048a3b03b2076c11341c58012291451d8a3d053e17fa0dec53f046505ee0de8a43001228ec522860101760c2c51e817b03e506f60048a3b03b607645218a450302051451e4075878a01d204ac20909aa314c04a8bde819b06f406641c194760744324405d8fce0e5402e41a1947a00245198a3b048a02bc52283290302192c22e81db034503fe06a865c81b703fc06d405d8b4e0682004c05d148e002452082f90e35017602e80091482005c4478177148506fe2f68bde80bb28f43b88a4705f228e4519805d048a0d2a02ec017146628f402e8009148211e451983b3069e1ee20dec1bd041903b60ad82b4814f03b40de80a68367162c45882f10cba169c3e486308207162c32e82f1020506860b48e5d056a0b8c0ad41859c7206120cfc2cb0b55065e3c085aa830b1e0472741839bb6163a0bec23d0af1))) (q (q (ReplayFast.packedGroup 6 0x190c02e80f30516096c068842b1bea136c00c85c7006a01c627c836a80b7291401081d903b60c7c0e982a300e2115412d805b0861014e2308301002228c417c8a370c860d2c3cf8a4500ba00841fc80810a8628f414f8471008a24f42e980f30ce618ac39182230856166446e873a808b38cc0088a370696127c518879f0c860fe40418dbd1ba20b642538bc90452327c07a817b0092007465a86290a32081416481af055200846bf85491c8a01741ca8a45008a07046fa816b0cba03542578ce309fe26fc143814c808b004451b834b093e12b451e8021148a0a7c722801d00ba196400c8df5018a033c079873b00a61d0c4ce80450fc9019e0108a310ce60f5c394401d80220be451b86e50695006601082eb146e28c4719808305b236f402e839509762f241148c9f01ea05ec0248c67040a374451980670b2a0da413c8d7f05921614154816b0cba03540478ce3121a26fc065828701a5004651c84a5003a2f241148c9f01ea05ec02480f119c221e41098a3b0cee28c451b8a39094a1e7c6e8805d00420e5417c82d9004a38cc51e80fd03a6075408a813d14662f846de8011043e0cd47228df500320a6415482f10b4e048415a815b02c61f9c3e4865d1afe035207eca39094a0c0200eca41004900665e4817b04e6007400c40f194720be4372404580ba267c5188a330b2a1efc3fb83e9037203c42868925075e03f437085e900890336066824882cf059c124416d9ba20b6451e82eb0221057649084de80332f240bd8cb7147228c431484af04d607ec00c82ae81db08b41d840e78612039a037cd7f104d006e00d806f03f900ce0b1815d01d900be019802e82130b64084416b8f920b4c2d38121056a1f9c0b1815a82d30be41ac40cd845203340bd416786a213541d641659cbe23fa0aece5d02b9058e72e88fe826335d414741219cca05a2089c2bd03050446472858a821f0af42c5410d91ca1632084c2bd0b19040e23182c681f3118c6e3405b80b628da06bc6f703d500de01b8a3681971e5c0f040bf8392291204dc131148d026604d809880bb00845218a47148a02fc51c86dd03aa075c18f80c7146228dc02e8356818f2914520850b067e221a02ec0bf1472291c5218a450dba00840ea81d7063e0a8c02e40bf948e00845228a43147a0a7c51b834b089e022624f82f90546128a031ca43147a043400884550ab20c4202eca4508821774213405b9482190c518879f00420ccc2fb819900c60daa02bca310f3e13fc486823a8043008451e404f993e0b3a01dc0ab1b7900de2a481e88043008451b8911148e00dc02d8a3b146e0084518879f03a604f452081d903b6182c0ee859f148a07cc0b2813f031200ea01bca37146200842a78361146e008451d8619006e290c055403b85f20a2c140856e806f28ec02d8a4703b60764018ca4502ea0512010ca45004228ec018803b006e291c51884ff146e1e4c02d890d07c608ec1a58677147217140ea888703760cfc09f883506d900ee01880211476290401bca3109fe28dc3c9890d020e08ec2e8403180620084523805b006e075c01d871b05fe03e201dc02100b6291c0188037146228ec2d08a370b8a1f8c5218a410722058a01bca3b1462168451b879300b6074c25f8a0d1416243451c8621119e1ecc3d2867b0d0a1a0c2ef86170f4e00e4520831701961fac52184550cfe043c14a837b09e606e448e884f07ba003a018c02119c235ac5e48229146e28ec00b817b048205bc1628a4705f20b646e88e6514621e4c6de805b121a16840d98879051a0dc42c5803105f21c6c0534031948238cc01882b3055a0ac415585c5019637d411c8a3905e207dc467829502fa19ec38f87c902060174723835900260b841f58670806328dc0108a3b146216843f18a4314820e440b14021948e28dc02d81d3146207440ed81d9147207cc010803109fe1e7c01b8a41090a013c22a803b08c9013e52189f70cb207e448687a501ae117c0278333027e0f5c19f873b05ce09b414283e704061b54059404f86d6079c31e86370d4206e401c86950c3a18ac0b6820680770bfc35b4037946e0d5c51840318c32291c02d81d103b2076c0f98021148228dc5188a390f4a24340ba81d3006e0f2c15c81a3084e290c22f84eb13ee19643f281f904aa00ec02d8a3703a228e452189f7148219643f284eb006228c43d281bb00b21e3406381b503360e4410c88a30f9d00ee173845904ee110c1cf81b50212278432b84fb007621043e087af10a60e8a018ca3714721f8c0274021948e016c0ec81db03e6074451c8a371462243417c8057090a1f4c345873b0376186427f879f027e08ec1ab836b0c8a18f431b8039036a210c0ca808902da059c13b818f0b2e0f84519802107660164018842107b205ac1da8a4280af28c451b8a4106ae015c0ba8a4700b607640ed81f3079604447328a4103160b646e88d6b179208a464f8205146e074407a812d0afe28e42538cb51b7a28c409882b90346109c0bd845b087e082c6548121051a32fc1b8858b033a291c02d8a3703a207640ed81f302ea28c45208037017e062c51c83dd05f224340e9859505e61efc08985d30a860dba0cecbe1055e0c9c6b981f7038a375c6e2882b0972338c2d0839102c5044e52085cb0b8e00dc2a3823c80af0b646e88dbd1ad62f241148a4700b6) (ReplayFast.packedGroup 6 0x1c6e8803d1bea196405980771c8a01ac5e5890d020e008c46f827b0189008e0048a4705f202cc51c8d7f0cb20e543df82d91c6626fc3218c67004628e451e87bf148e26fc321810b002604ac373851d03a6076c0ec89690b96020c0a240239c8a02d406180950efa0d4c3d081b90d1a097401185d312e607c2061cd6b102e319c51c84a7196a002c1e088b10cba05ac0888585059209440968ce3019a1df40618bca80d70b641e08a39001235fc6b58c67094e32d400580cd02f60b5c2bf858505520e54719816b0cba22c440b8519193e18a2017ca43021604ac0b481d303b60764241802f14721efc4df86430e96046437481370466194c0d58791035214fc50781b514261fac22384d1034e12aa017c0cf0196243c4868a3d0057291c5228a43025607640ed8169093e0be447c846f005e11541448065028a113c035846503fe20cc132802a819f290c5228101147a23e4237803100d602140b0815681971b9c521849f148a06e427e8a3d07ba115403284950f4103162e9819080ef26fc321810b002601dc2ea851d0d4214344b486c4812b338c43c8c9f012902ce51c87bf0c86172c05986f9127a0d1a061c4ff0f4100fe16c8c671472129c65a800b06a2059c16b857f007e327c31440b5947235fc1ca8c67094e32d400584bb1ad6314c1ab820917960884066825705ae1b3413c857f102e00fa041c67b028500fe14682a91472129c0b5804b0cba12bc458803f19c501560038a470012291401e89bf0c86279448287f5015613440398a3300aa0b0c373861f0372070c03d40559486127c52282b304c228f402c805514da11bc22a8289083202fc1ad407b948628f423782890766106420b82ed0a6901ce48289bf0fea04e432189e509a202ac5238a390f7e0e8403d881b007218ac37c8a3d0ca611bc08c80730dda1a8427e850d045e196c273407b947226fc4f28643120a291c373861f0372010c03d83dd147901ee51c85610f7e0fec17c4007816a001c522803d00a202d2003ca33022e2f8464f803d0302374400484bb1bea03146b58c671472129c65a800b193e099c096857f06a218a428c828d137e190c25d8df513ca24143fa808302722f2c157832704fe0b6400386191479001e64f81811ba2314c167822d0206044c32e87c905a602e40038ce310221d9c3be80c300f503166de82d902ee39140198619147900ce6b58c671472129c65a800b04ce04b42bf83510c52146414682a918a60d5c4598bcb00520b3c0fb80ed0cba375c3e4873f05a6067c43d80328173374407c8dd70e7e067c09082b502b6058c43d8e4502ed02d6521817680a328e43df80f7148e28f42db853b0fa6076c0ec825b005a07cc2b383b50ba6014201ec03d148207ba00dc3870036040a01ec03d148902ce3fb85cb095a22fa049c7d3076d01460bb8a47147200240708485004a0be404d87d3076e12b440580b90562051c308808e80970a34025403d9482291c24280e114720144482800902ee009417c809b0b6e290c256880b03b6076432c8a3d0fa607cc345825b016a0ed4308813f011e1efc2958375007a143427080430a06079a00cc10f070e0062047c49b14660ecc02c875302821f34049802c80a32914520805102be291a028ca3d1ad637d40284075948e06240c382e706ce0eda028c00914820384523809b0a7628e41ee849b0b6e1f4c14581d9016a096c0ed81f30c2202046e88c67094e32d40058c9f04ce04b42bf817714860ed402884ad1c8a121417c858705b236f471a861905c2314c25d8209041a046c14682a900ea05ac0be81f704b200a412587b311660dd40df8be080eb121472a8e57084601d2040c4ad069e0d240b98a3300b21d6a038c189030e104a033c35118ce314c25d88b30d99016e6338c53116612ec51c84a7196a12e464f885a801300245234053916205f2022c13b02c500765238a370022291402e80211462011421c848504ea077c0298a3d053e19640d2877f0c8e0b841eb8189030e1e7c0a482e7083a161c1db8887050a07e43f2801c80a701140af8a3880970aa40fb8018806f03b41168036806b35fc01a4049933e0302022ca31146e008451e8a410efe0d5a01ac0e3006900de113810902d500d608487ef044e05aa008c011148d005e39f8016803b02cc1f34017830a058a008ca45002228dc00b8a3b004228f414f85fe803319740b54011946e2914010801106960064520801d03b6076418f8a3d01ce096c285401d803200745208ab508e100760108a450032290451b8011069628f414f850b0312061c183852e803328dc008834b00ba19642538a310f3e2f241148c9f01ea05ec02482051ba229140108395010636f416c801d196a18a428c82c900a6074c0ed81d9006e0c7c00c84ad093e39140228a3d1afe06bc07982a904b603443a1842b1bea012c4a686731c66073401a404b8c8628c43cf802108ee19cc038404580a60064235849f095a29140108a3700220d2c0ec81db063e28c43cf81d3006e020c17c864300ba19641fc80810a86012c1a085c30516096c0dd87430ba611dc022843900cd00d60b5832701fd006617c801907d614b200cca31146e1e7c00880530c860d2c02e802107f2150c51e80190ba603cc3314019947a009451b8011069628c4029805b1c8a291401081d903b60c7c3cf81d3006e)) (q (ReplayFast.packedGroup 6 0x291c6b5800b0afe0b646e883950ba603740b48e45003628e432c839509760b646e88025095a327c0198133042236f200dce33015600f200cca431c8e05dc719810b009e04dc11683c10e3e006200bcd6b0012319c51c84a7196a002c62982090976083412482d70afe00a41ab8bcb04ae1b3413c828d148a0b646e880031bea338c257827f008600a41ca800918ce314c10484bb041a092416b83571796095c65a86cd04f235ac51c84a719c612bc13f800b0afe0a3416c8dd1000637d464f81cd097208b400d810902fa1f2416980171ad6338c0048c6718a6082425d820d04920b5c01483571796095c65a86cd04f228e425384af04fe327c0e684b9045a006c0be800b0afe0a340848df50f920b4c1ca8a4505b202e40178050802f38cc05581971b7a048407680170395010e5218e4702ee38cc64f81cd097208b400d810902fa0bc43e4816b0fce1a3c2dc81210396056c0b286870e7e375c07680f91b7a01cc01740179bae005c0ad4029948e0be46b5800918ce28e42538cb50016314c10484bb041a092416b857f05b237440018df5148238d4242802508e205dc40584ad0236290c722828d0cb201ec3c886770f6609a4228819301f604cc3a785a114662f8406483c100fe2f2c08b80290812013c13f804280f735ac0048c671472129c65a800b18a6082425d820d04920b5c2bf8a47148a0be4520847102360a340bb8e45193e11f401280e11c6a338c12c827f00f628e40bb8a430cb239145238a4505f211c40ed81d9004a12b4242880b05b237443fb87bf147a35fc2f3809303e6038c1e08189076a00641ba850d03c901ee5198be11166216c25c822d003604240be816b080e28f404980af011d01ae52381d106fd00b60168a4480b7290c722839502d5010e1168018807b36f4025403786a2338c04040358372010c0de4003800e000c368803d147221ac5228a47013e028c06086ed08de28f2016c455034500ae3d3811f01d5000e0018007948e07441bf4003805638cc0038a45007a000c0528a43005a28e43df8a47148a1d2c2b282f907f60f7451e402d94662f840958009007a168c0e981f9035635ac6338a39094e32d4005816706a20b5c2bf8a4709aa046c1468c9f148a290c723806b1b7a1d2c0e1809d0c8637d4085889f112604dc29281b70f2206a43cd81351796338c12c82af04fe07dc25c80371cae02c4480807b038d000e0158a470012319c51c84a7196a002c522803d137e190c6b58df50782000c5198be1015e0d440b382d70afe00b405084fd0daa053467180c304b221e414c805b1ad609fc36a84fd1c66291c4df8643072a02ac51e8dbd010607dc722803480b7290c0418a3c805b00ac01e8087007a06e43f880070e3e35ac0048c671472129c65a800b00062f840b3835105ae15fc1e0802b1c6626fc3218df5015619644fb825d0ffa06346de80130fca0fac722845f147a35fc2c287ad06a213545238a451ad6076c0ec802d023609640d18ce3102e07dc01b817500b5021e5238a45148626fc321810b010d009e0ec81db148629140a2802704b5029651c8565014a0274447865909d627dc06b8a330f9e07e4057808b03a61be410d834c800700ac0038009147200f444789230ada000a061c9bf0c860a4435d86970cf605fa041ca4508aa076c0ec81a3006219ec34b402d83b607640414003948e29145218a390f7e26fc32182f900e600b4085812b02d2074c0ed81d90906033c065890f119a2344043800309fa143430181231002211c3fd833907ee09dc3f5832b02aa0cec06c81530c55021e0dc87f109a21bb42378a3c8107083c0d14081895e09641488066805700ac003406b93ca24143fa82d480ab0264075402f9466045c5f08ce30f1100ae5228023148605da011c88f146602bc51c8659148e03842db853b05f2026c0ed81d9093628f404981f3031218440404007948e00246338a39094e32d4005803d0c8635ac6fa8dd1000e38cc02a8dbd05b2008c5f084d506a2059c16b857f00d6290c723810b0256074c08d802b0e9604dc2928791035204bc12c8087009606ac1158a0f0956112c50b402b8012291c003806b1486015409581db03b205a424180cf1472129c0118be106a200f40858c67196a059c16b8a3305b236f46e886431bea00bc487890d005628f2017ca4703b6391c7198a45137e35ac37380cb0372090c3d981ad0f5e00bc27e808b0456211406d81a9046101ae0118a3317c2015416c8dbd000e374451c803d0c8637d4004806b0216004c095851d03a625b405a874b0a4a04bc043406b947200241ca8c6702ce0d4416b8e33094e32d46b58e45010600246b58a39196a129c16c8c6702ce0d4416b8395005e1964005857f00d6012c51c874b00120d442538a4705f232d451c83fb193e04bc31484af19c61d9c39840838782020a05ace331bea35ac6338a39094e32d4005816706a20b5c2bf8a4709aa046c14682a905e2190c4df825d072a0f042ea84fd029a09640fb865d0f92065c09082b502b6058c0c2873f1bae1fbc6bf80e28107319c005857f06a20b646bf8585055205ac32e88b1102e146464f862880d732d428c8c9f0c5100be633800b0afe291412187b30116338c0338879095e012a011c007148e002451c803d137e190c07b87bf005e28e400487bf01ee291c02a82f91b7a) (q (ReplayFast.packedGroup 6 0x4402e890d083e00aa003c00b0012001a005c01d1475002656e8a310f2600240108a47148a0a7c5208003014d001e00e8a310f26004402e8007001e1a14486800a801f28c402e8add0f26004448684b30015001e0048021148a11043f0800714621e4c10e4007948a291c00480211462233c51c805d0b8e0a7c1f284410372109c0bc82e7080a00240108a47148a28e400381490035002e27d823b00150036008805d00ae0152004c01d069628c40108a45053e291c51c8357000729140108a410872142c13a848507be01840634001800228e4001834a8003291400082f9094a232a000c003000228cc51d87b70b5e17ba003c61702f2001a000c0031476000433b4005857628ea000c2f9094a00140018001001a28f417c8091094a0b941d98008801b28ec3c8812503a61c0402f83f11482026432185d300f1000603182f9012212940008a3d07660b94004400b872203aa000c091094a000c51d8677000a1e4409287010dfe074c02f82f914820fc425a85c1013228f402a8503036a0ecc52188f900020a2410b814b02a20d7418e832501c9001651e84a501220ecc00282f9001318b42de848905020c843e8400782e2221a002c003147601640568466800728f40018a450251000e0018a45000a003451e4005948e00140e882f9094a14ba002c003000e00240078a43111e002c51c86f7094e32d451e801905d61edc0028df518ce19dc3c88d7f0b0a007c522829f148e004c00a845f002d007e5ef8167025a12ec7198a4318ce1dfc6298067193e22cc28c885b064e231c0b6805b02fa00ec06a401980162902007ca33148e004c0078007000600645198a47148a052404b8a390dee02bc1cc82a3011205a4095809b02161194020848304020a8422684530ea603a200cc00f148a291c00182a70111003e007801880371fc41384019948e074417c8018801f003c0018a3d1466001c51c8a43111a27dc32c8a45053e291c4518013001629043f2845f002f03cc232400f948e0be400781d10031003e0038003146628f43bf8791001219dc25d8c531486002c5208e33148a2f841a88c6702ce06cc16c8dd1053e00146fa8a39196a129c37b87b300ce14646bf81af002a117c00b8dbd0552016c1ab817d1796035400783268033129429740158012290452380490cb229140a482f9053e0dd433480150afa03cc038828b05c210ac0f68461049e053c20a8035016d002e52382f9148a11c4107800a802f190c3c8867713ca1ecc0368049002e1fcc1e8401783721a8408e4007800e2912009c1db0119003e5198be1022e1202006c29f148e113c044400b948e16dc456850a800f001c52381d106fd001e0058a3d001e000c51e829f1472002c21c8275000e011c5218659034a0034285400f80060a7c523800f089e0222007ca411c66338c00182eb1472129c65a8009097637d4633877f18a60d5c1048bcb0442033412b82d706361b3443c84af053236f416c8c9f039a12e409888b1021a016c450806f0fdd0036523848504ea10e41cc8189030e0b9c03e804d08f20cf422c8069095a22aa005c00b000602ac5218a3d053e1154137844f017e0afc46b8a468017000c51e843908ea0b840c48092800f01d437a400380d6000c00680070016003c0118a44801f28e44fb86f708a219640ae87630f66188452084eb017a0e442ef803901d61dd44538699024e1c5c389890101ae003c3f889b90319002e5218177148e290c005812b03b2076c0188a3c801729045218a47001228e400387b30dee003431080a906ae12d44df8643001605a4085812b09060a840ec81db0402037c067890f0195002e5218a390f661bdc2b2874b0c4a153418c801f02aa009c51e4007948e001c0af800b000e00340118a448017001c0bb8a42800f28f4522800714720034009888f146602bc4fb86591482291c00582e5011605d414882370f9e07640ed82ab005a12f445187e48017338c0048c67001a004c4478be102ce0d4416b88791ad6291c65a8a39094e28cc057803704fe002c162828d022e29041ca8e33000637d46298357097602ac5e588e31b7a08b408180ed0212089c17887c9032e04840e5815b005e0112009ca3d1486025c5228a4308aa291c00482f9093e23e4237816901761fe424181d903b601940ab815907ea00c432380850891003652382f9001a0744252852e801b28e400180130dee1ecc5228017001a1792009ca45002e291c17c81750026290c05d81d903b6051451e401380320e5451c80090cb235ac63384a7196a002c67182c5002e29140ba8a4700360a3411282d91ba237d432180130c3228f2009c0491c6602ac6de82a9005202bc2bd80ef03a6004c0558dbd1c6628e402486591ad6172c6bf80770782205c012401397c200dc0258e450216004c05a851d12da04ca014c0ab1b7a38cc51c8049072a196452382f91ba235ac6fa8a3317be03dc3df80b31afe01dc40b8e45007d0096029805a8037002463380948033005c52086191479005e6b5800918ce28e42538cb50016314c10484bb041a092416b857f05b237440018df500520d5c3218bcb04ae1b3413c828d002e1e4433b87b30dee09a404c819301f60cc42da8a3317c2045c240832704fe006425d8c6718a608241068cb506ae2f2c12b86cd1472129c240832704920b5c13c89bf0c86) (ReplayFast.packedGroup 2 0xa47146e000451e8003003a28ea001c003004228c4003801d020a291414f8a39000a074c22083e5084e05e42a04003803a291c51885a10f26001c33b88a714720084522829f000a1bfc0068002800f001c00e8a3a800f001c02e8add00120e4451887930a92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400080060000000a000000000000400000400a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400080060000000a000000000000400000400a000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400080060000000a000000000000400000400a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 98, 122, 173, 175, 205, 206, 219, 234, 242] 0x40400080060000000a000000000000400000400a000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
