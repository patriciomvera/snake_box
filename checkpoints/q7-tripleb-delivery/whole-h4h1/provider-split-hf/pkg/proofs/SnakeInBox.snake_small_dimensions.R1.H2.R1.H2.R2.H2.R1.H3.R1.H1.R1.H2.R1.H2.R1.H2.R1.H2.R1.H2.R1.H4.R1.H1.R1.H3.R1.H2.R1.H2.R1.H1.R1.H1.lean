import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb215c2a853)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11518f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124818)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x122814)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12589a)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32462845)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3384f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc2d7e23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10e18d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11d88a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd55a3246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 10 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102a03) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12681c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c62ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5702e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043c871) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4d62234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11f80e)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12781e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbbd702de)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635469853)) (.fork (leaf 0xf61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x105159) (leaf 0xc357f2fc)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x17e2844f88f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718c5)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbfd782ee)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11018f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346)) (leaf 0x1171b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb8569236)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x122894)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc157b2f4)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c678c7)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4561234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4d82302)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba56d236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x10f18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbf57723a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb6565234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10d18f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb956b236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a29451825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668cb)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11d80a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12789e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xee19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc3d802fe)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x102169) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc05792f0)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11318f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f641404275846209d2142c88b110221b2141c6370c7e19a2140c6e701b509d64188a6281b7294c38680db0e1509c61d98a5c84cf25142d6824084bb18742f2425b8a1a13ca12cc9e11359095e73d84471cf90956762851d1d8d094e52d886b162a21a2094ced502523b5a128cac9072109061208a50849f29442d68238849b1da43b380fc84672344119424b94a218ec32386688483198c5788664847329443fb86210cc508de5178a70846b1d943b180fc813b1f64310864e8033006404e4233919e03f2117c38914c1088e45188a514e108361068a5a84370e34530421988162ac420640eb81d6297a10ac437156a10e2109ca5d04222acc15d4211857e2972089c1130d62298a103ca530fb21b9c103420f89e22992106c85504172074435420794a616444e3870a80db298c203840f00da110c080420594ae28c43c2420386a20d340804201914e228408241ff87be13e20f2c90903c907f617f830101f503ae07588e303cb243408241d99186231c07e41d785fa0bec07d41d5913a2972075ca5f11be03ac47141d3858a0b2c08041d19dee3c1a0a8c1511a8d073e0a88d44839b05446a141cb82a235020e4c1511a7d04b60968c58838f04b462b41c3825a31520e0c12d18a506fe0968c50827704ec62541bd827631220ddc13b188d06e609d8c44836f04ec621413f827e30b20dac13f185506be09f8c28834b04fc6134199827e30920cbc1531795064e0a98bc88323054c5e3418582a62f120c1c0ad175105360a68b98830305345cb414f829e2e2a0b2c14f171105065bd816502822db20bec16516d105ee525883482f3293c35f4173949e16da04cca4d013105c61d08a6082df08bc4198a6282db0bdc07d416794ba12a40b0c247056d054669d80011a79052e4aa895701f9051e5d08ba3011f17e40478a5e8287183452b413f9842047c611413b987e310408ec11d0d7a295a08ec11d14a904e66178a9b186104b66268123189d02be3148a588017002c6038bf48017059c0578153179a05145df8151175e05345cf813b027204fc0a18147025a002c7828f03165d002e0058b3c825b04b45a54147828e2d520a1c14316c504fe09f8b72827304e45c1413b82962e42057c153028a02b40a6814f17c22f8c5e88bcb17762ef45d98bab17322e2c0b0814102762dac5b68b6716b602bc5ac416196f62ddc0b0416797ca2fca0b2c16516ae04545ac416582762d6a0b0c65f14a1054e5e08121178505160568151175902b60a98161028a050409d8b7d16fe2ddc5b58b6d16ce2d6c0568b5882c3053c5c64153829a2e6a0a8c151029e052c5c74151829a2e720a7cb8500062e1a0a6cb93022e2e520a5c139028a2e0209cc13f02722dc209fc143027e2d820a1c14702862d4a0a3c14702963c0c7808b2c8297002c59d4147825a2d220a2c13902822dba09cc13f02722d7a09fc143027e2d420a1c143028a3c0477f8b2a828b002c59c4143825a2d1a0a0c13902762d7209cc13f02722d3a09fc13f02823bfc77e8b288283002c59b413f825a2d1209dc139169a04ec09f8efb1df22c9209fc00b166504ee0968b40827304e409d8efd1df62c9a09dc00b166904e65a1812d949a2cfa005ca49166100260048adb001504ae0048ad9001504a60048ad70015049e0048ad5001504960048acb0015001e0048aab001500160028a81000d048e0028a7f000d04860028a7d000d000e0028a7b000d00060008a790005047e0008a770005045e0008a75000504560008a73000504165278a4b14d904065268a4914d503f65258a4f14d103ee5248a4d14cd03e60058a47001103de51c800a81eb27ac00540f390a2001a078c84f000d03be426800681db212c00340eb9092001a074c847000d039e422800681cb210c00340e3902a000a070c80d0005037e369800681bb1b4400340db8d9a001a06cc6c9000d035e363800681ab1a5400140d38d1e000a068c68d0005033e3458002819b186c00340cb8c2a001a064c613000d031e3088006818b177400140c38bb6000a060c5d1000d02fe2e78006817b172400340bb8b8a001a05ac5c3000d02ce2bf8002816315f400140af8aee000a056c575000502ae0038571000902a6003856f0009029e003856d00090296003856b0009028e00185670001028600185650001027e00185630001025e001856100010256001855f0001024e001855d000102462a88008811314dc0044087897e0022042c3d50011020e1e8800881030974002407f84b2001203ec24d000901ee10a800080f3083c00040778416000203ac203001101ce096800480e304ac002406f82520012036c127000901ae092800480d3048c002406782420012032c11f0009018e07d800080c302c4002405f815a001202dc0ab00090166054800480af029c0024053814a0012028c0a30009013e04f80048097020c000404981020002023c07f0001011603d8000807b01dc000403b80ea000201cc071000900d6034800480670194002403180c60012017c05f000900b601a8000805700cc000402980620002013c02f000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x302a1a1c343156a0d120adc65115ce195a097c123088a04640c3810b025d05665298159152e056a25cca6509ea2b2427844b18f8e2962253c72d14a9129627a8a64894313dc532449b8f1a295a24ac78b14ad124e3978a5486330c6452f448f80022062093c12713d912160028852890304ac2a74393872629821c8c39114c111f63e48a5888f71f1452c447991ca297a23bc8e114bd05e608e81788133050c04c42178002085a23ac0030bad0496092894888d721cc52d446990e2296a233c89f14b9101e44d8a5c823f101c53140ff823e03fa18dc31b14bd0c7618e8a5e86430c8452f43db824a0f6a18fc31f14bd00de08a803682ff05fc52a425f800a097a207c40f14c510162028a6288131024531440d881a298a232c123025d057e0af8a5288b70564529415582aa294a22cc15b14a505760ae8a528413047c34c4007800e082215cc2b914b90ab61568a5a85570aac52d42a7854e296a229c86914b5113e3858a52889b25f4531444b90d6296a224c12b1481111e4378a5a85830b0452e42b7856e297221cc9ff14c910be0048a44885b27e4532442b8f962962214ca0114c9109e4fe8a64884b27ec532442389de2992210c66914a1107608b85e4882f19b4528440b8cc62942201c66b14a110063e68a5887fb199c52841af8f8e29620c8c7c314b1053e0d78191182a2f946058c0d182e19e45fb8bfb17d2053c5e780af17a106460c88bf485f7380417d8e02860b29643ec830482af055c52943fb99221cdc64943f393622c5c4d443c187822de20c8c19117fd095612a8eca87e309547644147828e2e921d0c3a117690fa64368a5a859b3a9425a8ea6846320b4473417b9b5e0b346d840e599c61e6467240e194be298c11880e101ca05ea1f3ce01121e380a1eccce30f3e33921ebc73b035204140028100857b348415e8d1e87ab36bc4548db087a71e1452b42a98552296a1e8c24708750f3e2d88a50879b27041c343cb94be0b841cd8320871708041c581048793298c115851b080d0f1e485890714e10f1653182270886102a1e1c9fd118a297a102ca570c1608121dfc4ad026a11fa1b3c6e30dd603f215eca590ff62942143c3bf14a20866305866283270a1c532418386ce243c52f4153857a29720a2c6fb0dfa03f209fc4b306d104ee08a858082271bdc37780fc822304440898a528273298c2208218825b296c42b89bf10e502b66d782d91b61002e09c83c3025a04ec0a68c3d027e064c0c1800b015a05140a98c1d183e2f941e28bd1181a18bc5d143c597522ef41e28bd1181a2ecc32d8a50878b2f2c5dc8bc917be2fbc5fa8c028307060c5ec8be517d9064e5f2819317de30140058c1e87870ec4633413998f631e41e18c69027231aa1e1c14d187206f40e381b5876231920a6c1b507860644602814d03262fc21e1cc1b03222ffc5fa4191829a2f945f6414f82822f520a6c14103062f6a0a0c19107860f140a6814f078205021e2c147174d0f0e1d08bb687830f045288b750b622dda1e0ca5d078229445bb85af16e90f0652a8b7700ba2dd21decd2d000e34ba1ddcd67000a35a21dccd75077235d46bb826f14c10ee652d83b91aea298413d8d768773297442d8d7686df294471a828d1c6d0d6e1b7835b14c63a744e98e9a86df296c1b7835b14c63a6c4ea8e9c86df294c74d849f1d390d6e74d83271d39095612a8ec706b63b1212aca6304aa3b1c1b78ec484ab095453243b79dce04ac77441979dde0024778419383062f7c0cb83a1028a2eea0c1c193076e051c0c143b787422ee21d8cc5b14b21bfc62e43af9ab609246ac43a994c60f7403641f599c607d467243a19762050c5d9438f9b5236f46df8daf1b62368c55f8d98871b04140908100871720944394389800209a410f8216870f26c458c89aa870b187c2c285808707232c2f685e48703187430f80fc86ff215c4df89ae86fb297c1bc8b1d11c90de646e8a5e81af295419280d70e590dd616f82db02010bce53289f9163a27fa0b6c2f302d9016e030805b03bd0dce4d58b0313650dbe285836d86b6298a1b5c4f314c90da6123843086bf25344a780fc86b728542878a64818f294433380c706af19cc08243558fba07ec529434f94a604240c3815c8697218c43280fc8677110c222810086732974160828d14a10cde45d88c102090cd652f88e316222392063ca510cce031c331406780ce01cc21b433391be297a197c97714c50cae490892502090ca64df885d13550c9e24d89c914b50c963958a548617298c222810b08190c1e2f6864e80cb0194080430594b21b843b387c485ef29643ec82f684ab3b1476382551432297a17fca590fe21d7c3e442fd8fb21f1217dc91d122e041217bca590db618843fb87c685e3146c18c42ed8f4a29c2173c85d10d50aee15d8a5c85c7325c65642dd95c619b216bca590db61f32069c8e714bd031606280d301f90a2e1ef828a846f28a411b42d5844621b2169ceaf024e3ac2167ce0106a6380a15fc2e509e10ace530838d15860e220a1c14314a10abe6e98de8854b39040928e42854727844da42959da20a52150c82d14c50a161428a5a853b298417a838885370fbc27642998f1e295a14bc3e509dd04a60948eda852b04a476c428d928a0f1c52e428b8a0e13da143c4f7154e13b2076ca5b01da03c4434428194a6)) (q (ReplayFast.packedGroup 6 0x37c14c45f1821e0772093c12714e117be4aa85e28bd7338c3d38ce4865738041958e028bd3043c20640d9892a03641e9400993ba00222f3c9c71355032e06980cb06651796531894b105a26fc06e45e3903a123a25bc4b714a9178613c827301f5101e2d084068bbf352413a8d4a8bbb35240b78d4a8b8f11042e345db9462182c10280d90929176657084688baf296c416812c8bab37e470745d39a9208b46a545d194ba0804082883d08cd173e73185cd9ce63a120c1c1830201172e75284b71d4d172627784ed025213c40da8295038d171e21f8a6e8b8b0fa458684468b87296c1008105104e04b206ec32f01ba11322e0c41715da0ff22dfca5b137e20b405fc44b017e11aa2deca510ce2180421045bb8a1a108a2dcc487077d16de52d859113a2112a2dac6070839147e10f80fa86db147c1b6422d82de08b452f45b393b226dc4d945b18a5614c421645ab93ba10ba2d1c9d9137226ca22dca5308b62a640af459d94be08a41a683208ac308043d085608b3706b40d5827c8b3317fc338866e8b2f161c09d458f86aa11f22c4c81b1072123a2c1c6e50dc203f22c0c3e307c203ea2bfc95907f229922bec94b0a56064a081c103023603fa2bdc6f313c226a22bcc5f30ce2194a2bbc81f091d15d637387ce87170e2c52d457394a6062c02081588793298c087849904560f245668404848b091410b428b85162992085c10b02b915c60c3818b040515be09b81908adb0fdc1fa80fa8ad7294c24c810f02ab055455081568ad3061c0c581008acf1b9c4e383868acb07ec17f445994a601040c58458879b1b9c1e6427f94ca28444a5842484fb09f413f80fa8ac725444a980fc8ac3088c3cd82008abf25442aec83f091d05be0b7882f14b5156e7078e11059e37d46eb8de0874339fc1d045599cba39c22abce5d1cd9072e7288e2d039515567038e188aa70ebc6fb45519bba37da2a7cddd1be115366da8dca830306046cf44eb9b12367a1dccd891b490af615e83b889b333a467f44d599d234121c6c38d19a5134665e8cd2899f32f466c42df85be32b20ccc199191113366378c88898f066464144c598de320a1dec3bb09d638221ddc3af09b237ca1d7c3af09aa377a1d7c1c909a237320e4c1b9077a36da0dcc181077636820c0c3af030206e40e48d50875f0ebc6c54181898606042678d16898713042668d0089830ec42638cea87630e342628cd4871b0e342618cbe871b0b7c2608cae85bf06fc1d88c98837f06640df8c84833306dc0cc8c7085b70b7c45688b705b60e321ebc73903420f5a2a2ca590de21fdc31687c284bb23442f581170eb2181c12e445f928e17021dbca3d106d0e9e51e87ba86b728f43a342d38a8a117a0b2c545074d05060a08bfb02ca0edc60941b7828206dc1ad8bfc84ab0b4c12a44f385a613ca277c4ef09e5152e73c8e8a8a9339dc74545479cf23a222a0ce771d1114e672b8e688a6f395c73345359c4a073a299cdff1c2914be6fe8e148a5b37fc70945299bfa384a292cdd31bd514766d58dc08a2f36b46e045159b56370a289cdad1b8514460e18d9482a3342c0a8450f9a1a0542285cce119ed140665a8cc889fb32dc665400b8016329227bc00b1945050627b814117ad13de5e98bea832f3b7c0cb41c79dba065a0decedf1dc506d676e8ee2829b0534646417d829a322a005c14d0016323a0a7c17d18e5053627b81b5038e06f40a7814d187513de0be8c7689eb05f463a41979dc2065a094ced302510956761825489e73b0412a43f19d7e0fc2278cebd07e10b4e74c82d289df3a5c16943c19d2a0f02276ce9307810e8674883a086df3a3c1d041cf9c66073a0e6ce3103990a9671782a506de38ea152c2a51c8d13ae6f784d99bb613566e484d19b660ef66ce83bb875e361a0e1cd57038507066aa81c08377354c0dd43b99a9e06e21d7c1c907720eec6a683af1ab90eee1dd8d6a87730ee46bc41519a3a05420d2cd1b0349061668c8184857b34540c041c9899e07241de8d13057a348a1dec3bd1a61133e67e84cd99ce131e66884c59976130e65584c1992a0ec664081bf833231b20dbcc1102c906661db83b1037e06dc6198c0f03310ec61d88c5e876f2fe41adcbd317cd051e5b3814683a32d940a3419783a2065c1db8eec832f065c77a41d183a20d6c1db8eea86b7065c77942d385a63ab41ad8ea285a70b4c75b43c187823aac1ad8ea087830b4c75a43a187423aa41ad8e9e87430b4c75941cf839e0dbc71f41cf854a392a0e6c1cd06de38f20e6c2a51c91072e0e5836f1c71072e1528e448387070c0e583af1ac9072e1dd8d7283870ee46c041c18382070c1d78d6283870eec6b841c1877235fa0ddc1bb03820ebc6b041c1877635ba0ddc3b91af906e60dc81bb075e357a0ddc3bb1ad906e61dc8d7a82a305440dc82bd1a5506e61de8d38834b073c0d282bd1a5106961de8d36830b07340c282bd1a4d06161de8d348303072c0c082bd1a4906061de8d3282fb05f40e1814f186e06ea0bec3b118c505960b281c10372069461a4165876231820a3c1850742051c0c0816502fa0f02146c28d14a10f0e284851f0a360f0a095c12b14810f4629583d0897f0e1c4d884b514b90e0e08b8382870b04541c2400980122912183c625060d12f608b825c85070a0c528426784ce294225dcc0d0cf2) (ReplayFast.packedGroup 6 0xa947038e1e838307042e981c31b2d12de0e08d92896b07046c842a5854a1a620e6ce230399123e25a8a5d13ce12da0fdc1fb0fce294a10bc015042d0ba6050848e84e715fc2be422184e60ba4110430985ea2982085c10b14a501e6052868e80ef01e403b8309068d176e2ed8a568bdf21742f7455f919e157a081c13102050fb642f83ec84c30fd41304009927a00222e2c5c514b5133627a84cc868b0b841d9824706891c2e170865c8e13271c0744707905a26fc22547059462109a381c75508491c0602a82b68dff163423446f783b6043c52946f19c420732377c34b14b9085e2b682168d271a9410443ed8b4a1a4a1f5c3eb07da03ea2dbc82d0b6d14d629a85368b5f36146c642df837e0b7c171860118f9017602e85af14a9013e027805103c11bb670586eb8d32387415246e98dc20642372c9831cf91b8e3298add0ca9187639a861c8dc31d743ad80fc8d0f1a2c528454b9cb2397c73a854b09de04a4334829509e21a1c276405f9592298202bc05700bd0d5652c83550dbb06bc584847a891f0d7c411848e8db729741ea8a5a8db336bc55f8db08aab15540e5405f80be077a36bca6508462b1c25246d594b21fa43e9847c8da7215c12189b28da3294c0af8a8302b909ee52c819115e610aa137c27b04de297442d8a5a8d9f01fc08046cd86761b2e0ee805903c519f652b8ccd01ca335c67645cf8a22341c28e81a5055e07042948d910a6a369c29b8dbd0a8237442778de5025237e43348e0f052a388427881cd09f313b434b85ce871f0e3c33e43c78a1a13e2177c9db13be0f1a130c2ef043a098410b43a994c6146c11483a88d9333cc6668cd6854f18642f58104834f296c1548aad054d068e0d181a714dd1b1e7108e73039a1b1634b8e628d7f2ab418e46bd8be6041235cc75f1462280a116c5ed104603f20b7c22d02de296a032c15d006a019235ac7f107a51ace32f800302011ac6001835d02011abe08d84308d5b210421846a99b3229746dc8dbb07aa361427540ef88d602fc07781048d4f24b41d18a5f05c20e4a201cc91192606840d4810086af19c41ab43fd94a20ff4575840280d7077403581e08d43047421a43cf8102040214bca650a0e0a5a02ec05d079e2972335ca630886089c202464d94aa04640c3817e8b97048c08245c9925224cc538447794be193423b414f859a31fc52a8a5318d618040a78c87193507460e885c88a6b19ac29a41cb8b9619ac0e543a183a20e821b7c1d106dd0a9633582a489eb0b3427a42bd8ba60af20ddc5d3037513061668147098234120e0c5d3038114462e985108d3b0b340a74199828e0b340cc414d859a05321d7c1470ba60b341d78df083730b342e98147037106060a382cd0ba606021c6c2cd028e0e321d8c2cd028e0ec21ddc1470ba60b341dd41c9828e0b342e981c91b95131e0a382cd098d130e166814709851a6e0a382cd098233fa16fc2cd028e0b7a0dfc2cd028e06fa0dbc2cd028e06da0a0c2cd028e0502280c00b0a0113f600584fc8aa70b342e981470aa513be0e884ee84ab074412a44f383a213ca1e0c1d1078113b60e884ec8a73172c29c45378b9614da0e6c66b0399073e3358e27039d1a662e58e528d2f172c72a44498c4a189c07e4275926611220b7c16f04ea297a34ac6250c4e052a2a2ca590a8a1fdc37980fd0c56064201ac157006a0572349c61f0dee165a348c9b7137a29c2347ca51014e167c063468d9192232c07e42db9b5e0b6c6d8426d99c607cc672426984d209b407d442d94ca1d7c518842c8b6316c43af8a568d17303433c8c0a8c472f3c3118bd08c2b297c6ec82cf0c291a2652c875f14b20bfc3f88afd0f851a1e7438e6b1cdd1a1673d865f1cf91a0e0a382cd037e0b8c16f83fb18fd0b2616382c914dd1a060e9823d058119f66cd8a5d1b7a36fc33dc17b1b4619b66c18d8c8ccf04a427882950cd118de42a885901f9177e1d982e1067913de4df89b282fb208c197400b859a13dc0be8c7d0bba199c005417d82fa002a2eec60118d1172e726857f1c9d0b366178111186107461668a5d1d4e172c31b41478bba051c2c981d08bbb294c2ee81470b2a07422eeca5b03a2010c0a345d38bba297c2e985df14b519ae71583a31c5119a677281968ccf053c0a6466587f631aa331c92506f11986532852b0515197e4c6898b0209042e0c3810a8683050c30583408cbb091c1d983468cb728c451a84a08cb319d433b8a708caf294433885ff082d193657380d28c97294408285a1018d190652886710bfe108231dc4ab08fd17e64df85f88c73296c234846b0b2a090c0ab44bd8c0a12f22f2ca5b14c617944df85bf0c5d18de4f08a548487274c1938a628257270c09542218442085a074c3e901d2112a10bc243042d0e8e31b89350746296a31bc93114bd00de01f80368c672944305824080e301c40804631823a05fa317ca5b04020414413846a8bb31764235462985a20402004ca2d0011187639981048c3739bc740419b9922066c64942158232111410a461999c61e8c672461787f631fc26246159bc2184e6fa8e0a82832f940a046119b72183e6c68da28c1b324439e8c928c0739ec4c68e7c8c0332440c78c928bfb38041b18e028bf7397c73745f994c6271c19385e914a517d6648873b1925124e65c8cc081bf295452b86b90926))) (q (q (ReplayFast.packedGroup 6 0xd5c0ad47338eba1cca3e8ccf90b251b8e63e86e314a918466cd8a5d14b636140bd86108f9f0d2c2ae47338c121cca3e6c28d0c810a4614881588dc7131c37147bd83ca17cc19a47af8c42294210dc3a304351576411894d0ab91e66411855c8f2f0f04333478b925a20b4225471d8bfa04041aece0106ba380a371c2e30cca0a92217c941085d1ac649682010bad1906320864a8d1f380470185fd0d620caa334c5ed09791956416833283ab1c6c07540e781ce07522e9c1fb0fb201ba2e2c0ab01520d5c20b8ae30c81167e671879b19c901e61ab80790b3e129e576841681830bd40c940bb8176030425345bb94ca0bac2dd438b8b8a16341c545cf82420412230c10f08c113ee37186550b2a055a278c7970725119e0c0854c877b0ef452c41d594ba075457184668943169c2cb447394ca13ec29084a0828f15540a38471859e375a236c4f1052911861b68a11023d0ef62368461077a11c4239846f0c76295452b87ef0e690ef63de875f14ad0b7e3d78668859b1c743d785ce854b1e643c582de83971c743cc878b0549051e38e878b0f321a3c0e585d3028e0b341de8e188a971ebc2a546838f321e2c34141d18f5e07422a6c71d0a9913063c587990981149638e8524855f1c7415741998f1606621d7c71d0f161e6434783ae83031e2c3cc8180871b1e2c3cc838c87631e2c3cc83b087771c743cc878b0d1e0eea263c78b098d130e3c5879909851a6e3c587990d3506fe3c581be82831e2c0a042e38f320b8a280c7990a01002e3cc800b196a332a2a9c71d0f321e2c347855282531ebc09442958f5e0a523e5c71d1b9d1f263cc8cb28f8f1e6465847c58e3a37423e1c36d0a121092151c6f3137e252c42b82a28f83043c28484108f7f0b7421047bd88da11bc5328a6105ea14ac0c945bd821e142408f41c994a2188449f85bd0c9506e63cc871d0f1606e42a687b10391199e3d784f30ccd1eee2bf863a80df294c08486d100de078a32fc7630242197a392c7af1cb2154470886f10d8a1c942a547b994ca064c0d581d68f6b33bc65c84d0866f048419b41eb83d629ba26ac4d5030910f608c843c8f6726fc4a589aa83bb043c0ee47b19b321b646cd47af9d9a14c476744fd8f3232cc27e47ad99ba1b223d5c201066e29742548277048e0ecc16047a18c4229423cfc143082d1e6e0f981ef02011be637c813714a91e666538ca90ec329643b08a56852f29942a182eb052d06de3c58be5036d1e5e15882ac834f010416581a68f2b1b14739459389b20af2021c5930086294a3c9c54f0aa90c8e10182e506451e461d183928f1f1e2c5288bf50d1606fa3c6c1b70f172f3c0578bd08f1312d46d345e994c6121c2f4478790ba217c07e478594c626fc22641e983a607a416441b7836e05043458bf6845b297c23b822d06691abe2b682470d5d082637d820882230444087832e8e330e6438c45cb86ba24842e5478394c60404114806c86eb36bc1ba8db08eff06146768d028d43014c350433f867a2b0419f46a186761a823bec6150dd50a9634782a5059a174c0a383bd1c3d06163478184857b1a3c15e41a58d1e0692287c68f0a1d0546347815083731a3c0dc41818d1e06020e4c68f03911dee531851b021e1de62028acd023d1dd650286588b97172c080473f84861cfc52d4069848e0f4403484308a07140c24045cf8d1e331c2858cdb02a2124c2e7404b808a012c19e4053868e014c19e47738a5614c421c476f87360b841ca438f9b520e3a349c94f0d251db6531810d088a1032334cde11bf614cc29a854109de04a4334829509e213b47428e730d8a1bc4707855b07ce37b2249ccf10d920394249476b8bfa0cac001833a83bb146c0ee476388aa115c0804759864e25842bf811e8e8332443a08c9281af29542d687f701ad1d5e6d788b71b611ace22b86b28ea71414240448d891a090c52d47519b5e36c4056862881d703ac52f474f800a0412359c4550d651d36034843a81d71af4075471b94be242438d47499b5e0cdc6d84747891e11844d847438966297239fc327093e298c4e08a528e231c4456e85788d1f34440fd8d0e829b1a3c0a6873d190d05360a68c9e8e7b32446498c7f154a31f238ecdc70e3a371239cc6270b2d1cde52e823b068e01fc108407583ba01d40ef44c986da132421c473594b200c6379827a805f00c4017815e8deb252c531462d94b21fbc37a8190831b18ac31680fc831306340c48a6e8e6717b420e4731827e12cc1238acd08651cbe70786f10d891c5e53082e107661c5a396cc6b099a294c64d8c9d0c0231f4262472b82e2296a38bca6104c61c5a089ca5502260c92394c7f10c4210822bac7f10c4215d2393c1450fe218843e747258dd61c867058e0d07ce37b42a7405d80ba294238fca510fda19d420b471d85f2298238dc82b08ed0e1604b83848b5316a42d382b68e330e7c537471787360e4a389c68d05d11c462f986710ca91c3e528893f0c650e161b383848e1b0db4214432199c607bc672431f94be0c7c54583208d33284421446978fe206421fcc52b07f204fa285c50b199a336a064c6510192193a214ca65084a2c2c21446238c5618b40a5453994a22fd431181408a6f36bc6d8817b117e296a0e7c1cf0a7106ee0e78536830b06140dd468f829a328229cc6970a7115f634b8e648387) (ReplayFast.packedGroup 6 0x144470b8a510c421a2c5fa828d05ea296c2b984b31b3229742de852b1bda1fc43e680a50246180c30c871d19f2341c0d284b51b4e144c3338cb9099e33b468181851b1a0e3c6d187c50a4a14a41b182bd09b22f941d8407f94c229642478a530d9e16f43718835086a12cc5288a530de6053c3e386fd0df229742de8e8d1c2e1f944a6858910460ba41248cf914a6296c2b982f50a56014c3b38e591b3229742de8a570a560bd419e8143068e014c735862114b615cc6c28ded18d61a740a687c909fa1fc416e80a50246180c2e5871d0202080c23b807f1bae28446d78ebb199a0b323f2c1451042295a333c74b0fae11f21b1c71d049229446cc8a5d1bda13ac35487cb1bce37e42ad86f1039e15043f283410406375c6f08df51c161bac2be8e731d0a13b43338ebb14220d8a3f2ca510fe218846f68729081619dc33a887b1b62153423886eb0afa39cc74284ed0cce3aec50882370ebe280a1b1c47706c6172a3e0ca51028a208452b42dd8c820d5c16e46e3886a12cc52e8a5910c6219452886a114ad0e7e29d839f0fcd1a864108611828a14ce37087f104f510d652986cf0b7a29642478a550de620d43f28c6b14a61b3c24785bd14b22954379883504de29845f2878d0e5a1f1c63e84c505ea14ac52d824702f60ecc154865d00a61d9c72c82f50a56014c6c28c6b0d3a053427e87c9198e142c67c81510a2229543ff826f0de6296c6f68a531d1a295c66687ef19b609ec70b84930e961d6c3ae875f1a0e32e41a58ebb034a33046cd8435096a335c28e805d1b4e201c6de859f080620443e282e31a061494268818509b2184415e87cb09d6379c2a68df908e214cc2ad86eb039a14d43e044359d76385c6668a570a56014c63e8c6b14a6123c74683251cd604743f68435057e1a840408dd708061b8a3f2ca5d10c6219452a86f514ad1f062be854a8ecf0f7c19d87c08deb1fbc370827a8d9f296452d8a53091e1cfc24c8a630d9e299413f86f512961da43b386f313660d2c3a1c74314a91b8e70b8d850d3a321c64d87c714ae05343e48cc7199a336c2498d07034a12d427e850b02a2144452d8a5d1b3605ec0db8da70a3a13146de82af05c61f1433e8de51a061f9440146cf94a6296c24c8a630e7e2964247883d0d9e294c52d849914c61cfc52c848f10c6219441c8a570dc520f64d989ad129a051452b882114a120e60a2835f13611b8e4108a508d9f29642478a5d0966294c52d873f14aa1bcc4d8849914c6253c4a6857f0dea3aec29587ff08920afc6eb8cf914aa1bcc7468a570fde064470b874b19721b8a01cc05300721b3a41bcc9b0f8d20d64d68b2113511bd639f84990dea26c2122c269048920ce2bf841308520db4202469994ca252c34c48039cb237b46fc85330a6a298c6f0855b1bea1bc472c82df0d8a39ec73e86030a96115c3fac68f0dd916f653183df0b791b8e52d8a5d02f63614635869d029a13f43e48be50f1a1cb43e38cc70a1605442888d9b0a3a333466d84931a0e069425a8da71b7a1f142928de51bda37e42998bf514a6294434582a50cfa340c0c286110f96156c37881cf1bc231f439286e30a9a3244275880305791fb652d8a5d02f63614635869d029a13f43e48cc70a1605442888d9b0a3a336c2498d07034a12d46d38dbd0f8a149429582471bda294c20983df1cf639643f687cb0c22061468187f50e3a0b346eb82e504060d1a15fc50d057d0f5e1eb8c92842f12643e041d783ae085c07d46e394b629740bd8d8518d61a740a684fd0f922f943c6872d0f8e331c28581510a22366c28e8ccd19b6124c68381a5096a369c6de87c50a4a396463e8a551bda294c5288bf50d161b8c33e84d11a06061430887cb1bce37e4299855b0a6a1bc4362854b0dd611c42a684eb057a200c26c8c9304da17ac1eb48319b721f2a417c4c505c520a60d581ad01f509be1378a6083473804701871d06c20d640d1425f858a097a1c5c92d071520863ae866890371d7c13d41e183be2a5c0f0481985c6330a40bc3f30eb226b240ac4f713661cfc08f481385c6134229bcdaf1b6214dc45e8a70902319f467682e304da100a407ce011c0617f42e545c58bfe1712406c3f10529202e6c78da28b9724942e548099b721f2c6f042d19b5e0b446d84655942219523c2c82d0f09201e52e823b058a0842402c59f000a0a9a401cccd14ae2f945288bf5071a1a2c34d84d901ca32e233eccc30cf91ffe3b08a570ff72964018c7ef0061148e3628ebb0a451ed60c28cc31a0619f6666867d19ae1ed23f6cded1bce1fb23fccd0303091fd601080250642100c67682e31986335a1e7c34700a60f3a154ca5b00820b2c154438d97ca29445fa868b07191fb66fc85330ab614d437885410d8a148e7398e8509da199a155c2ab14b502262918089068d1fa602981d28fcf07e43a947e5830a0ab630887ca85570ab454182aa87d7298c284810f09320fac08f45cd94c612642de41d18a821b142e681d08fc71cfc2de438b84020e2a390c58d07d1197e73d865f1cf911c66f18df50e4211c4705413b831a03f42d3813a8fc3217c1264181830206e42a687dd82f6360a2dec5bd14c51f6e275854c8e07299450b87028b17052c17944bd846a12f2083ca51127e182c21040ff820e03fa0adc58b0ce6056a1b3c5ed06cd15d63af85748fab)) (q (ReplayFast.packedGroup 6 0xd8c268859304a20c347078de30e4a1bc46eb86c50a1a152c3758e0b051e324464984030342023419141e783d2079c16441f58df61f3c0a241a994ae296c52c8029091e294c0d4874b00622954259837114b906a652c802914b6123c52985cd035209a443288630d4229420d4ca53005229645308d8519f231ac34e814d001632e4662850b037a296c2e68e8d14ba366c259817b14aa31f428e81b70de61fbc3ff8c87098a09ec311875f19823374364828d096a369c6de8525055207d466681a886e31d2c2fb87d705621734513826910c60d2c0a286a50d2609ec3bb877085631894399426980c61bec2ae814508921cca0d4ccd71cb23aec52e84b314aa296c131817b0946366c70b8cf9159214ec6c283e7012209a41c88dd7073218b40f5852d19da14d43fc8d8d1b4620c46f08dfb0e4a0c342c984d105c6324464985f50352197c73582de83eb296c13182b106e20aaa0f5cce319ca07d40f542a987be085c284841909710a7652d849905520a722e6ca6307be17321ebc3d71921044e35d81128ccf3a1430fce7b0d6639f214ec10f0a121b2c3b3417194c20ecc14e401382e22982007c013001e1aba138c27114c117162e28a50897b028404984bc8147025c05187128aeb1f642ba450f8d4e2982250c8590c3e12820e0c50f038105460a881c08a23143c28841bd82a21442094c129037906d609481b48a4b1f1429246558f8a379a316c7c51bc905360a687c8834b34240d24623993a1f1a253c4a714c10e2e1c58a5a8c271bd452c45338a6629622f8c65514bd0afe15f8a648bdf199c52c45e391861e620d3c1a714b50a862458a5b091a121c15082528b971ca4528438581260e121d4c023003e0ea224ec3dd026a121c31d446588ca29621cfc49d073d0f8639f874684430f841104589919217ba0b9c05d02e511c6238861489ab05143c389ac8987295c30586b4857b142421141c994a21fc40e44131826604c407d42918d360af2147ca5b14ba05ec6cd8d8509860af41868de319f2154a128cdfb1bc61f44186421b851e0a420b8c17104a2086a260cced09a909a653082eb04d1129e52d8263094d01e652880a700f10616260818489e3298c4df882d065d129e175839b09e1031e5288357094e031a29cc5090be111e6486847889fb0b8c26744f78c2607320a7c14f0f8d136639687c6897f36ec3e54405937e1bec37e87870809119631087f10ccd1186532814b0e0510d65328235085100e601c8346884f2984170826987360e4201bc269006d0fc612387e8852b09541b7812907e206f414a8196881f298c2078a990811106e3f5847c871f1bec0a287870bc509c642b826f04e10d8e5f28c6b14a629445fa868b05490d862be8e72861b361452d8a5d1b3605ec3ed42dd8b420ff2166ca5518fe18041d840df98d6294c52a8c7f0c0220ba061c7cb0db21aa2014c02914ad01fe6d1883080c720d44d6873f0b7900a60148a5900fe123c03180df096629741f986950186294206fca5914aa1fbc014875f0e69018e52c86f314a6295401486fd091e01fc0588a63021e037c2598a5d10ae018c11a8a5081bf298c247857f07be20cc1f986d30de61d0a061c857094208d2058c48f12960fcc27b86f310ae1d0a031c2dd06c500a652c807f14ca0d8425f807f14b229941b0852b1d7637b4635869d029a1f2427e8a53091e3a3405886f907e633e45308e1705ea119412b810f0a12205c3ac84b910ae217442f826f0ec206b40318ccd14ba366c0eb824709660ecc32e802b0052295463e8053067a0e4439b82110fde18b46438143125e0c34201829301be375c64d8d830f8e39ac0618e5b081211143b582cc81632994048807f14b20d842958a53091e109c087850914c20bd429d84b90ec2106c03f8a59091e02c452a84b314ba215c41a84f7129a0e3a20dc5bd08121cfc24c841b088611043ff8a550966297442b89ad0dfa10d4528892d0fe21884350858f08c2083225fc0c114c1030e41689631072030c1994465891e0fcc5318835129a215c42f8a5d09661bd452a44618b2a057a21ac56903120eac029442780fe29642478a63137e02c452a84b314ba215c4d98835129a0e3e37e86a114a102c6379838f07e620d405880e30de910161af89b2871f1bcc3f783f3106a0644071838390be1b821b0c48f0afe0f7c53189bf1366215c52e84b314aa1bcc25f43599c02380c1ac836114dd0306532852b0181039e07880e683df07bc23242cd8ea20b3211ac955046a19a40a543638e1a205216ec4f70fc626ca146cd07034909c6138829c80ff294416e807f14ca2964247838314a61b3c1b18a63021e01fc52c86fd051a295a1c1c9a90c46295c53287f10ebe0642146ca650ebe0a321b1c07f0d32295a174ce7b0ec639f216ec07f0d9e296416e807f0d32295a16eca5714c6294c08782e914ca1d7c41982dd08c2255c34a842706c612cc52a87ef03210d8e52e834b07061e040c842e994ca1bcc37d89a114aa0b7425987690ddd0b76531810f14ca10943e1846108261012146c27f14c62994410883302961184212407f94a61b3c5308a59091e16f437188350de6053c3e38c7f0dfa1be421a84b314ba3a3403f87c1129a162441182e9136616cc73589bd14ae3614635869d029a13f43e48cc70a16294c3008539098a0b8c66187ad0a1e) (q (ReplayFast.packedGroup 6 0x51439c44d589aa2962349c08d06a20c722faca650bea2c8c216416794ba0ecc0b3467d83a6079c04681e08bcf1b9c2f3467586da143421c4373937e0dca2abc74d0861089e2a18a6080db298c080822700d90e862ab83a08c6f38343754059811a01640f046298ae604020b5c1f703c505a60b58169056d186e52f86bf0635016652f80610d7e0162249ccc114ae3374249405980c2016418d42b384de0aca2f4c0af045d011e497872a808b0114023822e864f0c9c4e3815c82770d2c09d45e38766014e12380528bb71e1453145cd84de098c3d98a5a8847299428483df084516ae52b87f10bb5158e31b85e2888b229c37f4291999e0a42183c92d060d104653183dd067617a2201c79d0ac1066e6c18410832b3244649840314a60fec52a819b03290b8e3eb851b011a07ec3ec86f682af294c0fd810f02ad04ae3ef8a0b025506163c684f5190e20dc26282e30cfa32e46668184851f0f042e6828f1d050cce1d9804d00aa05b41e7410d821a111420442cb94ca284416542d18dce0b443ec86dd14ad0b5645e85aa85a3188452842cb8ac6109215dc2d90c51013e027810080fb0aec03e82b6858b296c42b82d483db015416141e7858a0b2c0f681e6815b20c419982d1015a167c2c942f785ee31fa15ec829057916de52d892d0b6e296a30bca570dc2130a06dc6210fb2036c3ec87d48bef24b42c8825287b71f641ed45f594ca1d7c38243db889211ea0cac19502010eb61d683da8bdf1f6431084b08bb304040e9804d0585173673582570c3516f62ec8a5a83db07c40f68100820706ac08140698a5601a22d5c8bf14e116263728e7a86631d84200432d86620cb415b444b80ba102a1dfc48b077d086626688370c2e188a09ec7f1043103fe09e81ab023603fa007c52b001d10ae52d8591138e1e1c225439587660e52068c47b15ea10aa059c0b301a21a3228acd9914ba147428a8daf1b621d5c6d388ad096a0a9c2aecced034915363d1874f0f3509160c38038838b091407d41b18362071410741f5896a07d2290c9bf10ae26ca27fc58d0ce6194226ac6210bdd129e3058494894729443f8864088f336f4292446f97ca29445fa838d0d1603962c980e503d1051e1d78146885f29941ef852b041d10661ea8d84882329746cc83d50fb510162f583d784da0f5a1f9c75102421d221ccca5b125a161c129438b94b6215c1c540eb873203aa1deca5d1b3605ec03f4399904a11da1bbc487021e146c2084197854e000c2cf41298252065a077c6050815032e06580ef01a501e60528078839b382c0e6437188e207321b7c4b71b4d0a66577829886c717cc23c43339b3629746c780bf1b46360c0bd8830838f0db450886d680530ef401441b5836a071a12dc2e504b50c8e2f68332817702ec08242df94561252048c5bb15a60242163cad308450aa64a685e284d3050426241f59b4e044e6de862c81c7385c2aa409185d6096a018ca5510c60d2c4478112805300a4018809114b100c6018894b14b200a450886b914ad024624780e3080a0ac452b403194b200a42478a53058e15fc0fa80290062295c2bf84b314aa1bcc1f08a5b02f6104c73d83df1cb239ac6c28c6b0d3a05340058be50f1a13343c78623198e142c1b18cc319ba1b242888ebb1d1a0a746cd851d0cfa069425a8da71b7a149467c87f91c2e129c6c68dd71b4618b404841f594ba295c528893f0c420ac413487f10c160354387810703ea221c33a867713621a4448582a8858f298401880c0855328ac4824209929e1d6c34f86b704110a7652885ad0ffa1c3a018c46f00610a567308e6f1d0e13b412a8129032e20341b78e811d06095c147ce590aad09466c180be806300c452b41a9907e16220d0cdfb1c1d00c6018846514a10356519842e817f0ee441884bf07aa366c27540639d020a52018c1a914c6095c72d81a100622964247802914a632e42de873f1cd602fc529803114b2123c2598a550de6018c42f885d0de6184c52b40bf94ba366442b86d300c6035437e86f31b0633e4635869d029a002c662850b037a0f5428e8c7f190e294c52a8601106e330466e86c9051a12d46d38dbd0a4a215c1f3892d1c2e295c15884d5103a02fc2358ccd1142335c1538ced0ff236346d188310caa14b429a854104a2037c5f2878c84a3385c49683d510ae360c1f38e8d056213540a5881d1d7602fc23584ef199a228409484d1054e065c2c9846d09d613b42a68e851bc639cc6fd872e835300c452c81a9005107a665c8ccd0521068652985cd005229640d08030836f28cc2d541a9891e038c20282b114ad038e4df83f3135a038c42f88390562295a0d0c48f034210141588a56834326fc1f989ad01c6217c41c82b114ad024641882de810f148427f84b8806300c452b846514a100c652c8a5b0052294c2e680310de629542598a5d03ea0ac452b403194ae123c529806314b200c443288630d422942018ca5314b206a405783550052123c031826f14c20ddc15580870a76296c65c8e8d012231ac52e84b3036e0b1c52a8c7d099a13140f587ff0062188c14e875f198233346cd8d8519f231ac34e814d001632e4662850b037a296c52e817b0a3a3374364828d096a369c6de85251d76396416282cb1c2e0ddc52983e719ae33b43fc8d8d1b4620c432a852d0a6a29443458be517ea) (ReplayFast.packedGroup 6 0x294452c89f7119623240a2827b0fe2295a1d8c2ff127610ea072c3b101c9066e0cd8a5a8193294c52d80c905021c1c0824653914619fc09242918fde165a072c0e505210e861d0880c8c57297c170865281a3296437e80d08c2b37b430a43698a560da2302c2f503fd173e52c86210d1103262c880c88a8b39ec73e898b08aa324464986af0b9e197c529873b09d7180452a40c3877a030c41840cb81ba032a25fc831097e1ec427543d387a6298225ec25503690f4e5288a590e4e027c05087610a8a295426d84e914ae18143f884bd13e60f4c08e813e897b2964393862b0ec2027c050854514aa295c30282ff0fe212f431f850f082d1c9e393872914b209bc0a286f310c606ac52a81ad01f6015439547278e4e2942395c4b302c11ca652c8001028a2944393ca590ec209ec3f88a568e4b299446885f48cd32994284842e87d7298c00a83ea8a33298c0d6882907d7087c1f544818eca19a2178ca5f01160bc223fc51903f20e74240426b84d6150c23f43478406040411f83468e271e8c52b43c785ca0f1a384cd9b14ba144c28e87dd0969086610c8c6b0fb229620b0ca5d0766058210cc21917ca1e32253ca31094d1bde09a87bb090e252c531462f92960e1a30dca5518fa0fec0c6461989260a32173c9bf103e0b9a234c16f08d115e6101861b0201145e52d85910fb216dc183878688771f4c3ef8a7087ef298c496882d0af213fc06e8104879f0f3c21d410387ee040a0f7c187021207ba252c50907be1292289c5130a2e1ec46d344c58f1a131206fc0df17ca1e322f5c60b127e19ba2b0c76108f90bb629d853f14dd03e645288a301f20bb42b044d98c5e296a18cca5b0c3217ac31740df89b21c2406f8a570ec21fea0f5ca5d10ae17420d9cce303d606cc18c808306351b8e29886f68c5f0804390862e85170bac14544398872229c2c686e2831b321c41b40ef94a2063407780fc8e1b33e4146470999f21ed2264ca5d0046009426446bf85ea2982112c025003e0892283c023004a007c53185070d7d1c1e52d85910e11117652c87f108f9003e259800e85a7026422e82d301351c1666d8cf0805b2974123852b009600b203fca5d1b320f5403f466194ca0b94330402d87ee15b40168027056d173e3a085ce89930ecc264450f80ba09bc12383b30966223c15b42758fbe09d20c2cc7f14aa294c635818484bf09dc28742258406089412f43c78a560f1a14dc29b14c91c0e17082f505f21a6452f421d810217620e2c21d03891bde08e84c28deb207c341444f889e294a322c6450c7a0cd2377ca570fe2182c06c423d83a608f40a946e98f16296a372ca510cee24e421045c18b822942350c2250555060e0c18a64830b18040c2409d8b220272264ca5d04c61a8221ac531099101ee1b68434805b01ec01680fa841724b410544a18dfa12822dac8d10b690f2e11583ca8a1f0ecc287459d94be0b842ce444f8b22113a2c1c3b30f9a297206dca5b14a61f642c88307125a17dc10688250b06036a2c3c5870e0d09963798a5504ca1b9c52940d782de08ac22640bb81ae02ea17eca590dce0bf2371cb0f07d104f6528893f02791b7625483ef07a107fe29581fe8db31fbc374429b8a560a6a367ca6307be171c20645f78bee296a2e7c60d0b9e06520c1c94b0d9d000e17d800303051b4e11986b88597299446482ca8d9f284c21246a994c209dc0b8440794ba229c20346818d02040216dc6a905b51b2637582cf1c150aa643182a8858f2994163836a8d7f298c1ef840f94c6040419d840e8d6f04741e944698b2a0a7c234469b8296179a24dc9550296169c24d469594ca0fbc2a180c08d07296c34d846a8ca3188452840438086296a31dc1350c75059e3288166854b1a0c1528a528d27298c3b68aaf021918e62f58a56878714241e18a648c532954529818f0e890e9652f8047074902de05780b68bdf1f5c31440e981d2296a142c28514b5036e06d8a5281d7297c49680ea838b05b40e245d38ebe1c9a2dec5bd0c7104ee0a2813a8b9b1f5c2e940ad815a297215ec2bd14c90f6e1ed8a5880632234018449b81261a52201c69314bd03e607c8402888b09dc2e641578fb2055a095c933025510e62228a5a821b0434531413d827a29421dfc5ef14b103fe1fb80fe84cb09941df40918122299212dc25b14c90d8e1b18a5e810f021c532442594ca10e458f84248533295c14c849a8d6b1b7452c454d8f4e153206ac80101a90ac646382b08307060c70042198432136230dc08d0c351abe00f801b03291aa601280210329034652c87550fae0342329ca5f044a0d3418f44fb8ca607ec27d4071881a01c40ae4033858200cc15b403d807a01240f0415582aa294a128c25114b51a963528a5c8d4f282c3ba46a587e2091c16046a183a6084652e821115120b022ddca65105216ea29ec53d14ad1a7e52c87f7049a1cd22dcce811d721e5a1f2c3e50b710a0652989c70b220a0234ec8a708e91a5e1ce83970311103e114840e86ef0f74080833b04520dda0c1ce030bfa060a314c7d90ba618a2038c03500e1194613b8a5c870329640a2875f015e1a5a074c0fd0f0e0e042c380e906ae19422cbc81b14b114f646888cf14b205143af827b0fe22942142c6270b2e161c14244818a7a12022e1ca5b0402215c39085c28d372b7c223469590be))))) (q (q (q (ReplayFast.packedGroup 6 0x37b4167873e880f297449f84068b030dbc3bb43e387c612cc2c085e10e011cfe294873e8d43360c6f68a5d0ba2363428985250ab6142c350478d83161b423a0c7950a5a1bb429a8e5f0a9239bc74387408f17189c72f85f10c761d2a031c7951d0a13b429686ed0a6a397c2a38e6f00c512f61e083a109791e1653182571cb639ac0cc8ded07ce1dd629681a10ee906360c6830a8a4739bc0e38e8709d90a6e14d85230f073a34276417d94c625340be47819cb217ea291c2b90a4513e61b78d8d0eca368c29a88310a82156c27c45af83361542289c5130b5e19923bbc4790a4a16be1ea85ae86eb15241ba467b9cd63a147438e7b1cfa180c73784570cf51cfe29a873e836f1fcc0db47758a6a1bc43b5ce5b14c639ac12b876a80db298c24c806c8d8b12cc326442d8afe0f7c21646a183761b122eec4ef0d4106362ee818c8ee3071c09447418be21d02291c1c7036906662858df50a6a14bc2914141828217740cc476d8a52044c29a85d50a471504378852283a314a42ea853503a11d063a081b489f317c437884f903691dae31385228e973a14094874189da071a27cc4f9038d1cfe2ea86c48833366452e851d083212d2362c5410de213bc3ca86a182523a142bec4ed08d9072e1dd8e0d0395070e70581c28a8f15f42a3463b8afa39d2313c6c50a8d14be6fd8e108a1737e4297400b8016142a277ceb909dd13ce75c84f288db3ae423645f19d7613ba15ccebb09e5071e75d846c806f0ae452e400d801a00da0d1c1a314c9005e50881c6802b005c00a43cb8796297a2bcc74b14b50a2e1458a64887310e452d44bb8c4e296a244c5f114bd027e04f8a58847708ec52e447f89762942204c40914c5106e20d8a5885230a4452c42a585760a92156c48908fd025e04b82ac866f1cfc17c42bb861615e213ec7f10c421a82097c48704fa18ea033c067025d06660cc88368573193415c833705751bae157852c8ba3296c6c186ea880f101c2e840098fe60022350c5a10ce617aa1e7ca5b07361a820facd8314b629746cc83d503e908fe080823f079d1bae6c6807e8c1b18343a086ea8ab737b42ad4769929a0ca22adc55b0cca37e23b2cded0a5e14a46fc82cf1bae1c1a332c5130cca195221ec52b07be103c19d843c8e9f0bd453045838b121cec53844c98de6278441a42598de60962233ce7b1cfa1624301861f0d0a262c4c4865906a216842c1879f06850b6e6cc8a5d05b60f5423342f99b3229741b7874e847708ec264427f85ea0be413f40ef8fe203ba3b1ca5708ca29423acc3df07a1030e6c78da301851d5e20c84668e272974259861886eb155414a427b826e09ea012cce50e26338a011c02500460dd23a8c01b003a0dd23a7c11308321c1a0c1ca650eaa060a375c74f032918566c1825107721952238c4710dd5152e52f8dd9059e1e4a05ecebb14be1854375857d0cc2152a05ac0bd016a114a0e8c6f11d760742395c001070109ae25583ef04d51c8e44788991365111e05e844684d704d413547218e56297237fc05d023a1c8c0bf425f84be2982313c627161e1bfa25fc4bf1bc11bfe05e86fe8c4f02f439043e584ee150c1f246258c4e18941af474d82de08ac341474b9252228c1f44749937e0d7c4d5473f86de18b2383cd8d0abf1cb439944eb90aa157a231c57f08c61cfc1c342db89a2164c6c28a5b0fb60b6c0dc44bb89d612ea179c2f30cfe280a25dcc7d14aa2fd45f2868b098e12ea33dc7071cbd18b6089867b0c591d1e65c872e8e8b030c12847438eda1e0a39ec6fb13551aa61b682c68c4729842a186a8877f1b9c1df4447816a111a21bc43315a610da2afc81f0abd17c649685f085af0b5c52c44bb94a22fd425d86228ae7294c09a848b0ae51cee73d89891cf909ae245826a8e7328442f244719bda11c2029c52b00a51b6e53282330be90dd63a883750db51a5e53288cf0859149623c86650a49106e31087d308350d9652f81890d2e0d9418e461b8616186c6354427884e2982275cc7d09d51cce089862d0ccb1ec46d1415382a62aec15c4623903219942bc4595829615ea04fc09f01421da41ed44cd911a220c23540438b2a010a185c4cd106e188c39e84c480db0c2c036472f89fa103439347078dd6000c705456394a22fd434584c6884f0ecc13184268a03204c2ee84d0838f1ee40e342d78fb20b5a15fca650a560afa206cccd102510262068aaf081109a62b180fc8283050441b86230e7a09a2275c707190e188c30d8c6b04d10fee2bc881918d60fec2758c6882a314040a841998e0e0662316cdbf0c5919566df86548a4b36fc29245139b7a195225bc4b70a251cb625b8da8896b12d42894729896a36a20d2ccef03491c9e67787f8829b053466244cf829a331a005c14d00150a9615284ce89a30a942684579854a330a266c78d099913d63c684f48283050426641c58af2297a00ac01503891a063408a5c8db32a7c52e816102361782329c6d914b11296494865285231bcc14842cb894a2992105c20b14b50ab605082ca815b02b415644818f7e2942173c2e714b50fae4658480802300441f542258476089230cca5d04c605820a8c50b0c3205421bfc9e106fd0e1643283848e0f050427a44d592960f321c2c5a707090d661f7863a834708cc216419f94b21fc426a419d834606740cf83588cff) (ReplayFast.packedGroup 6 0x6f43848ccd1982335c7468e170d1618045fa878f09a21cbc0568d8d0cda19945318a6507be29743c28de11bae088420840398036296c4968a530b22271c1058a5714a2296452986e714b6081c3ec8621019202743f8840110be031200fc0e91bda298c3de801b003e294465c82f7198233e45f284f5029a124c14687bb1b0606f43848bf51b361e2452c86210d1629745308601021e295c66685cf052207c42b283eb19ae31ac63f81850dfa1bec09b814509a2125c0f48d8d0cda1a3411a80ad1bc618542d8855b1bea0dc408d818b030e29741d9824714c612cc12b871d0072298c0b187308073059c0a98e8d00720bd472d8e170bb9046e52d83270f46116a074c7bd0036007c52e84b314a203a4026818b14ae03ee52c829103e21d7c3f88a310c1604dc35b817e81d3298c3de8a5d0036007c52884b314b6295c4628a590c42043c0f882b10ebe1fc42168a310aca182c37e850302960e3c1e1858b0d6e0924356843709b61b3200fca5914b624b452985910fb20c1c14089c704162944310830501d1006e52f801b0792294c52b8a5114b21f6437386210d69006e52e801b14ca1ef45318a6114be08841ef841080371ef40998a6314c2296400d8a5914a215d452b401b94a6006c37c8a5103e2295a00dca530036007c2b4810f14b6294431080fb064e159452b40fb94ba12cc026801b003e294c2b4811b14a218840878a570aca057c02180fa83e31fc42cb411b82361a240bf40fb94be2974110804d0966091c17082790e42054c07d826f05b20fa43a683a305e104ce0f88a6514be04cc531822b0a3615ac0998a6314be146c0f88a6507be1a4c52e833b044a04020f8ca5f0266294452c83c914a615d452b41ef94ba08f4080413394be29743de8a6303de29941ef8a610442104203aca6314be295c3f88a6505d6088404686210a3612cc099853b0a7e01d43b087ff105215842b7805505c607cc0f8829906ca18c2099ca5f14ca0bac110808d07be146c25985bb084607e4145847300aa04cc3b087ff0a4e1b8c1b2817e80eb299429f853b14be0bac531810f011a0f7c28d808700b601d418e839705da1244367441194ca0afc13c882883df294452c8a6314be297453081ef071b188452b875f0fe20bfc17181f300a20184253834483df298c52f851b0da2104474687bd14ba29643008dd917ca13d465c87bb1b0633e40de814d14a20bdc249828d0e120abc6cd87891982295c66685cf05221fc466b8c6b18fe165c316838d092e1bf437d80ad1bc21544297843d14ae1fc43af8a630676146c3058a3104661adc24a842d03de103a21ecded0a9e12cc53182571cb6091c16781cd0a5a073c0e18e5f0c7610f42a346d194a229643108a5308b2295a13cca5d0966015413c81608d130a4452b460d94b21a242b2875f0fe215bc36842f797ca13d4185818d05ee31aa196ccb918d20c2c6608a53054a06fc306416d94ba0ecc117816d00aa0cb22f7ca590fe2188417f875f0aca09ec36585ee8f8f29643f8862114c612643b0851908ba15bc01f81568f8b146401f8a630932188428c87c50266055a306c77f04da32e4397877f0c72183235fc7ff0d7d1e8e021820a8b3b297c170851b0806167408045038c421bf40a2824d0f45032652987d90c42296c27f80c8892f2fd46cd846f004507e60fc8497073a140a3e2c76108ba295a105ca5b10ba082a056cd9b0e4e183c056431b94be146c046835105c20c6a2b5ca5f05ca02341a8831a8397072c1d78dd7059e070a22cc7d90dce1ad2020c499021e010422c856b026e0d523b6ca5f1bb20b3c3b647c1997213f420647bf9bea018a3deca550f7a29943ff8a6307be142429584b914c101ee346807a8f7b29541488a568f77053400546bf94ca1afc33446718ffe0afa03ec05d00f913ee49685f30ce213ea0eec1dd14c512f66c18d8d09791e760b7808f11b60c6a3a8c76109851a7e16387af066112f6128868701c906e674084bc80472f9465c87db00461d442cf81b88c5b044c31680230ea2167c3bf468f97ca29445fa879c8bbb14b437685350bb906e634381b88ac72f942b143c994c6146c1e4466d88f214940bd866c8b170fac2c540a194b21a7c050859486430094190868e8f73148c52c47b58f7a04123a0c857099113e60fa8d831b321e246f68a5d14b60f542e88d8d09f2156c6f08e7b1cfa180c3788df508ae1a3c3a047b18992219430947a78a862982291c5230f4e1a5453045238f62297452a89e10de620d443188650c26295a0cccded0ab637843788df503321e543018793065617c437681291cbe148a3d8ca610f4e298c53282f514aa1ffc334440d881a0692189c3130ef518de6f68de11bea1bb431b85fd06ba153c0ca87568f4f29541488a5683bb1dec18b81dc8d631ac452d47a38bda16d22eece5f0bb903ae0f280ea8bcb179452d479f9cc20a3a2f2c8570bc917de52d882d13a217da3ccc5d50de2073c2a785551bea1bb43cc479d8d1606e2147ce6b0a9239bc74384f302520a3c23647999cc218ec735879305291e5e65c85450d0a204c31c85928bbb18ec2a3c5470bb91d5e6cc8a5d0eae06e23c9ce6b0a911cfe2a48294880b333466b8a570efe1014397461b89ea186a2dccde10de237d43ca86ed1d0a397c73785b88afb39bc0948e870af916e631385b88e03)) (q (ReplayFast.packedGroup 6 0xf54528801f14ca142452c862114ae333401787f10c02298402886951d1a00945318a5b0c42295c49f81b70562182c4968857021e1fc453285090e9e10bc3b08561083606442c7856f0fbe051440e85bd01f20b7c11140258e9e10bc67c84590d7e1d8406f81bd18d631fc0a7858f0ade363426284930e1a00943968813096a11e42c98e170eca02fc29a855b0de21daa028ca5114b6003453187bd003e29643108a57005e298453283df07aa360c5f284f519721eec0a68a5f1bb233e40de845918d60c2c249828d096a0abc0288e8d00b637b415f80df1b1a1cb453182571cb639ac70b876c80b7007c5328a630f7a294452c862114ae00bc5308d8314be376465c8be509ea05343dd82e519f206f422c8c6b0616124c14684b5055e016c29f853b0c021fc466683df0ce20afc63f876101be13142c7856f0e0e204c70b8d8314ca298c1ef8a5f057e037c6c6852b00a23a3467c8507021e142452d812f00fe094425980750e621d642c9806509220ffc0d9405b8cc2298a028c0e914c900be52c87f114a629643ec86210dce06ba00fca5b001a2964528801f1c2e188453182571b061ef472d8be509ea32e43dd814d14ae33343f8875f07d600bc087860104f6215c250857509361594635802506161c14660851119ae157425a805b1b062f9427a8cb90f7633340a68a630f7a0034528801f14b2295c0178a5b14c21d7c3f8827b0c42159401287050a2215d4635830b1982335c2ae84b507d6126c25088570c02043c70b82571cb6146c0288a6314a2296431087bd001a007c0178a5b0aca15d4087892d018a1dec0aa816f0086094c4cc81f080a33a342ca8c7f1cd6131440984c11b1a1cb402884a114ae06a4281853280a3018412183270ef60c4c0ee810b006a15c418b81db00e208a4080805107be04ca038c57105c2298c28d810f04ae396c09c874300a20d0c1a283ab076a1a840c484e70ea5016e6eb82af00e23a342ca806118fe39ac1218327098a13ec01a8155031e204c06d804300b613042d58d8d0e0e37b440785d50de2018c6fa8de104a233e42c9407194ae18840178a5b14c215942ba84a10ebe043c0628155008603fc2c58a29145e01c44cc81f080e3296c42b83eb125a15e41f4820d114a10ec2e9406194b6215c39e83871366047c07e838f103a21e4341402f8aea294a00fcd8317ca13d465c87bb029a1ef40068a5b14a2296452f813700e20234635830b092614446608a6310ae18046ec8e5b003e01842bf83df0af631fc26287c1096a0abc01740618f7a296c0068a5114c2298c09b8a5914ae1d7c3f8827b0c42159452f8071011a043c28d809f048617e40858035088616741ce8060813f296c0068a5114be007c1678ded0f7a298c09b8a5914ae33346c18be509ea32e43dd814d00e20234635830b092614446608e8d10ae18046ec82571cb609647358c7f098a1f0425a82af1c2e33e43978d8d0e0e175437880631bea3784128846e805f3a3430082571b0632e47358e170e0233e43978706803f04dc5288a590c421ef452d800d14c6295c2b2875f0fe2297c038808d0942215c087800902be007c2bf83df085a168c34b81a3084a23442e986fb01ee1f4c3ef84630446172408d877a803f294452c8a570fe21d7c102815f0c1628c4006827d0b561ef452d8a63026e002413d86210aca297c038808d0942215c28d80a10b2e0bfc37d87df046603e401782430bf2110c00f402f8c1628c449f8a5b14c2298c42b810f14be146c3a6868302f20c6c08686c1081e0edc0c5802f01c203ec482848f096603340f5408d8942215c373809f0d3501c652c87bd14a22984531813714be18841ee8135090e0ab41d4814b00c3298c0878a5f0272146c52b87f10ebe1594038815d011a076c02881f300c2057c1708365076a0d0a0afc4a714ad052e2ba8a56826f294c52c8a510aea295a099c3450d41009608780250c72036a097ce5b14be37641678de10ee9047e52d892d119623240a283870296296c42b82851359046e234815481ff0f7428480ff044e0bd40ff81ad025d03a614b85430b36127206dca5b125a215c1c58201064e16f40c7882510ce016c082406d8c4201b2062c48d090e036a02dc67300b501ee33982dc80db1fc42e2405f8c420ec4251405b8b421a7202bc6ef080d007e531810f0fe2188422e858f0ade125401a80710a9a0b8a00dc4f519720534634830b0926157434382a4801b1ef45318a5d003e006c532850907be294452c862114c2295c02f810f073e102421f8441001a14fc3e38459008201b402d80570d9607dc2e382c90e320eb2006ca6314ca14241ef810f0812040c008849914ba1f1421182cb060207f420f813100aa00341bd80e880bf294452c8a570c421164529403994ca298c1ef8509085e017c36b401b803e006c3de8a5d0966298c01c810f14b229845288621018a186411d807b0ec2295c0f8860d0dfa058c08d873080f7296424c810f14ae07c42f786fd0df601ea08dc5310b1503a652e82630966298c15b83e300aa147c08f40c994b207c4518875f0dfa162a062ca630932043c1ef83c514ae027653185090932043c3e385ee8073294c52885cf14ad007e00d801f14c6299452887bd14ba296401c8a6107ca366c6c18cf917ca13d465c814d14ae188422c8c6b0616124c14687890f76) (ReplayFast.packedGroup 6 0x363427a814d09260a343968ccd19ae204c05686651bc214bc3dd81bd096a149404886f1039e366c52b8a5b019e39ec73e86031316115c735845507e6065c001879507761bb41ba40cf9b060c2c66084c50e5e363427a814d09260a343968ccd19ae204c05686651bc214bc3dd81bd096a149437882cf0105032e52b8a590c42116463587f114b6215c42e885f1c2e14cc3708611133a106c23e80d50fbe333465c8be50616330466b8d83005e33e4008860118fe131440980ad14ae29641588dd91bc213d40a68493051a1cbc6c6872d0cca1fc4310860b0a863a34564800d092e1b942a885830a5e1bc406586691cb1032e27a87bb037a05341858493051a12d466084c50e5e36343968525059e020a058c2b10c210246167852c810714b437685350f15018e52f892d105a0314508824d0c6a192423d8a5f0df605140ec8322805f296c00689bf14c229646c18be509ea32e43dd814d14ae33340318a5f1bae24b40178a5b00c6297c496800d105a295c4df8a6114b200440488a510c42020c031800d14c229640088a5701220bd4058408385ea14ac33483b304e6091c16380530cba0cf41b685050bb6037404185bf0dd21a0c07883f7020a1924331402f94ba36641ea88570bee0c64635870506161444660851d19ae0abc2ae8a5d005e0bd41398a5b14be20b4496812d1146229442b89bf0632094c6eb8cf90efe02d434a86691d1a39647358e1709f102d652f812b018a1d7c508863505e61b5411b402f94be296c4df882d0732215c49682b1055203f410484d906c600bc18188c50d51020e1378393008a020c04c83a502ca026a058ca5f14ae0ac40538a510c161fc43108a5b125a20b44df8423058e02c41b6885d10be1e1c01785db09e20374067809d03ca03ac082861706f203b447a863d084102c652d8a5f105a26fc21182c706da037405a85da8123296c52f892d105a26fc4a580c5142219fc04785ed14a218842b285390196217442f861080c7295c52d800d137e298452c80111b062f9427a8cb90f76053428682eb0122252c09580f71d1a02c452e8d990a460f5442b83cd0c5e14842d1857b0c0239ac39e8c6b029e1bf44ee8c7f098a330424984fd0f82144428a878908f229445fa806d0d1618843f881851c2e36342e8851301f637b42ad84670c0a0b3c3788e5900c637d46f08dd9125a1ce207dca510fe2188436986a7020d03be37e875f14b604ac4a589bf09d61b4c1198449028a281436a86090b920b141118a71083a04b449b863d0f3a245409240b181ee29645308091001a252c52b8a5b137e02c442b862f0a421c8c39e86fd112e220c341881f01dd02c60068a5914c2024407b80fb14aa296c05882eb0a1a295c4df801114a218842b2810d14c202440068a5901ee03ec52a8a570ebe004452887f104f618840818a5b016214344df8a310c16057c35b809f023609bc2f08445022e022c0a281e1103e042c2a6411b8022003452c8a61012203dc07d8a5514ae1d7c52887f104f6296c0588a310c161adc04f815f040a16ac310894b05d626fc08d8011001a2964530809101ee03ec52a8a5714a2296c058810310ba02441e3827902da15b408b838082371ecc39e86fd0da605e450283b30d821b0c3c8841b074e117c04681730a9a195c3db410d8a560f1c1d98279048e178c016856d0566045c04587b3028a01ac1a3881f009a1a0c16c815281df03bc528410b888e19cc20b40fb8522295a07bc3ef078d00be52f890d005d03a637383290bce1f8417e40e18dea051206dc85d10be269c29940c999722f9425e409f813e2952062ca5f0cfe122205aca5b14be24b441689bf0b7e11ac0f280f10d7a0de2053ca5b125a25344a780fd014b1e1c2c340a18b8a1ac204fc18b009a05fa04ec0a7016a031a046c0a5014e12ec063407f94a21a2c5fa8be51982050423f407598d60aec65c84050309004652d800d14a6004452c86e7040e2984351854300ea116452b40758ed21122008c075015e003452d8a530022297c13885b68023004428682e5058d01d60088a53001a29643ec807514c2024452f407594b6294c2c889d1041624b4327836714b624b44168a5313a21644327844f0bda1a8c2154039859e0742017c5f306f1004652c8a5314a215d452b400d94c61ef400f800d14ca00bc52984990022294452c862100721d840d6851914ae04c401f815708b900e60068038805f00bc3b08a5714b21f64528862108b901c6310845c80cb29643108458805f298c0068a650a120f7c29584b914c10036528802f0f7a298c00f806514a6385c5f284f519721eec0068d8519f206f40a682f709260a3425a83c91bae0abc24c8601021e31ac6608a590c42095c72d8a57199a0a440f8875f0082183463f86fd0df6061c262868d046a1c7439788130f863634383872d0a5a14d4335859f013a164c06483b90e8a39ac6f6855b0b71019652885cf14ad01865f28bf50ac6140202dc7290e6500be52f801f14a20f245298a590aea295a012c6210fb2056a006ca5114b218843de801f004a298c087800d1542183452b400d94a2003452c84a1003e0094017862114c612640878a570ebe0bfc028895502ae232414f87c30ef101461f58610805f0f2452f402594a2294c52c857514ad007e00687bd1cb6298c5f284f519721eec0a68a5b1b06))) (q (q (ReplayFast.packedGroup 6 0x398431d81cf051d034e52c8a510c421f640018a6514ae1d7c22e40c594be284411840a78de21df4053409d94b6297c49688c5142220b406980dd013a079205ac6f1014f073c1b0854680f701ec52840a5848e12cc219408394b624b4532842907d6029434640379bc2033c3788ded059e1efa017cded059e13da001c0030ec5001e0fb800680231bb41b085490be204a40e384ed1d0a19ec12b8e588007298452b80031bae00dc6cc8a5b14ba0f546c18be509ea32e43dd814d14be00342fb8c6b0616124c288851d055e330400887b90c0224b42eb88a5114626fc41682530732215c21c802f1592150c52c8cf91d1a1d041468c7f1cd607d43c484c50e5e36342e880830eca156c05380b50cd239640dd8e170331029e2ad8a5f1bae252c3348e590376385c0cc408390ae0aa415881450e9100de52c8a6114a200bc2a18a5b001a188401b8a550de60fb452b80cb129a194a01bca5701c637b40018dd700221804017862108b231ac0068a5b137e297c416892d0a862b2400780e10a560ecc123833d17ea366c67c80cb18fe1a2c5f28185019237846fa8d831b1a13d465c814d00fe1eb414687890ab61c1c3f887bb037a12d4157814300a612cc06c8e8d199a125c1b8803704de217428780331c2e014420b82e90cd219cc72c880f010500de6c1802f0c4211643458011001a296c4df800314be20b4496854301c62b2400780e10766091c5fa8be5019606146c68d9b19f213d465c814d00fe1eb414687890c0231ac63f80c90ab6375c3dd81bd096a0abc3b28ded199a125c1b881cf00a63a34374868313561be401b80a7018a192417f40a78cd239643138e6b012719a42f88e590f2a1d2a007c3b314b620b44df857f129a0fe4053800f153e046408b809314ae14ac123805307a21784299823f0666268401982c311521a0a071ca5914a2000c0178a5b14c2003402b8543137e036452b8a5b00ae297c496860b0162217417388c30aee23f447886450b95038652d84cd0a4102c60588a5880af297c05382b114ad000e5308a5114b600bc006800300ae150c52c8be509ea32e43dd8d8319f206f474682cf1bda053400880e3005e150c006805714b6038452a80cb14ad038e52e8d990a460f5442b8741079a14842d186010a3a31fc7358c6b029e27742628cc109261f0439787891b1a17443bb855b0eca2fd452d8a5d10ae0f546cc868b137e360c5f28a57199a11bc0cd8de306e237d40e780ed075e072c1b080e30e7d03b652d8ce319ca0f6418c87a90b9103860178543001a015c52d80e10196295a070c0030a5600bc52c86210a86003402b8a5b01c203b43f88a5681db0ecc123833f028626fc2908723112e102a070ca5b005e00344df80570a86296406c8be509ea32e43dd8d83005e33e40de814d18fe0634249828d096a3304008860114b2188452b845918d613143978d8d0e5a1494666881319ae1fc400182e50a5619741a683b3048e014c25981031bda14340068a5b04f202b424b86650ab6378c1b88df501c209bc42e80330dc21844080858f022e01ac18781d681c3296452b87f10a560ecc123833f02860b9402981030a86015c52d89bf13560384270875f08360332070ca5b137e015c2a189ab0df209e4123852b07663a3452c82e5059e143425c842f0ada396408b8145103e1a0c01b8e170105036637e885f135503363af8a5b0256091c29584b3137e01a41b483d10d6e0ccc5178a290db2054c16a811701c100de259860305d2013401b40578afe252c15f400394c2294452d800314ba0f546cc8be509ea32e43dd8d83005e33e40de851d029a2964291800d0a861d0463f818d09260a343c48479198239ac008860110ae3a34564850d137e03b452e893f14b62964250862110ae26fc2bf894b129a253c1af84b90c0e14c452b861708b21fc413e86e10a6606dc24a80d908fa106c4cd81790fbe015c36080f9019a1e941ad8683094a18a44ae812681db0f3429085a3070e1cf463584c50e5e36342e8866514b6296452e84a11c2e277467c850d14ae333407780ed14ba09f4048850d1bb2378406786f1039e14ac10783df1cb21e542a485f10252071c2768e850cf61e5c2d740ed856209a2001c50d001a000c2bf894b0a5612e2075c5510d91000e0178543001a296c52b80cb14aa294452b8003005e29643af87f10c1628c435b84d709c204fa001c00314a1032e52c86f306e61fec19483828007295c0178a590a86003452d80030de60fb419486128007295c0178a590fe218842a18a5b001a26fc06589b313561bf400187231106168c4ee85eb0d0619dc40f88270dc20d5c076847c800700bc52d8a59001a26fc2a180cb13561bf439e8e1700222f9427a8cb90f76360c67c81bd029a295c310845918d60c2c249828d096a33043008c7f098a1cbc6c6872d0a4a33344098cd70d163a345648d9b015a199404880031bb224b42df82b103b239ac0a2838f10760a9c5fa84971bc6033c37881cf01d619a472c4003805e33e452b8a590c42116463580110c0231fc34585431d1a2b2400140ed8dde28ac21d40eb9b06296c3ca87930be204a40e384ed1d0a19ec73d8e7d0c06154c22b83f2819f0b3c0d04003999a32e45f2830b1982335c6c184c5102602b46f08a57001a2fd424b8551000619a472c40039b060c2c66084c50e5e) (ReplayFast.packedGroup 6 0x19c295835900a61b7432e833d09060224359808105a5007e6f6854a802f153c01a400180021ffc001401194b6294c03e8516800b294c03e808c80032f9427a8cb90f76360c67c81bd14aa31fc0c68003003e0534249870d096a00046eb82af14be0f9c0318d9b0f1229746668cc119ae18b4296800d000a298452c80571d1a295c0d68aa71c2e1d84528868b0c42117403087d91cd602b45298c6b1bc218040d084970de215440e7801709ce004200bc2f504f214ac2b680170cb60bcc06040019cd62954001801f00c6294452b809d14b218843b08a610fe2064437e84df09ce02846ec80b100021042050cd8314aa2f9427a8c7f031a32e40a684930e1a366c3c48ccd1982335c67c8a510d1601843938d8d015a199452b800514b2188422c8c6b14a6180424b8de3019e29743dd81bd096a19b40488e170de2073c746800d0aa20b3c008409d8006007c53081ad00c6295404e8003003e295c528860b14b21fc40318a5d14aa1d8426d84e914621adc09f409d818209e42b64063801a000c52c876100c50236373876907b5018e528862114b626fc52b8a5101421fc4305893f083611745198a2b020e1f7c321824b0589001652a8003003e001452d8a5d14c2150c2cd8a59001a018c001801f14ae2a9c530854307de0bac32d800514ba296400687610119018e52f892d105a17dc5298359137e0a84154839900c61a52046ca510c420282002ca61003e295452c82d114a60f9404e8a5b001a298400f854300061d8452c8a5714aa166c05a82d114a626fc1ac813507de12b455382eb0f42196c52887f10c161d4422e86ef01b61adc24a81fb000a027c3cd808d1bb21ba432183b3082e0e4c37f83150292076a046ca610d2a007c52a8a6100061d8452c8a570b36003405a82d114a60f9472c8e17199a360c63f8cf90c0231ac2a1849719722f9427a818d1982335c2628813015a378c2a880eb029a124c3868d9b0f12037c6c68da30caa033c3788e5f0c7619ec3dd81bd096a19b404885350f2604d42568aa707de0bac32d8a510c161fc435b809f0dde00142cf87a108ba1f7c3728a5b01b6106c3458bf50dee07c44cf86fb0dfa035436983b30b0628143c88537011a0eec17d85550ab23a041e08255036a39ac1d0409d94b600345308a5900ae26fc52b8a510c421fc404e8694816b295c553876114b626fc05a8a5f00ae24b4158882d0bae0e6445082690412072205ac3ef14c2150c52b82eb0f42196c050ca5b10ae26fc52b8a5100da1fc4305893f08ba1bbc12584d8803f299452b800d14b217d429e40038ec6000c532801f0522295a00fca5b003e000c532800d129629644df80d917ca13d465c87bb029a3a346c18a5518fe063466084930a22028452e8d9907aa1484317856710ae16cc4ee851d1cd61bec5298c6b0c0213143e084fd0f1211e452b80ed0db603146ec811314be37b470b82cf0a52175405a877d0ba233e43bf40c594b626fc532811f0d3102d637880b5039e095c72c8102814f1fc43108a5b137e29944a58e8d1b061484391888d0b66277444b8e6b01da16642c9861f017e029a050c00314b2295c0068a51018e000c52c801f001a295c0628a5114b629943af80a10aea1a2c5f28bf5030a360c6c684f51972053452a8c7f031a124c66085630c021f0439687bb0a2212d42928765199a31ac6f68e17137e252c74682cf19f2034c2378dd90c2a02fc6f08799092e1a3c290888d0b66277407640c781a6297a062c00314ca296452b8a5b003e00344a589bf01b21a5c39281450a66294203eca530d46081a002ca510fe2188400280c7076601f2050c62105fa294a01ac1c30205007e52b800314b200d400f8a510c421f5c53287550fe211f203dca510c4201b439d85890d0a01ec27f893b128610ea041ca510fe218845328a111296028410480828167298452d8a5f105a2844496832f089a03743d584530d06163408280f3018a0df40598649096100d6001803514be296452b80d314a100d63b1803514a2296452b87f1000629943af8734806b295c01a8a5114b2000c069ca651422252c04186fb03e1016e50589cf04e900d607c8ded1c2e294434580d317ea2f940c280f10ba21df46ec8a5914ae297403682cf1b0613d4635830b099e32e424982a514a60b340d28d8d00b617540058511096a0abc29486f1039e295425581350fe2188453082e1000629943af8a5b1cd60d842a4812b0b1e042c74284f3025211b41e08e811cde397c72c83dd090e043c28d82150d9600d2078c0f91bda360c5f280d318d62fd4528868b14a637640c28d8d1c2e29543008c7f14b633e40f480bf0efa29840698a5301f2333452c8cf9048e0b3c6f68d8317ca13d4635830b099e32e42498bf514a21a2c15282cd034a06146c6805b0baa002c28884b5055e14a470b86f1039e29543008c7f05c2295c0018a5b1cd60d8403384970a9e155407840679c2e1bc40e78e6b06c215245308a5100da39ac2558a53026a1fc43108a650ebe04ac2c7810b1d0a13cc094846d07823a047378e5f1cb20f74243810f00ce0e3401ac03506ed042e5288e7b1cfa180c233898b12861902081ce5f0c761e4c2778e6b0af903e60018a5914ae29942fa853c81ef29940f887250d2e0512019ca5d1cf6197c20a83b3006503c6730828e81df0bf432840e38de2)) (q (ReplayFast.packedGroup 6 0x252c50886b880af0f7c15e8193043e0e2420f82168023294402b8a65001a252c52c801101ee295a02bc05714be004453288c514a2097452c80d108c1015e52c800114ca015c52883c914a618843aa82fc80af00440c18a5880a739ec73e85450c06262c22a819705b5013600e85d880870cdc3838d9b06fe3612001ccb914aa2f9427a8c7f031a33045fa8563000500c63f780310f7100be0a0861a80230044532829114ad00465288a590ec600440068a5714ca1d7c1f581f1012e0512008ca5914a2188452a8a65000200440178a5114ca173c52b402f94c2005e529810f14be146c1e585710c1a295a008ca611cb2004452a8a5900a6299452b800114a6122c09a87630ae6297c1cd862b05c200344a58a510c421d7c3f881f10aca26644cf89a7069e080c08081c5063e04841b684350cea05bc06b870b145e28a408880dd01ce297402f815506ae192c08288b301ea010c571847480233a3452b800114aa29643b18a5f073618ac1678ded1bb22f94528868b09ea31fc0c68cb919822fd42b18cf90006133c0a88493051a12dc157852900a6294c3008c6b03d2363c2af80110376003400b8a6514a2188417f87df0fe2297c1708e6b00da042c70b8700802f29746cd8713077a01346f0859f1bea00bc6668181002d014e5288a5914ca15d452b40359bda378431b8df506421bb2011ca5d1b32160200fc6591276049200cca510ffa17fc2e282670bd100060008a51033e295a008cded059e1752007c3610a92015c002c5f109da1dc2001c7470c020cb2000c0030ec2295c00f8003002229940d6800114c2003c52e83b305ea014c123852b067a026400c80b90136059432e81ab0bc2001413c82110ada075c05b808501820c441c8853b0749007e3fd8a548023003c0068a59000a000c3b08a510836000452e824714c20ecc4a58a1104fe1dcc19e814314ae034c3f8829103e206ac1e984e9019a2952002c00114be0b3c53082e11bb2003c52e82470766366c01a8e8d17ca13d465c87bb1b0633e40de8a591c2e37b40a680030ec229445fa868b0c42004452c8a510c421a2c5fa800114be0b3c6ec800f1b3600d47468be509ea32e43dd8d8319f206f470b8ded029a0034001876114b6252c074800518d601fc3c782a50f5a01d41468d8d0e0e12d43c485250a16295c1488ccd14aa31fc166860108de008c0568de30f31004653281ab035a14ac0298a57199a17842ef845d01321f6410c801918d6037c249870d01720a942688d8d0e0e12d43c480ad0a4a142c2ea86f1039e02f426f87ff14aa09e420881d7016e01dc1c8400f97ca13d465c87bb1b0633e40de814d001a007c2fb8c6b0616124c14684b514b200d40088a5b125a39ac42b83d5137e3a3470b8a61000237b40018a5117ea1e3c34580751b1a1cb42928765001e366429185d10c02156c37881cf14ae33343a0831900f631fc3478541028e11c41b0829480af3a14743804984ae1e02007ca5b105a24b44df80e10afe252c0608a6509c61ffc0078a54803f000452f82cf1bda296c0068a59006a1d040248dd919f22f9427a8cb9029a295463f818d09260a340fa85d507aa1eec6c181bd1b32147415785291c2e1bc40e78e6b1d1a000c3b08a5117ea1a2c3108a5708ba1f645298c6b030a180406480e50efa066c1b0801f0e7d0126000824714be0b3c6ec803514b6215c00689bf17ca13d465c87bb1b0633e40de8a591c2e29846f6814d00061d845288bf50d16188452b8ccd0fe211743ec821914a631ac249878f09a20a3403a84b51b1a1c1c157850b0baa01240a185df068a14ac1a880a680931204323864307d2221443f8240806b2964001876114a200d43fb8734806b298434a8049006a29745288a59001a000c52a827914ae0fac06986230e5620a2024ca5914a2000c3b080490fee1cd2024ca61000200d40b38a5d0952091c0018a5518fe295c666804903560fbc29586dd00d20cca024cd831b3633e45f284f51972053452882f709260a343c480011982335c5fa868b0ac614043938d8d015a156c6ec87bb037a12d41578ded0e0e142c70b86f1039e39ac3be836114b21884001876105fa1e7c5298c6b003e180424b403597ca13d465c87bb1b0633e40de814d009201fc3d6828d096a296452886210d162fd453080010d2a000c01a84e714b6385c006876105460bf452a8c7f030a31ac3008d8d01ca1cb429280bf0eca156c02b8a610d2a296c1518a551c2e37b41238a5701061c0c52f877d00cd015e52b819b010611c400f80e280932964001876114a603ba01aca610d2a29640068a5b054631fc7358a5914a2295c3f8806d14b60f545f284f519721eec6c18cf9037a00d46cc851d029a148c53080010d2a0bdc249828d0f1211e4310868b17ea003402d8e1700061d8417e870314a631ac0c286011b1a17443b280e50ab6066c3788471039e0d842a4804901fe396472f8e6f1d0e015c4968a110bc90126041804880af385c5308a5f003e042c0dc4049803e1e7a01accf917ca13d465c814d14c2000434a8a5b14b200341518a5518fe0634249828d1982000c3b0827704be295c38187af05fa31ac2628a530c021d1c6c18d8d0e5a26fc42b8319199a204c2c980bf0ab61eec0de84b50a4a1d9424e83b3045e01244a582471c2e2944036868f0fe2170c23880b30246) (q (ReplayFast.packedGroup 6 0x2f943458cf918d606fc01a84f5005e133c65c8493051a007c6cd833702a212dc006807f048e14ac52f800102f639ac13183b3159219a472c803b0c160f9c37286eb1c2e14d4009848f01aa20d42c187870a823614028802080271f7c3e98a550de6294431080110a56297c00084310c32047402e83250472105c17788f7002500ee52c86f31b36375c52f8e6b1bda019c020848f106a1e1c6c28e170c1e14d4404801c8067071c0368e7b082600ca010c60f025220240e381a10d8e01b2009c6470c7e0cd2003ca5114b218840128465003e294c3f8807f000e298400884df09961374259800d048e14ac52f800104c60ecc39082790a7614fc160805d0ada079c01e81e10026023c01d833d069218cc48788f70669001e5288a590c420094529801f14c201fc12380110a5612cc218811d00d2294431087f10002098c1d98721159214ec29f82c10d4a01740bb816303ce18cc2e088ff0cf21d440438007059100766fa804d0a5e007401086f105d21e54313807500da1dc2026cdf50a5e1bc43ca854900a204a40e3806d00ee180c3fa85fa803f33e45f284f514a21a2c5fa802f099e00442328cb909260a340a88a590c42009463581bf006a12dc529800d0fe201fc123852b1bae297c000817b1cd6017c5308309003e00c463f82630766385c259860103d2018408980531bda178c19e80410c3e050c240867301020f7c72c85350a82014409481c700da1e5437885d506ba0134407408189660ecc123852b07a201a4040405394b20aa402940818966098c32e85e3043901fe530801100fe0fbc2a180c080ff29440cf8a5914ba003402f800480f7014437881b50f2a01b40e340779d0e1e0a03ace85057101b6742878280c3363c39640519d1a17c2020c2af0a1500e615d87ac806f20643d64017802e101201ac07514a5009622c8a5880471b1452a401f80da294200bc02f07f50016528819f000a297400b8a59001a002200bc01714b100265288621027a169c00487f10ebe182c49f894b03e20bfc37d828301f616d41a585b2802f29840128bf514a21a2c5f28c7f098e13d401784cf07f61eb452a8005001a297426a8a530c021f040c2800b0072008c6cc836f18d600443a787f100da18842958e8d1cd6000467c81f105fe07a437d86fd0fbe030c00f810b1bb2005c72c8e17006d0096002800d14ba00443a7852b14be19fc007ca5f1422252c3af82f3145228bc52883eb0c4207c417f841b0df605143ef834b0146208c2d9824908ee003c11b401f94a2188417f87df0ebe252c50883eb05e601441a58a2f1452028c2d9843b04921964493893b0b960ff41a0887b06a6007a00dca510fe218843af84e51296297c33f8a1107d60bcc0c88a2f14520bfc37d81450fbe0d2c05188230b66092423b843b001f196449d891f0682172a002ca51033e2944345800519f2000a002c02500362f9427a8bf514a21a2c01784cf18fe131c1fd87ad000a1c34011400580ee00940068cb91c2e2f9427a8bf514a21a2c01784cf18fe131c1fd87ad14aa3a346cc8a5d000201ec52c8cf914a631ac13e828d0c020dbc0f480c30a2602440028dd905520182002ca5114ba01b43428a5514a618043108c6b18fe1a2c5fa8e6b00022f946f080cf0de2073c007854101d6001474287951cb2010466688050ead006e65c8be509ea2fd4528868b005e133c63f84c707f61eb452a8a5d001600d401c8cfb04fa006a03bca5114ba009452f800d05522964310813d0b4e02c2030ca5900a70ac403b40398382106201ac28d02a2106200dc7c10d5e1804402801a804b00442958a6105ea01fc0c983df1cb237b40068cb91c2e2f9427a8bf514a21a2c01784cf18fe131c1fd87ad14aa3a346cc8a5d1cd6000452c8cf900060a340a8836f096e008c012876100e233343ec8a5318d618040f48d8f0186156c28986f10a16073c00780bd006a11c46eb8053007100d66cc8be509ea2fd4528868b005e133c63f84c707f61eb467c828d00060dbc65c8a551cd600045298c6b0c0207a46c780c30ab600d4378800e804b2f9427a8bf514a21a2c01784cf18fe131c1fd87ad19f20a3465c8151000612dc0118d9906de297452c806d002214ac53082f500fe064c1ef8e591bda003470b8a551d1a39ac000825b06d6297c6eb836d05f2142c29a808114a229640368e591d1a39ac03089c1004a05f434286ab06560742040ca5318d618040f48d8f0186156c6f086f11bea003c3ca86ed0a9217f4333829a80ff004453082f50a5637b40068cb91c2e2f9427a8bf514a21a2c01784cf18fe131c1fd87ad14aa3a346cc8a5d1cd6000403d8a5919f2294c63581850c421fc414681510c0207a41b784b70046363c06185130ab6142c37881cf001e11c43be80810ec2137c2b7858f199a1d5c01a8ce304da375c0d8878d00fd0206735800d001e11c4528801105ea32e43458bf517ca19a472c87950a92024c6668052806f144c01b407f85d215042f88129038e13b474287951cb208ac24c876680fb079c33e810903c501ee52c84590c4a0f3203bca59028a24fc3f8860b0c4218440d780950b4e04ec321866e802b0afc00a882880cf155c35240638f6a297a030c7d90c420e14370845c80bf1bcc264886300bd00c60068a550ff61d743d3803080bf1ec452c403194aa00c4264405b8cfe) (ReplayFast.packedGroup 6 0xa5714c2000400280030022294452c87f10016294c135829114a900160098011000e0bac0018a51000229640cf800505221fc4310875f0aea01c4006826314aa294c0fd850d096609ec007860b1462002435b809f002a13a402c806f03de074c34082b50672112a00aca310966294430586b706d1003e52a8263001d004e528819f001a001c0018a510022000452c8005052215d402d826314aa294c007c01707661384011876e800f2944003819f0019001e0018a510022000452c87f1000e004c00783ef04ca165a007ca5f0026000c52c875f14a218843f88a11002219fc00082910aea252c02d845d14aa294c501856f14c212cc298801705ea0ecc13184d309d2003c2e686a48027296452887f10022000453080050016294c13587b880170efc52c400580060a4400240078006296452f80110002135c270822700362984148805b14ba005c52a400380061a545304003800e000403f8717000600340cf8a508007001c001801500fd000e530801105ea294400187fd002601e40058a5f00fe2984003801d003e000c00c8012803f270452f86df14b20b5c3ec87610d3e108c1b6871b0c3a0414355817d0e2a1614370401d8002098c38883b3004d002e003807f002a298400882f514a2067c5f284f514a21a2c5fa802f099e31ac01c800b0006294c65c807f000e1ff40098a5f14c200041318079003a00ac00f81c1053a1c2400881bf1b360f9c6eb8a5919f200d419b86eb00420174014402180061bcc70b8a510ffa004c03c860b0dca0a746cd800100fe297c530826307ce375c003817b050e18cc2e086570e3e0e4c4a086850746008401283310c7e23b419a402984c60ecc0b0839304260a24014402b94be02a405583b300c6009e0238392804b297c158835f08460b1c1b681d5041203f4116882312161a4406e402194a200447358001022a0fb402b8d851cb2183c29a88090a82068403d401d8006004c00cca5f118629443fe88f711f218cc2d28a5903b21b8435d84c28027001c03f8015004a004a00ac011000202bc530826302e1004e5308a51033e004417a800704e6007463e800114a60e7c0608cb90a5601fc12383b3067a050c2f1865d04c62f9427a8a510d162fd401784cf18d600e40df8ded0006375c52f817b1cd6296467c86f3051a004c0a884b70086010400a86f314a21ff412785ad13c20064240887f1286222449d88910e3e02ec4d7882b124212144c28690802b366c70b817107260114016856d095e009c01587370426086c0ca819d0029007600380c1002201fc0018001003a000c0088a5314b21bcc03f84b3000e03041fa852b048e0bd41d9833d02860004131824f13c2011444489af026215b424f8055007e056412282c2803b12cc1d982f504c6091c0b48721005a08440ba821b0729005e17a8080802b07a403081130baa1bc40e7880b101237d437683610a92014400e81b480072944001806514a5000e528803318fe158c5f28a510d162fd401784f5099e2954300803714be00841f3807f0966375c000817b0016296467c84650c420a340018025038212dc635801700c2044c3758a5f07ce000403f8a6104c6385c6eb800702f60044735824705ea0ecc060839307be396429a80311b360b04405829310120c340d08551002900ce0cf800c8063294452c87f105521c3c2d480b08043000403f8a6104c629542598007002214ac12382f5076605c404085e9009615b402a802b004a0b0c529864d07e1001e00880070a86298200fc1bf054a10341eb855c800f001c53040158de21bb400f40078062376403f8011000e0b941678cf917ca13d4528868b17ea00bc26784651972124c146815114b218840128c6b037e00d425b8a530a1a0034735800104c60ecc1cd853b0a7e18ac2018195002a15fc1ef84df1cb200cc52a8c7d00be1bcc065804301ca366c6c2830d0dd6202c25f8551019e07340dd801f1c2e03aa00ac3b30002098c123801104c20afc00a87ff035a295409884b3004100ce123852b0a1a12cc2ec810902320294228807303be05ac04582c903da15b2018ca6100fe091c008800705ca14ac5288a590c42009452984650a1a0034000826307660e6c29d853f007615fc26f8031002214fc29d8a5114b218840128a5308ca14340068001084e00cc02f8053004500c652a80310de6032c1aa807d079e0b0415583e106220c5c0d3834900d6013a01dc011000e0b945288465001a01fc00082bf002a1ffc52a827900a60202019c4b30766098c12382c104f2079c01e856c804712cc1d98263048e0b9429582610cba178c025834d0ada04c4010c5d900aa008a003c0070022150c530401794aa31fc00b401f86c215240288129003b071c036804900ed005e30081e8802732e400b832c800f01fc0088dd714be00040bd8be509ea29443458bf5005e133c7358a5919f211943f8862119720034012849302a231ac14681bf006a12dc00f8d9b066e001c52a87ff14c2098c56480130cd215fc72c80cb1b0a183c404801d07ce01e437581a11c2e06ec37887950a9201440198128803b19a472c8dd714be39ac6f680411bea14bc0dd8e170039004e52c8a510c421fc40038a550de606bc3ef87d300221fec3ae875b0ffe375c012846517ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084004000000000000002000000000000080008000000460000050000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084004000000000000002000000000000080008000000460000050000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084004000000000000002000000000000080008000000460000050000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 30, 53, 54, 58, 87, 103, 157, 218, 230, 235, 250] 0x400084004000000000000002000000000000080008000000460000050000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
