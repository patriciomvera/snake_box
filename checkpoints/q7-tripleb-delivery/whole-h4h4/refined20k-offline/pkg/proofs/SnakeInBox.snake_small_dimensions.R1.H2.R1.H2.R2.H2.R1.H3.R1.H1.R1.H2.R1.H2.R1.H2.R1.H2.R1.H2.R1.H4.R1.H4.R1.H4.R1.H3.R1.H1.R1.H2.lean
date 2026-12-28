import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023e440879)) (.fork (leaf 0x15e29c4782f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10f195) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613425843) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1be35c678c7)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e859) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x5b036)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846f8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a31461845)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e470881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xce19431823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec578ab)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1141d9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c45788f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21b43284d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1101a1) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c658c3)) (.fork (leaf 0xee19c31847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc48831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1ca19422825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431823) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043c841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1a433863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c62cc51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb8d6a236)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c31847) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61bc3582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c668cb)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842c851) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a433849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023846e8d1)) (.fork (leaf 0x19a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xea19431845) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda19426845)) (.fork (leaf 0x1da2f45688d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61ac2582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1da3ac728e3)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1762b45582b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1161f7)) (.fork (leaf 0x17a2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2022043e841) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb7d68236)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10e1ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c4568a5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c32863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x12781e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x79072)) (.fork (leaf 0x1c22844e821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2781f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1131a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xf21a433865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x114197) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32835) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4f01e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619431823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61b43584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da39471865)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb9d6c236)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da39462865)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c668cb)) (.fork (leaf 0xee1bc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631461883)) (.fork (leaf 0xd619c31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x115195) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1a233c668cb)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c428831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22644b889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43582d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba15426845)) (.fork (leaf 0x1da2c45682d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c460881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043f841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1de3ac578ab)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1622bc4782f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x10e1d1)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc778df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6785f)) (.fork (leaf 0x13224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1de3ac678cb)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc568ab)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1131c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2c45788f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43584d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x73066)) (.fork (leaf 0x1822844e821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13a2344580d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a433865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x110197) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x87)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d1df)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb155b2b4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431843) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb956b236)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1da3ac668cb)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10218428821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0x123896))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432835) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x6704e)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x134838))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b44682d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728e3)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c861) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5588f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b826))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629c51883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb8569236)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xce19431843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12789e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac568ab)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c45782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842f85d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c32849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4778b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x116a2b)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb255d2b8)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61b43582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xba56d236)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a42cd450395be208439985028a3b151c5764511909a22a2283c9a70cfa1ae2281cadf0bea29043ad44ff857a0adc11644f388da11d405f849f046112ce16484b289c7058c24644df873e0e6c11844d791ba235c12144d5885a153a267c5830a8513364dd89c315f112e64a984b8897b0d641ad822c83d307a449184b992ae090a259c2c1045912c65708583015e084a257c11b023a08c2256caa31526152a255c5850a8512a62a184a786aa0d4c11644a595c2087459f8218890b234457341e995d2247c0f4892288f30d141a0822c864b23d4192441d881e1074234c8f5131d119618783150461118e7cc8fa885df0bbc6fd446185de37e2226c2ef1bed112e1778df4884f0bbc6f9428b85163442212c28b1a1d108e1458d0c88430a2c685441985163422151c2a31a0510361518d0088030a8c67f43fb854633f21fcc2a319f50a9e1538ce487c70a9c67143cf854e33821e3c2a719bd0f0e1538cdc8777040c66a43b5858e31fa1d9c2c718f90ec61638c7a87070b1c63c438182d23172157c2af18990dfe1578c4a85630ac461f42df856230f2152cc2f05be0a94610437d85be30721bccadb10d10dde56d871886a32b6c32c434995ae18fa1a3cadd016a10540864333921a0c964e0898886430d3c11642f7853a0c0217ac7970e0e1d82179c11115b90bbe6f780011be10b2e56e8ae700b60c24036811080632b74086803102250ace4fb89f9045d0ab657282e500d20bb2155cc5518ae028631e80a115d102e632b80b915c10a9e66c825b19b50a8e67b8cf902cb1c5c570816515d50a866738b3719d10a2e68282611a0d0a1633f8ae282d733146618b2f193104066568101195d040e0818cbf195a32bc13d810305520b1c65f816b18de31fc6488103058e05a465f816b198232946538c99191a31f41778c6c84f7320c5968c8482d732bc6568c651646319a081c2f302060b1c64082a918e60acc63182af18a605ac14582a105460a9c142827b1f4e3e945f1427b84f62fc2142c28517fd0a9e1558c0885470a9c60b42a18546309a145c28b186d05ae1568c4482070b1c1548169055e0ac464a8c971906321463f8c6f18e231946338c5f189a30fc08182a50542307c6108c1b181e05ac6064103985e30a4615810305950bce16382a902d232a46558c9905c2324463f8c7105df317462a8b1b18ad0b8664c8c831652321216fc2df1816093c60642df8542303a165c6cb15b90b1e63a825f18ed0aa60b482b318c105a616382cb05520a941508c31186630ac60f8c211836303c0b48c0c85970ac462042c7855e313a159c2b305620ab462142b3855e3142158cc3904ba30ea157cc4704a63122156c28b055230d2145c2a305163092151c2a705463052153c2ab054e301a155c2ab055a3e947d18be0855b09ec5f742ab850a2ff2154c28b054a308a145c2a30516304a151c2a705463012153c2a705523e8c7d08bde855309ec5f642a7850a2fea152c28b05423042145c2a30516300a151c2a3054a3e847cf8bdc854b09ec5f542a3850a2fe2150c28b18020a841518f9d1f362f62151c27b17cd0a861428bf485170a2c1508f9f1f3a2f6a150c27b17d10a2e5fb828595b22fca13dcad517c9002e0048b85001509ae0048b83001509a60048b810015099e0048b7f001509960048b730015098e0048b510015001e0028b09000d09860028b07000d097e0028b05000d09760028b03000d00060008b010005096e0008aff0005094e0008afd0005093e0008afb0005090e56d8ad715e908c656c8ad515e508be56b8adb15e108b656a8ad915dd08a6563800a841f2b0c0054209956e002a103ca6300150816530800a83f7279c00541e990ea001a0f1c873000d0786438800683bf21bc00341c79092000a0dec841000506ae391800683531c7c00341a78df2000a0d2c6f50005068e332800683271984003418d8c5a000a0c1c627000505e6312800282ef188c00341758c42001a0b9c61f000d05c630e800682df185c003416d8c2a001a0b5c5d9000505a62eb800282cf001c2ea800482ab001c2e9800482a7001c2e780048283001c2e68004827f001c2e580048277000c2e480008273000c2e38000826f000c2e28000826b000c2e180008267000c2e080008263000c2df8000825f16bc00441298b2e0022083c593001103fe28f800881e70acc00240ef85620012076c2af000903ae155800481cf0aa400240e5854e0012071c2a5000903861518004819b0a8400240cb84d60002064c2650001031e1318008818b098400440c382f20012060c177000902fe0b98004817705b400240a582d6001204cc1690009024e0b38004811704ec000408782720002042c1370001020e06680048103032c002407f8192001203dc0c7000901e6062800480ef030c002407581820012039c0bf000901c605d800480df01ec002406d80f20012035c077000901a603a800480ab01cc002404f80e20012026c06f000900ce0368004806301ac002402f80d20012016c031000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x23f4267c4cf15d91a4613f849f08e11a0657080b50923162c10943bb8e5e1cdc11743b390722b8a0e3c1c715d90c1e1838ae687031d1c3a4822e864f124457542e18a2e1a02163c24f0bc10aa63a1873b045d0a9e5728a391161022e04580cb04590a8e48188ff045d045e56e82f31642045a150ca3913e21a82145c39d07322bda0b4ce63064e3992081c98d179a2622080c2a10e220a2c15182af19ea0a9c1d98381020605a415482c719aa330c66b8c8305c204046428cc50d22315a080cc5d18e204046428c83198a330c6328c6701fa1b1456e410198fe31b463e8c93194a040465d4381870232341dd816b19410ece1dd816b0766329465e810319ad1c463828d1e854334cc69887111a420a846914711855e33c4206842507c71c1468e42af87c61c441d88cbd055e0ecc653471199a60ec465b8cad195e33446628b3119850ec61578ca319420b84158c2a519110abe1528381191d0a961d887110e260abc158870f05491c4e1558c5a8e231bec635470f8e1e2b74615861118511c3e61480671855098e6f082631bc51c3670d80071c391c2e3858add1dca106c771470b9dc600dc772456d9e7a13ec79f455f8ada3da42af8f668adb15b457647079f1209ac7c543b59f22002c7c943b38702324c1da86fb055231ba1c0c3b30e0e0aac1c047078df631b2382cd1315c61d2c68a47039c1e2bac14f8e0c8e03088c0fa86ff81362684574421384262b8237ec42b09e51bee63280b718cd1be66618cc50dd21b9c12146f795ca269c37ac5e911511bb6121825f04611bae14b82cf04d91b8e2f787628dab000415f86d48db728fc51246d584ee09b2368c66f0bce1782367c9df10d91b363c781a902ee090a365cae90d962f3c49246cb923a2ba20d4c78b03521e3a364c335065a08c2315cae10b1618ac363cae1014a1afe05682308c572b840ad862a8d633acc75a83a112d62ba21bbc78b0f1e05940d483768d5b072c0ca432186960c8210ec21d15c11aae038807303e51a96041807b03e51a865128bb3145915262a48aec8d3720d4369469595ce1194118869380b6148a071c38b01c60e42340c29d091919fe4f689ef045d19b63ae8ade8cd72b9c20a866980c20c02333c73515c519964048ae28cc72b7436b81930dc6090a324cae5043e088411282310652192457b4661839a073c116465f95ca0bb4156847508da03bc05f82308cb320941248ade8caf2c740fb465595be060456f814903660672329c221029207e2327c4af0462011c07d464d82c2084a324cae509c20cac1764647839e0222322c4e9086e11b231fc49f094208c231ecae7060e0c2c589803715b918e647688ef048518d6574885b133a2404547862c8c632ba44918bbf1249064e56e86d703261b4a317c46505cd18b648f8ae88c57088410d40a5842608640528629844608c2313c4b9071a18964b3896d048510ce57584331445188e0f98b1703ed13ee27d8a4315c918860a585708c3f0a74573461d95d60a5424f8497167a124230dc2610942052c0e1817a8b8b0cec2e24613937a271c57c406780ce184c5734619852a0e9c1c645b98b0a16e230bc6eb0dda2be229fc099046100e648c853e80532b8c3e8402780722b7c2c98039004e182c56f402795ba013c012802705e600a408b461590422b8a305cae30cfa20843938839101117ee48b898a83072b8c41081828bbb19dc48c898a8adb3d9c7b4856d152a2ba22ecc7f30fe22be22e1c50b0b85175e57187c88bab27dc51245d390a217462b5836a8b9f0c1457345cd9a9a358a2e4cd97044e36622e3c9c91329170e14e830c8b7f21344924115822a2b722dec92715d1155e21a855684cf3d441338f528b6b269c2bd43a19d660e8475a45b3822e2b72088c33b0a8d02e656e8b1f022102de05b80b915b916667438e9a8aef3bbc1328ef0882f295c517403d9ee600f20d2c43f0a8500a62e180370051060e57186710e4e1502084c5b51ef900f62da8f7a807716f4574403793ae105c573402980722b7c01d8ae51482170c014883515c500a601c8adf00521cac2e180b9021200dc2e4803d049e16642e68ae70aee1d742d984070ce62644514818303490e1e21685be8053170c05c81090b9e0094014806915d60e1c2e341c78a9a2d2c2a141a5838e06922e7c59715c5172634a869b0b922e3436d45cb95be20842e545cd8d261a6436c45cb8e6606ae56f875d03561d6a2e4c6950d361b6201bc03915be00ec5728037007a141c571459993ae183c2cc45c795ce142c18345c58ab6151a2e1cb2115b917062b085488b7f2bb42c185568b7b0dbc5ab837089473c8c2518f248b772b7c3b587770eb915b67b3856d1ed116e60e8854e8b6f2b9445445b59eee09a47bc45998b322b722d9cadd0ee21db42cc45af94821ccc513459795ba183c2cb459b8fa61f4411745998da62e7436a459795ba20d433886d28b2b208433886b88b271cac2c7cae3104220d42bfc671101115f63958a2e8af719cc2bcc9c9131915de56f875b17561d620d2c1a5045d15ce5528aab15f115c62388b5708e5155e57681d10aad159657388ca8a0f208428341e983d22ba22abc55d0a9515562498b5d0929154648689c11325150641a88088a7f245c117452d94821cac292ca57144d148e573830916b60c12184c30915cd14863e48aec8a3f) (ReplayFast.packedGroup 6 0xa96152880c85bf0a9465982df0e0e332a1fcc2a507f215b465a426784ce157a402c8050abd2026133880890bf201440448579e3e3cba428cf211e59212e78f8f2c90933c1478948479e0a3c42422ced30e1d21067588ec4907f3abc762483b9d623b0a41cceaf1d8520a67438e9c904b397c73a48239cc239d240fce611ced20762268e4885df36fc17748199b820bba40acd951b51204e6ca8daa902335ac6be41018202356a407c1011ab1203665983f8854b20341528c8a901b321c64f43b59f020ed2212cf7f076910367c08f8487c73dfc7c240d781ae350a1bec0d71a81040606b81011a890abe1be8d2a81af20341f18425081a035c1578cf2901b0df4697480b86fa34b21dacf83076904267ba81088abf3d942af48099ec6157a3bccf610ef1201e7af877884cf3cec13348059e72099a3eecf370fb91f6679a87dc8f9b3ccc3ec470f9dc21f32385cedf0e1d15de76e85770e163ba22bbc5771de91fde75087f39d1a1fc673e87ef9cce1fb672887eb8e1a38ea226ce0b0899108e70484228837381c20d474b9c060fea386c2630e961c0e3868e010e063842386c70d1c3d1d2e7158e2c85df374417743c79b9e0f1a1c1cdcd0705109e6e4837e84c71fa421382631b8e1d2c6eb426384c637923f4cdb10fcf366c3f2cd850fc735bc3f0cd610fbf352c382cd3708330f0c69243f999920b7a1e1c7070e0a10641fc8ceb198e0f0a382c7051a2d1c1e658856d990e326a155cc1b0555118e60c82aa876b118c1da87071f1d0ed61da8f9688c7118c2b687071f1915b61da8f9484cf099c7a7856d1e89099e1338f588fbb1f747a6856d1e851f761338f568fb31f647a5856d1e811f661338f548f9b1f343858eec8f9b15dc77c470f8e1e1c2c775470f8aee3bda37dc6fb0e163b9a37dc5771de51136226846188c21c0c70c44618e1a389a226ce2b1c69108e211844b88961c0c70b444b8e1a3892211ce2b1c65106e20d842188421c0c70a44218e1a388a20dce2b1c610fee1fd840188021c0c70944018e1a38821fdce2b1c5d0bbe17783fb0e96377a1fdc2631bd90f1e23083c70e9637721e3c2631bd50e0e22683830e96376a1c1c2631bd10dfe225837f0e9637621bfc2631bcd0df61be842301ae33bc200437d8e0a346a16fc2df08420fec1e38cec85bf1c1468c42ab87061bec155837f05be0df43874037806e106c56e46d1877608bc30486d0814b029457044a995da1604254473795da1614254464784a602bc32346b19d663ad435887368e6b2bac2c087348dd7000437547c384b610c40a2813c8dc72b7c3cd86e28f83094c06880af0111195e11081490cae194a2e2c5c515d91efe5578ae11562193457546ad849e1b4230fcadf00921ab224bcaeb14b2295c30f84968f6b094c05980888f67094c323462189421882136c00104ee10bc13647af80162b3217ac2f515bd1eb616182bb06662b9a1abcaed06ae12aa372ccc50dca330a360c39516420e3a2a5c6bb17261b020cdc98b174a264a0cccadf03322ccc0cd454795da152c5b78546817302e408a40cf84be033a3d3c54b15d9150e2a18aec8a9b1534576448d891a2baa1b5c36b15d11e8e000884a8b5709a455e426b84d616aa3d0c92115d11e7e000826c86a302dc1a8479d92462ba23ccc8b115c91e4e4578ae48f23233c573478d84b604f21b4c36915d10db61b68ae886df0dbc574437386e62ba2214c26508510dc61b88ae88f13094c04442e585ca2b923c3c24f00690b8e1718ae4891f123c5754777892e2baa24ac49515d5124e2498aea82f709840bd419f833e2b7a03ec25d00f906560ca8ade8ec3066c56f419d833a2b7a10bc21715c1086610c8ae0842b0854570421b84362b82181c30315cd0bb61768ae485d70bac57242e785ce2b923adc76115bd1b763ad8ade8db309ac564430b86162b9a180c30115cd1b5e53f8aec821f043c56e410d821a2b722a2c54515d91b4e36c8adc8b631b7456e43cf8da62b721d8c6d715b90ac600585b081af0f3c06b8ccd02d6330c6628ccf0dca32bc6598c9d056209ee64182851909035e3bb83b1195e32b413d83b1195a1ddc06b82b1193e321c1c186fb05560dfc16f870f06fa30645868c1a84f7326464e827b0561035e64180d71909065e0cb8ade8f0b268433e898a8f030b3c16a822c8eff2bac2c58aeb02c60b823bec0df01ba08b23bdcd470f3e352221cc4390459044e0898adc8bc3093c30685e08e1f1c3c61643b1876232da2afc55f1ed91de62af8f6a8eef0ec465c42ab8556316237dc6fb18d11dd60c2818706411dce572804900de0b9a324c22304422b94118827f0c920bb23b8c2c305721c54511476f95c202d412a82128edb22ac572476b9e8e3d2428c8aea8ed307d459c81f88a0b14542828af68ecf216c4934763829a030c0fb43179cc60c5c732475f9b2e1fbc6cc475d9d66256475a4759934e262a3a9cae505ca039c173474f85a2262a3a6c7a90396090c00382308e9737541d98dd28e8336946d38d971b32362c5a78d828e77398c46f8e648e6f259457c42e985d22b9239ac29d092d1cbe57282ed16160ba2396c28306d51c961418ae88e472ba426f872195d20cdc1f283728e3f05844188ae08e332b9c15c840f0d291c5e52b8a228e2b295c5734713850615ac236471192aa254457c46c591f2))) (q (ReplayFast.packedGroup 6 0x204242fc46310bd099e23182669013118c40447dd88c61f723ecc4630fb121264888848908f2444423470b93021c2a387c9811daa1c3a516c9111e0126de4888f028b0f19d433c822e851326dc36c4287850e0a2457444118b0e142420882590b4e0ac2514c6750cf20aca510c1610f191a1634289191311287e1168321143b0a6c1c54a1b846218fc140846e942f065c02a819c942708c431f827f08dd12fe25f8a1189f6289a507c66f0e860b1a502cae9045e2424426862c940319bc3a188d493ff17246d249e9946228dc57c46e395be1b8c2f7879b13d127ee01b89c9138a2b9c14e838a93eb271c2148af6853f0a7c57549f18f422ef43ce4909920e242411749e9974e19b24f3cae9066e137c01d49e59cc60cd473249639342258a4f1cae5008222fa4f0cd97047a36624efc3a507522bda4eec2bf058a08b24edcae9013a15ac1b449d98f922b824ebcae714ae05bc47442a595d23a2c1d082a493a32b842c581630429273e155876b08321dec2e649cb93d61b5a4e3c31106262bda4dcc9c1132926d6573822304421a544d9c46505260c2a4d6c28706ce0284316409f813a027c31649a9933a262a4d2c097044607e249fc56b127d267e57186650d0e166a4cbc3171cae264671b8e40930f39b473783171c6e1fda4c2c407066e0e2a4bfc03713920c02407ca39145904063b5880f130a34d44c1897f020126161be8100930706ec69049119df6112477e476b99ce054467444638ed62b9c52b8f488557244415585f708c5244656f8911055617e4231491195ca118c02882aa921f243c4888ae893033b641fb8ed692ff0abc06b497d95d61234193812f11e125ee28584dc92f31dec691497795d60a744bac50b091925ce0a7819685c30b84575451b8a3614345134971845e0aa4344c6890c0e0b1a4b7c29507361b024b5c6850d1208ba4b4c06112cb00fc3c349638c7618b2331cb930b79180e56e82430c06198a497ca39125d1e6657287930f3217e427d819691fb101c5738a5711f9255e520857c929f13e427d8adf0776289a4a5c27912911db65738a570c1e15920f1c76d03c616da4a4c2990f3d0fde4a489b907ee2b924a4c9b515d1251e02187869217242c3cc4945863a08c24a1c5830a9d24fe04e892685bf3c64793415995d605642508554854b3a4c7538eba82d70a940b582de927b39b449dce411cad06ee6a381bb1a9124e675983ab1d6924de2c5829d07162dc41cb449595d60c9c5ad8494926b02d4086492f948213ec4918ade925b351c3d48d48925335b46ba4927829e07c2492c55d0a9d24864fb89208ff3365c3fc8d988c4b3acc3128eb49247053c2394921909a1e8a48fc2d3059a08b248ec0a9019d246e57387911782121248acd470f4a3522488cdfd051237fa487cdfd050e37fa478c49d11e11b3e3678ab492172e2c3c948fd95ce00dc2058791115b183c56e42a795ca216c15346cd9d563afa0b7c153027e05bc366406380c622b22f9c5f315cd23ce7868f1b1e5123c624d8af691df35d46c545f38be62f04474cae70c0a295c24245f395ce181452b879082ef17cc3b681770cd917962f282c68da716c45cc83b08c972b74370864b0da5239e570858b02c61dba233c8e911ce2be206cc0d901b608b222bc45708ce1532476cae509de012c17248e5842e2cec10c48e1845e1ce416348df93ee0acc1c082c691b72ba4140839b06e523665768585038d235e56f84ef029e235c0c3819691af2b7c277814f04ee23440cb48d58bd20b1a469cae10442055c45c47398e7a1ce411748d1830a08b22e9c5d315d1233e05b80b5079d23362b2879103be1b32465c431085e08b2224c9fb15da112457548c593d6230e0e3858115d5057e0a1815f0f1921de1a780d910ed230639f8716917f0b9c5aa82ea917b2b8411180ad042d22463be88908e47213c3d140bf95d20a0c2368475017e1c8a45dcadf036e01240cc48b995c2086c592821c916b1ccc51d8a2e887310dc21c48b1829e13e4141871316ea11aa457c2750f3d22b601f80db02fe1e1a455c29b0f3d22a657685850a8607740ed822c914f09e43cf48a1888e1114116489f95be13e40a781951682065a44dc1b3036e08c244cc09d06d5224620583dc91172b9414184f905c921f6399887b9482289243bc0b301221eca43ac2d705b208b2439c9f310e321943d1485d90ba268c1fb8ae890bb26a45724287850e2174572486f9d7e3b041d08ea71d123a4a436cae9133a18b2435caeb0b16058424646fb9dfe3b6c37d48699d6e3b22431ce8f1d5121867478ea2901b39a473f43fb87f6394a3fbce3d1ca51fce71e8e588e97109c3a547f19b3a36ca3f7cd9d1b711fb66b88d868fd735c46c646ed8dda358a1e1c3c31a7d1fa66938d3e8fcf0f0c69c47e59a4e34e23f1c7e10fee3ae23f0c7df0fe63a923efc7df0fe23a423efc74d0fde3a023a6c70d0fda39aa386c3fb0fd639521fdc70d06fe0fec38ec2631c091c363868e3e86ff1c141bf87e91b951c1638287e71b691c1638287e51b3d1c1638287e31b111c1638287e11ae51c1637687df1ac91bb620c87051a9d10661e184191a750f0e1fc83c31a5100d6007800d049e018427f8034866b0cd447188eb065a1bb2383c7a503861d32321c9df0c851bc652e871c8cb72b04378456d9582196a2afcabf1499) (q (ReplayFast.packedGroup 6 0x2e8616388d517412ede19f8bb392022ba25d8c8590cc50eee09a83ba975f0fac57b4bad92122cc25d5c1a303c52d3e4808b4e8d5b24344e2898887770eec3564ba99b2e08e46cc4b1d95d20dc458e8372974301445724b4f951e2e8240acaed0aba2c6a409c8151026365c6cc8d8f1b062d3c6c04ba7933a24044ca41a38d76068c35c4ba58ade2a3c57a4ba38022005c1908297080e0e2a5d0caed17761b5a531c6830d0e0aca4dacadd0642102c5314849938226d202ac471033a065c02a863e8e1f1c3c42448478e1e211a20dc383083526de06b8d56909326dc4244b9f936e3c3a226c5771d6e3b32211c423121e11347254b9d8846391a516c4231c8915de2bb8a2c8e173b443854b9b95d6296e28c8a5b15cd2e66124882d15bd2e5e2918aea970300545c04b3182722cc23d0c9f70f41229e3c0822d0872229a4a7c4e7129d231622488c4960f101c01b841517262b724a5c2cd0682252a52ac34d160d2266574856b11311ebe52a87ae9397272c576496981a625a25c3c4e709f213ec56f89138e6628922e9c84d0ba521ce489887282bf05f40af47b3867a1f243d980b315c11ece3e48ae1012a1eca167c2cf170d2d8602f8b60949b0b042208a4c95ab238c36488eb10091c8e48b87228bdb17b456a4437886e0ce413c86ea93e327c457446d5885e0d2c14d86d4917f22fc572434981420d223f4c80b0fd12e5619c839697272684339898e97232b7405481128b6f216c51c85b6971f13d42788af68f271104221822c8be317c43c94b8d83de2e2e0a78ade971310fc5754b87888225225c2cecf0e152e0e307878a970322844a44b7f8f6e2bb25bcc9eb151e1b5a5b9c5f50bee0b920f1c1e3048528063038a008bd7181c50788d50bd60b92507c607141d178e2f182c696e3103c1ee4b1195ba044c588811496db19fc3504845908a211a5b4c629150d2d8e71c8e4096c3034c0bf89648ddb106437685cd037634d22d9cadd02262c4c2d94b5d80e201cc0fa4b599d762d5e5168ecb0aed2c065718021003219941d98bb9014a02a45704a0994123c923a7c2bb16021d3a472c8e515c12d4603d808303e92d2e03b807f03e92d0e3e387c5045d2476010801f003218a448e4b2b998a330c09386e515b92c9e5958b26968327244c44b3d95c6196459bc66517712cc633f88530f452cbe573873b15c921a67318b691cc91bee43486fa96532ca4596c67d15c52c860818b2096532ca4595c90516412ca65b78b2786762ba45674b2395c619941d98bb904312c8619d8ae8963f03b4352823096372bb42a28b6d0f4d1e4657389c90c1e1e421e7cadd13920f3a58cc9c9161f26844ca4b0d95be067c587819c96172bac250815b09292c261548a22960f0cec57489050f092c160768230960707c403c81f691e726dc479455186662e842a84b01933a2b924b1c9931742262241eca9312c51ebe41e87ae923b12bc48e4629844218a257fc34315fb15842a74afb949e29543884af595da160c0e8854695e701041724af195c6166a37ec56b05021bf23a0cda70e8236046c54aef95ce0c1c5ac85ce914f0a5c19c88a695b724044d44ad9888222aa56bc60d0e531ca42f382c695ab1ca42f04ad3934e17d435d4ad192022b3e4d0898a85d721744d382ea959b2b842c5864c849b09342a0c54115c52b2e57282e916a60b9a551caa31593139c572472d90ba269c4d08ae50e5a2ba2563c0b10f112b163a9877304612b0e4db8f0c958309f41184abf96a60dba55ec16109292aee31b8242956b2bac286848c953b1a3c346822e94ef0274050886c90cf0434593810e810b2b8c33e80848ccf1e8c43288670d81021657185370a6214f40a38ab5104229dc56e8a9d010a199c55cca6f0cc92a7654e8aea956b2b8c56f81850f922ad255bc63310a608ba55acae114422baa558c85d131526d601b89c5136a2b72551caa315c92abe02d80b8955b02d456e4aa7903618ec35c4a9995be13bc54c4aa3917e011c3244a9f84ba0e9c1184a9d95c628844ec4a998096065a317cae5057618ba2dfcae9133a16fa54acae910a62a3c2de4a8d95ca0a0c32f472393e61c8a545cae30f922a1e570821b163e085a540c24503e129fe33e875894fb07140e4828a94f729045174a79849a07c2537c3b3106229bc5704a7795c61c9c2a04a6f816a084a536c0bb0461141e2fa850694d3142c5754a6580d6013c3b04a638062038c1184a619c9a2b9c7368e6f0e7638e43fb41c39a8e35240e181cb0461297e20a8a5d816a0e2a52cc9a71319294e572827d05d9294630783b0823f047c0908af6949b0ce414d88ae948703cc118498189ce1c4a4a1c55d12850bae57282e316c20baa1b4cae913020da24edcae9013a276c2b5898196d60daa488c9c90d1626222a0c68b0a81201613082428f430a1c3d1466395d2198c3d0446388c62012422c98110891bee48889810df51f3623187cc8aef26042bb480b8ed6202a3a5c90f0e95106e487841a8847243c211481d921e2072157c76b055d0f0e155876b0785035e3b580d68fbf0aac487876b0fbe3a8a386c76b121e0aac38643fb85561dac48783fa8fc30aac487876b0fc11d36155876b121e1d3473f47e785561dac3f347058ed60aac38246ed8ed60aac37644198ed60aac20c43f98ed60aac1fc416b8ed60aac0b548118202) (ReplayFast.packedGroup 6 0x6d62b18c96833b08fc0da819c992f2b941f082e500a232564d086b89927131c26484c1096a2b9c265897b15d5324656b82b2991f2b94284863f07c20ab2646c64b14d22b9a20bc73f147227ac20b4c8b905e1992644c9eb151e28bc501862c98870bb41fb8ae50e9a310c1744c87829e157423b48c395da321c48284c1098e230a643c4c1098e2bb43c2834d1185014e0298786969b2bb42a68b4d0a893216116877d008600d20a2c1450f19320e02180df006930060218c009903053c2ae846c824709440918b9091db274c3b6464b934219f44dc460395ba19c44e9864b0c05041e236810708e11d3657283ed11d91c364ff8bdd04f61c344068c5d0e991c7e38f8a6e922728ec4894c7f951e31f604e8ae8956b162c55a4c7b8c1e064c4664c798fde106a63bc1650f1531d639f8a2698e713ec5124c71806e27141c64c6f95ba27245284c6d81e6030c1184c6b810201b45824c6988ca22fa076c0ed0c55319e42d8c2098cb2b9427c82e298c7053c5fd4c618b02162c62fc9d915d9317672688691c9d08f65758f6f0b1a3dc211cc23d047208c262dcae911ea26843ce49ff9aba074a3e5cae11b06363c4ff41d395c61f2c0e98ae098b32bb41a6858516ed3136573860d12352ae65718665157231325bbcaed16ee150a62bc475167211c262ac12d021d314e314876898a3019c3068aee924b16144924c4f8efa2b72626c83515b9312e0248315159518be024862e98932b0c78d4c478abe292a468c18711a12c9632b8b24988b1fc43a545f78bee014456f4c4380a21ae2620c67b15ad30fe43086fa964b18a4118809b03f10e4e1c98b25072930ee0a78c3a987b10d42ae8922987709144d24baf87ea2eba60bc67d182d30e613d8add195a1b9420c421d8c5208721fcc3f904f530de151819a986b28b472d492389d2248a619c14f17ad30c605081f0985f08b4616c0b30715249621a85a9069a24925bbcb770a9130ae3dc87bb045d30a621a8814846b119411a89c6845308a43324c25829a07ca1fcc3f902d61b946574c238f4608ba610cae9133a16f260bc8210cc92ade5748663156e18c260ac187030a12f241ec287050620f25d7cae90506276a584c27f0d222ce423a43e187c22eba402c3a712ce201252ecadf008a00cc0ca47298c1a1ca23b9c58b14b91ca633d88d48e4b0a742c58a5e8bd7304c57589eb182a2c2452b82850bd6240448c803915d20aa43068a2709f623543948ae515be1c922f5c285182a2c2452b83bf18420aa41178a270c1a0b1c27d85eb0ee602d4452c5d715c11dce60a8c2105520a14584822f0c1a0b1c3948adf11aa2b9452b8a2709f60efc6098aeb13d6229456f8ae500a20a141ed83d307b21b54571888b11220b945748147050e268441e8c1715be2b9402882e5050e1d4c5cc86a9032e065431685d7010e1dcc6114c178cca1f240eb8c24914b2b4457487258506303a2f5cadd1392305c4ca83d9114a2b944d087250bd5309e57187bc984b0ecc5664c238ade2b8431481f6984330540988af0983f398c3648e64983b02d45b54c1b883630666d08db695ab398c56a8e64877f0a1442e83bf1315305e4b58b4096d72dac1c54c1593ee304e4608ae296d72dac1c64a7d94fa0662608c2a516ad25be26f896f072202ac118483d907a2ba2606c36b00f60dca3f1cae90c7630323e1c1610f8515de4db85770ed6243c15587e31d99106e4db841a8e9726dc3a543c7936e0f1a40cc9b710310bbe4db82ee8e1b26dc38643fb936e0fea3a6c9b70e99303e2b5814f08d62dd42364c0d95d22a4c3164c0b87920f441c54b198ce62c62604c673180f269c4ca4805900a08c2584c13713f22c22602c73f106a1e3a19cc339051a1e7a601c85d0af5300606f805f0f0d2ffe575829d0e6a02ec2464b0994ae2c22106c20d04061da25fec39500ea0e2a494c3e5066e0f723afc14d094211ca3a0cda50e821d7c4944bfb8ad607c24fec4fb13fa11242364bb390ba0fb41fa898b17652fe63038bda97ef183c41a81a891d7398c4758e648ab315641354993933a264a4a2ce631cca05a44a24bf593161f4454e4bf38c0a1e6c3c74bb197622ba25f8c637000e090a5f7c09701f525d657589750a162fb605d877697d708840fb4bb1957607a248ec0971239254e5748953176125d64ba8aea97d301fc10c4ab595d6058c55a4be7844a087c57b4be5815216ca5f1cae10442056c5434b1395ce0c2c58983068c73398c31c8e648be72b9c28b8065060105be0b785f2978f2f1c5754be1973612d45154bc78a2e2f1a5efc0b508160e2a5a7caed13d62d3a4dbcdc51732370a06bc9b701ae2d1c69e40d781ae35525a3cd471a922d1c69a4bdd9cf639e419fc33f120a2ba25edc67911a92f662b78a8f06dd03160f880c503e5110e0e6844314412f5e04e824503e22f4e5a481ee979f00cc017819e95630fa45584bcd851e1e7a4e5ca8313952f1e575858309c525a60c389688aaf155c57646838d061a1c11741b9837206d457b4bc3846218a404d8b5d96962d445ae80ce80632b74205803085c32bac1708517053a2dd42474bc195ca0f9414182ac8377348c3f48adf1aa2354c0dd8d350fc92b3e1518ace977f213415187a2977b0aa43c54bbb9d763af43ae8e9f10c11d6e52b857c8c232b7c3cb87090eb5019e308806715b9)))) (q (q (ReplayFast.packedGroup 6 0x2b7c0a7847b032e01540218660993f2b8c3c24805875620121f5c59f07d6327a643c42d190d33565cd8adf15d633446658ae319a71cfc5ea4c878c7e321a55ccb991571334657284f915bd333e4f58c12960b01bc5824ccd9aa20312178c2f105c92f565138bd5144522ae4ee88aa985f0c846174483861e294a23dc48308f6315a665c42d190132f61aa8cbc8223158408847078e0e3522616c35518592e062538b810459332673680e885e30bc41714cc786522f9a660c7e503f532fe33b8ace997b02c41c54cbb8efa2b1a599c1f3166607d265cc1fb1aed32de51189fd144d32d641a8b82996707ec3f64cb1866e0e5626f839499571f343bc80ee93d327a45154ca99c86395a402c96d100931de63b821698d739b40748e9283ff07fc100838a863b398c18e8e6492a7254c0744935951e24d23d2c30918d60e3235fcd471a92070c12f87a4872b0e541c882910d7d106e6db841a97fb02343c44a43872a2ff452147b581661ed4071808d0461329e5728049062a0ba2652cadf036e01a40cc4ca3852e1e7a650cbfd08c9327e1238558927b24f40744c9d84ca1d2a5ddc4f9190108561d9883114de2b845a480b5042922d64f588b48f1b3a547538bbb0f1a3aea588c0ab16211a0e341822f0c120b1a53dc73314f5326e05a88668bcb17f42f24c97933a26525dac83509932ed433243fb87f61c342648c93862e38da1f7c3ef04d5323e3fb84c8991b2b941f682e49913219c56e4c4395da1ef2005c00b165929b646986c6898302a4118400b80162b7c30a84c103a50e960558125074a033a260c00b15be324c5368c4315ae1cac26084b517362b8c33287c90fa60ecc15988b518ae2bac23f8680988729b44808c9316322b72368c24f0da106ae56f85f5148206aa5decadf0e5628ec3084bb1869a12aa579cae318552a7e1f68af294db074c26084c7102919b61a68b268bdf2b7c3cd85ef0cd9255e69a89569407038c052493d9c9e2b9c5728e39062e24f246ac60d11a9255e1568956939f18345de417982f208ba438c85310e10e9e75983a71d69261e51c8a2e92af07ec4bc859892a7393c5738e431cae261a325c8f50c95184e30989948c4b3acc75a8939153e189249ac85b0c5923f64a98bb091870eac11847a58f4a1ea412144438286110a44ec8530cc5180e56e88350c0508e66cb82391b3120a64e289948bff17fc2f1c3810bc608ba408c34d038d05ce0b681730f1d203620589348ffb056c0bd4053829e1732013c02700a51f9e1fd84c88e531d0c39447e18c122352005c00b15c51f7e47182428f1b0e84744470582ea23a2376c80701dd143e28789c68c9323d44e28b92801719f400545cd8ade2a3c236400b8016230c3de400b91862404005459993fe09ec376457797ba27fc13d8576899727fc13d89ce89932f74406447797ba20a2238cbdd0b310f0e13d83c288332f7413d89ff136e1f7a1fdc27b13fe0fea1b1cbdd13fe09ec4db87e0855b09ec3f3426584f627fc382420384f610620b5c27b02d507ee4ff85cc836b27fc408410193fe04046b58d7e81e308f408440ef847a00f2074cbdd1d0503964ff8d68818b27fc6b3405197ba3a12005c00b0a022baa005c78500160144461814f096a132c5cc8821032e17e43e987fd018a0acc6218aea818b230c0a784c1096a03bc236856f19021f2457081d309961b5c2c880e480a3230c0a784b50996002c5cc8821032e2b9402887d3018a0acc46f8aeb0c1a1e32062c4cb096a230c5cc814f1042074c3e487fd15c203142b785670aba158c2b584c10dae164407288c3029e12d426480e9173602844d08c8881d307e43248c9a81cb2bac02ac471193e0152062c4c1096a13245cd846d08ee07dc0f882ad01420d8c1fb8c888017230c56888c3029e130425a84cb1736074c3e887c90fa6002c570892501de11c4236873f018a0acc57585e91885031639f856b0ade26c40a786d712ae28bc2c88a6d032e285c06280a103f2088c31f8aea818b17e435c862d140a03a4078889d11aa280447e820280173234461814f098212d426484cb03a61f2457081b501421cfc06280e5018a158c2b585670ade1cfc0da80a103a6230c3e48ae1124a13243a68ae5029e12d42658b9b13d628bc36b8a030b22198c1048a6d03f2327410f854b04ca002c0fd8c9684cb1cfc57b82651941039623880e518db162c57540e58ac6159c5728a6d03f2192420480e500920ba403781a0988717843c6c50b15cd080e03380b881df2e6c4f58a390e7e28ba072c22315ca18a463680ef01ca0ba41c683950086080c3c68320855b0bb415680ef0c51192610f8ae507c20ab43244a6d83ca19945918835155903160da80a103a6230c3e48ae1029e130425a84c908ee07cc06281290446323c57541b583a6230c3e48ae1124a324c3e984c90e9a053c26084b5099606d426484b51886074c46187c915c224940a784c113d62a3c36b85910e7e328c2b58bc108ee03bc31481f31572026c5364ca3918627ac5cd873f145e280c5478c890cc626bc1048ca1992e20dc33241b588e211b42b7873f193606d411f8ca30566183456b8ca0994708fc5708ae517361b5c5178591193a1ae41fb82ad15d6327c31f41b589921d3425a81b499432e840cb4c9f88fe22f264ec5f70eae065a64dc50915d5325e39f8c8b13d1) (q (ReplayFast.packedGroup 6 0x3412248cae102c61242272cd011a190fbe27285a104960fba540c14f1501347e48289011a11336e47a8cda859b0d2c166431d861e0c7268ec037081e040a0eac30f062a075268dc313065d0c7e314831f17cd1d3644d81b0846725a411641d583aa08ca18ec291061505de0bb8ae482d333243a6831d02d208e46224c6791ea2a5c4aa8c6694f32e6453c4d1988562baa686c6291a1a08c268bc25515c134561d9857e94f32f4c53c4b7996f22bb22bfc8210afd344e51a8a2e9a230a7c3d14d0f89463c9a16fcaeb1e2e128c16f490b8c76141a11dc45b0eed08de4858ae483ab08ec11b823082bf07540af4bff95d616045ff4a0994123c8a686c09716b9342e575858112ed34260e885850a39341e3f4877b19992f9656e811b17c934061108d009a0b1b1c681c05d062a2bba680c14d0c450f7620383dc98b31a2c2bc466f91f2316409a886513ee19ba67fcda1078d22ae455822c99cb11245114cc793ee331a33cc67919c933f6738805099e32bb421685810a39278639d8e38859b0b3465147f98ff2278438346f595ca26c437a400b80162baa476c86511d9296e5738e4f062e1a3a005ccf114b6002c67dc4fb19f3289c097400b801633dc2168c8115bd0d66166835899ef2b8467a40a3814608b2678cae119e233d657685d699e709144b948ad915a0f3a1f7c56707dd03c607883b495731a2c55c4cf195be002c21a84e9190133be400898a95ff074457f4ced8c1e064a675c60d17b5171e34585c68e173aec38542a5854a1c2a674cb9d1cb5227e75e870a832f227c31c400b8016065a5b8c77d16e1110e0c28442977f15842dcc33b0b711d367278ae71c862efc72b8e37062e3322212cae505861d321f1c3e308490cb671c8ae5199203a47318e65065a1fda673c5851859170619d85c082e705cc121460195ba05cc3004ce5936217a45534c318ade30c25bdcb7b0a8921c64f6887099c705ac3f24ce19ce233522a1c34d0a8520465d2862c8a8716042a144c7898e204266fc0f305220e3266ec33b05160e4266dc9c1132501f602d807c99b321943c64cd19d5a3afa62cca9d19a12efe3f98cc901d21cec72787f681df3c9c0774af5885a157457a44b183ba12c2197cbe7065e316211ac56f0cc508ce11a8233138d2eb6010894981520292258cae104aa12c240eca87042e02dc2cb481195c62bac56f8b9b10211c1e3838d4686b30d644a445ff8cf204c42ff47e1826a04ec5d6466f82762efa09bc131026d11de33787e08847206421142ef85de108a206c819103903c6078840c87c703c41f1405180a211da66bc0511d3133560288e9681af035c07243c79b7a0f1a062cd530189334e2c68aea98972d0c57149e593ca2b8a49ac93515d104460888aec976b2ed457148f792022c62438c8f710e12fe66258ae4833b067456f4ab5956a2baa476c8ed15cd24960e8892497c31cf45fc43bb82620eea598c39f0b160cdc20380ad053a0e5a3eac13516611bf6010801d0df913f60e987d487d713f41f5433984e20ce24a5c4fb17c124863d88ae2920f10bc4a545558aaa2baa3c6c90712410de614f8378854b1e341524cd1933a26e2663c381144d2abe56e811d155d1f0604887c085e7016c09682f2997f15742a245e397322c0a0b6c58702da178a600c2c51801328604a864697fb0374051c0a317f9326e0bf817d045930060bf8c008427084c039821a98f3368463c412382462b720b8c1710a953166663862896ef18a45994b359382258a55cc9c5192d249e2ae892683f707ec3f54a6393422986339882893fb101c49b41bb83760312074ce6f01d127963388bb492fb10b462148c38c32230a475c4f91c6d238e14a82308f9b0a74650476d95ce27243b647798ade18b2300c6010b6103be13387cd01e21de420680ef0769235620a8cbc826f04dc65f447588ea2cd423748b995da0d345bb489f84c225123a5c68d0e95200e4018adc90d3326c56e486780923192045caed069a316445481dd0115200e05a825510cd1f7e5cf8f1a865b238c196874b0d7e1a3665987f08d0338e45728ae71c9e0c5c64744f7922a27921e5ce631cca23ac3ef41e581d221a4530405583a62b7c575805515c6079423e8b9b025e288c22484f713ee1a0434683cb03ca0154571812f1736288c4fb859b17f10f2e1e58a2911aa166a1e5cae10b162b745f180b508162b9c3d2829d14be2b340b08251117a12544be863f02560c7c02d80b90796148a3d2cadd016a102c2c58ae7053a2e8c617877d00c20b4c3d280b88d1f395c664468d973626a4346868f1006204639f881090072bb41598a23100520465ea8a2709f6332a340cae303ca1f2227bc14f09ee159c236447f8a7a14ac0f8447d973627ac23dc73f144507965718adf17362bb40a7855d0e7e32da0d6caed0b022042083cdbb078d01565728aeb15be2e6c5718cd119aa327c0cb847b029e041c5758ae5193e065c36a8adf029e334423d8cd515da2b8c5cd8055025f1cfc57140559446289c22489f714c627f462b847f0a42074c2cd88bd0c7e012402a812f035a227c0f288b8825f20d455c86070c3e1e3a083cadd0e7e288c513844913fa315c083856701fe11f423f852115c2074c45e8a870d0218fc10f812f12fa01241f0832f18c9015662b847b08fe2ae402a419795c62e6c669405595c2) (ReplayFast.packedGroup 6 0x1f442cd858714a616ec332406980d2067a322c56b04f21912249caeb0eee2cfc2494ab9812a073c0f845cb95be29042fa85ca87bf0f9c1ef88f088eb0a0423a417b844206cc0bd4a7d829e15ac5e98c6294d3088c53e469b8d3a0ec2343cadd0c0e1a1c34d46dd95be20845b986dc91332ba414188988ae310ac478857084d71684135444190ea08b42208a68951b026c0f94a7d813607ba534c2711799294e1c08bda93eb13bc565495f91ea2ae24adc1d117ce07da489c68b1392040a433c09b073e0dba329c1d30f921ef43298ae08be72b9c28b80651a8617ca3ffc037080e26223d6c9eb12251b8e56f88210e4e1b8a308cadf0e4e184210ec21d15c109b614c826c8f472bac4508293178d1d6604d8b328dff3ab442088451096217c07886ed0fb23ca478d8ac3170a0e8475f46c1806e102c4c6466794721a82284cd3515be34843bd8cc0891b2fb4246411f8a02142408f457b8e662b7a29fc95b12be2be228fcaeb0b062af2279cae5062a219a270cae10126007c68643bf95d63494118409395c218a4118862301262a1a01acd1b15d229cc01a426f84de2f321afc23104fe13ca1aec49f16110cc6159831394821d6a14dc0a1013a141a042cebd16ad00d60428add006a04160c18ade810b346c571867d006a2b7c41083310a5629d457185a90cfa00d456f80290fa61d6457287c915c2208429d85310a7a16742d183b30ffe02141898b23043e0884195810515c61f2433e8adf10421ffc3ac8ae50f5a0ccc573841514d104161978ae719de26241b980371392337408284e115960a6c25943318e661992175cbe305d50cbe3928aea86271f2405a8ae085d71a5400e84c485b709545f2429b95ca041456587ad0576262c6168ae705d60a7c620828718450416027802f021d03f65f18694818312cc546403595c616a401a8d1b15d219f45be84e919020a0c57289a70bf629d45fa40999732208404a88d1142d00d657185a91a9e2b9433e803515a22ba404c85a915c619f401a8ad115d2353c57287ad05762b9c16484d9018213bc613829b0a7614ac298853d0b3a168c5998abf010a08b45638a75077e258c1b48037050e0b6c65e829f07362b8c53987c90f462b842cd8629188229f204cc095010a12ca01acae30b5219f4568852b013200d457185a90cfa14ec1b5885d0dfd026657185a90cfa02645748ad0813300d426c8ae30b5219f40608d4f15ca13bc14d853b0a6214f42ce85a3012a0214116804315960b9442e835d01320384360890d13150266021809b15c619f427785d715c20cac54380990332208439380bb816a2c8a04cc06f0a7d00d626c80c11a9e2b942778c27053614ec29585310a7a16742d18287065e0cc4574809516a6026c1af8085045a010c17385d715c20cac54380990086093c571867d104200a43938b23007229cc2cd866715ce119401a8313029202ec08280fd1a9a147a04cc19901322b12197cae31a9e2b94613852b0a7a16742d18b33065e0cac4ec432f8a7a14ac6138b3315c616a46a78ae50a760cbc02485d715c218a40758abf172d147e28f89f48663240454789a113590cae110832a865f353c57284ef15962ba468d432b84460cbc1958331046113165738be3098708c423282931625030606080191a9e2b94024801b15ba294c26184c50b5213bc2bd885d158a060c0cc457b95ca13bc2bd881d95c62e5a2bdcae917f22b9c2bd40c18b5203045718add0d161bfe4c58a748a1f24045c940c19a9e2b7452984c30b52217457284ef0a1e1d4c0608ae713921314571853b0a5614c429e8b9706e6175c57086290306207404c81988a1f2b8c2d48d4f15ca14ec2958043172e143a060cadd14a6353c572853b0a56030402189a10a1f2ba456083728183217426184c515ca13bc613852b0a6214f42ce85a30ea60b9c17281d516661bfc11881491a9a143c4d0818315d206641af80c10a3d2b06613829b0a5614f401180850bae08b4570809516ed294e57185a90d16353c57284ef0a562df453a87c903362444570885d15ce0aec529862f0c5234b437f8bff046118be57284ef0032006c317437390ba2ba426f8abf06e61bfc5604a5395ca0c3c1488a53139218f2529c103131a2ba442e8a5286330c645f34d4f95c616a46a74d5180ce1592119c78104650b0614f886516d50a6e68d8ae904f20b0414d8aea85832b8c2d4853b16fa1e7c1608ae51a9f29fc53a4711905e20dc3884d4d847e07da68dcae30b522e5e48087848c8b053c3224a6996022b8457380b51646088468d8b9700b608c4534831c9a4f349c5764d4b9202347c5764d458b0a297a6a1cb5f0605350603d8071072134fe2168aea957f2ba455f836c8e8335d43e58d910e811af631d89a10d7934ee30783ce9a73162c1cb4d3786421dca3fec63f046218a43fe4ab595d60a6c2208ab49a670a6c3b947658bea29243b248dd947628922f8c8dd0be12c4656e811b162134c6215863f12452d96573830316ca0c220e1c1c31a5f1dec56f4b8d95be053c12381948edf2e644108b8c82af2b840ab876e92e72b7c5cc89729a5b074c3de8b3291230cdc4484a61934e24345304cf399e62b7a3eec0190036007438c42df85be1f72695c8d109de1372694c581053a23543c04d278b061472692c63f05261dda682c14d094211ba469c8d3063a))) (q (ReplayFast.packedGroup 6 0x137c5e78b65160a01a24b5c85d0bf625aa5bbc40706392dd66b685c919391dbe3e8876e8513209c1444b738ade31fc1b54b6182062ba25abcbf907292d4e15d8bd4943f2b3450f4afd8b022bf20d2c1a515d906c65d88aec80bb01740db81b089072b9432b84ef0c5e120c1184b3393422b0258ec449096e31ca57ac46505260c1a36cca37104e26ac54486d8958f293c5188a2a958326345e8898a8da71b4c56e453f8a7e3ad255fc14d17d52af62038cb08a2326c42884ab395ba016462a4a9b8566288a445c55b09a911de3a484768d772b941fa804b111517de17683f715ca0ba42fb872f0d750bf67ad82fc8e430a0c3904a8d95d20cdc46d45e992aa316a2dbc5e90b6d29be5e7852300de01a2531c1471441294e21f894282e72fdc0b948ad816e02d456e88350d1622b2525c9c10ac90ec6117850482eb064c1d88175048526ce2c58a1e8a032bac280849b092525ae4b5898c930f0354142898892f72ebc57449738676137c1cb44d58b0213520d2c581034925c6143842492d30744311494d852a0e6c1c74947939230224a1c4ef057625ea16cc2d9004d24fe33f89868c43188423a493785662bb208bc059022d23661618d2a91a70b645b04145845a10e40a248cf95da156c2168d26919b2bac2c1842d16151bfe4d9823085ff2ba419b85f0821b0bfc08642fd9d261bfa086c2fd021922ce5ab83a11d7522ae0e987bd0f6922a65768b7b0a91176614e8415072d11d6118863f08e916ae2ec85aa90ab2154459400f8022003c033860f189e251a451c2b310f921d62c58c2e90d727245d3486795da10fc2d481ac8f9f095403281b08f8713a431042b18b4e0ac23e0cae505862f02204c5f715c90ac620482b08f6b091449f47b395d60a74435479983b607743c0450987f214222ccc56b1519132e265859915bd1e2614e82e68dc31d7c5aa8d048d8732fc57646378ce218dc4d886e10bea2084361476f845e181c470458d95d61634559476d89f6292a3aac8d315cd073e0e787b48dbf0c84455469f91ea298a11bc2370f311a0e0e889428cdf0e0434140c395d62b840ad8a87018612520bbc17715bd05a60b48ae68bff04d42ff461d8262294a2f8c86715d10b6e16d8adc8bc3206c3b745c1904225ca2bfc5f115c90c7618e8ae68a873424576452d8afe2b8a282c73d19d5138e2e08aec89a3150c57644c989922b8a136c2b704d910ce6338ae887e72cdc571406385a6018a1ecc1cf0f810f3e16a8968878b2bd45764359888a0d620ddcd0703750be600e801903850bc6011801f03850b9e2c5838c85432ba413e839b1639085e5cd8aeb0b16138a0f5caeb0b16187207fcbe101fd04a614f88650ee62baa04ccc6301322f0a045c295064d0036571867d15c604a40f5800d05a22b9c16c83d7079a0b5c26888a902720b0c572813506622b7c1e28aeb0b16022c09d82d907ae0f3416b84d11152136c1618ae505a22b9c1e283d90f8621d43d98ae90cde1e3414f877283d700341688ae715c60b0c57282d907ae0f3416b84d111521ca42cd4129801a0b6416b8660801b003457282c5057e19841e6800d15ca0ae45718ae711820b141eb82bf14ae1cfc21988a913ee085c1ec83cd078a003457282b915c62b9c46082c507ae0afc52b873f086622a44fb89f9153a2bac2c5808b025202d451384fb17aa0a841d988310e3e29bc2528031022627740ad807f0f1207ac1af42a195d62b8c54e8af10452199416387c90eaa239c1bb878f0e36081c62342178c1a166a094caeb13ee2b8c4fc873f106a04a2045cae715ba1db43078835053e0f3c4a6808a82531db414f896b15ce2724307858b14ae233c1c5890d129a265469d86df0d3e1b844b887cf11ce2332006c00d15c503fe01c8c08819729043958a26818f27ac333400d87ae0f3406588d901961cfc00683c5079a0f64575858b05420a7448f85e102c22e6c17c8495144627dc0638be10b35031e2c58add016a074c3e4821701fe04a405c80c700fe2b74173873f173604a4063807f05f6289c51184fb0c7e01ac027812b0a0a28a45c68a4115ca1f745688ae905060fcc17842e78c7e1cfc28a8b9b01722b74036806b009e04ac291850505ce14b451384fb17190b9e5728b8f15ca2b2c1738ae907c22e5a2f0c91f05a621ac4658aea85431cfc5758ae71182295c4fb89f9144e2a741508485921a270460342a1953a2b9c52b858b0e7e022c14f8af10bc21834451848481170e2c5ef80b715ba20d469d400d87ae0f34006801504a62b8c39f808b15d6162c1508ae3079a00541eb800d01162bac2c580cb01660f141ec8937053a0e2c48681d30f661e2457480a1133a21dc4f886cb0a0e299c1438adf0d4213ec02942a195ce230452b89f713f20acc6638a9d0bc2183445184850f22313414f8bdf15b9032e1e283d7079a0f6422480cb0542230443e86a115ce2b7c27d8aeb05a6232c5ba858b053a022c059838b126e243405981d30f1202843d98ae913e226742b7814f0d960a1c235495786160134180403195ba02d401847d795ca01243eb494997c61f7457089490e311f5e18a88be8f9b2b9c3e6829d06151a1e54b8a9b15f1190e5cd8a2a8a13255c284456d8b362bb227ec13102661904321856d0fae0d4434384fc905720ac36c4179834e05e22ddcadf15c620842fa8a410552) (q (ReplayFast.packedGroup 6 0x162c0568c7115d210ac5b4833f12c52da61c78963169324345a3c5c503a52a8e1cb833d0cd1282e480833f0349122e15988c089130a4c245848916d10cae551832b15c901b6036852293a3088c31f8a0a91cf0ecc332411795ba047408b45f98856315a257cae1016a239c5a489d088130ae425743f98bf21022062c3f9199a03145a387e49a4b119468dc047117d344662281c31965342e0fd8d079836106c46dc5c911b526664df899913292dde57382b916ed33be2b58bd699d72bac285849299bb05ac0c18cae99af160414e88d499830cec660474f8e9e1ffc5c1411195da1604088431f853a1054334431986320c8c314431986320c7a66ac98b15820cfc392466995ce1e04334822c8457094411580a90431331e4e38b129983160c0e887f6997f0a8c3c24cbd894e15a24f3c5a90205236e6c08cb280ef2ba419b89e711b601dc1184cbb95c2360c2e48d8b19fd0b861708aea985f2404576855d1a9505ae0b58ccd018a2d1c67142ef985e34f40628baf1a46338a0dac1b505dd0f0e61783c2996339cc66a4ca19ce6335a028ce7300a132567388cd6973b2e7440f4c77973a3972516ca2d103d31ce5168e5c878f368c1e3441b9b46106a5e1c0d71af125ae06b8d7a8fd7035c08044cb89961faa3f6c4cb0fd91fa62658d7687f30fe43f4480b87f2202a0b5c16b0fd1028e3be80a28dff0fa44b542c58dfe2b9a007c2c5001d2636486898c87cf0f9c572401f803e2f0a3d3c7a715d92dce5478b7294c70734531488b8676222a52cc67d14b130a66148aec8d0710b4341416982d224f22ffc1330bfd2fbe06e8bee80270d3c00949ab8a922bb2415ca3f135620aa16cc0df05b1187609a861c928f00e44a34c67934e00e40cd4beb95ce0ae417b42ef90262fac1774c558e5621ea627c44913d61a42623c73f140d30be0b5880a877718241dd42e182c60b82616c27f0e5d2cce33e8b3286872ba41a186c698472bac2158bc0980f15bc2ae86d692eb142c4ba87cc97f7110c4d94bf7934e19f45604bef868a32825f6c4e911a213725e3c1d11a0112be43e8ae4879f052411884af079d0516468814485432ba419b82a086af24041ab4a5b8d1621aa26ac34d09a91e7e56e8607106a1b4a11dc23b0f3d068e2fa81a283cb296c0f28cc8971b2bb41a685a90a992ad65758ab517192e2604e8bfa81470c840514afd809a01b405c4ad595ba02d420a85b301021e2244ccaed0aba10b40e88d268fef15843edc549006a10fc2a740e9999203a462e87f68d8f2ba41fa88988ba32bac14c8bc68aff074c1d987db0d8d04c609c8131189515a6576855d19e10f9e4d8857e84d72ba404a85d0848f15a412383e704d5005616185a909b9004e00a801319752a9e0b28a999712342a4b8c67d154d24d6575815b09420c9a476c465162523266628cc316561b9c56a47f59736019c46482f68edf2b742058112844f1fd41138ae08e7b0cec57e46d1973614345ea46cb9c9e2b9c40f8825192628b235bc3a70d291ad648f89568d5f15742a14615829225a2034c0691a46185218dc31b06310bde573840705ed08de4fb82368d2f2b9c33788ec80d31cf40348aed069a01a4344c1d315da15742e9ccf115d5144608e83cf808a03ea11bc2b313f21b42102cae9126a2a3c4b841bb95d21b2c3ce828700a501a60dd83f919321ad4034868901db27dc5784069914a1cf40dd83f9193205ac65680ed184e060c56f8ae30d2e1ad45f686b71732265401b89c9139a26fc4e28ae7079e21dc3e9876f0002198411988d102862a64572820507d20cdc04e86570ba63444034420595ca04d409d86b50d6e1abc5cc8ae9140a14444268a85046e08145e84bed9232245c3b7cae30edd03b645281bb02d632b40768c1315ce042e4548aea81db229439e81bb02d632b45f6800d138a02d44e48ae7006e2b8c39f81d30f922bac511829d05ce2e6c4bf8b1312ae042c0764bed83760fe464c86970d6e26523a1c11b17dd1a263a1868892e325c43164bdb95ca012c27783ed05861d4a1cdc39b01d60154574498d867e24045ed83928e7b06ec4c68ae315da0fe464c86b50d2e1adc39e8aed0bf51cf6578873d0d1126365fb898d053a2baa4c6c1bb02d632b45fb898d17da2ba41fc8c990d6a1a5c5718b27141e1e146a288ff16862b825fbcbed15d22b9c4898ae297db2fb440d8ae297db06ec1fc8c9915c6208456f81d30f6926360dd83f919321adc34b89c513192ebe69a877b175d2fae3a0810697cb19f464a45498a922df428e4bdf801a2b42342c9c90d0917764d385dc978700640108bc28a1314243f647498e922b3a5edc39b15d12f4e57080ad00e60862299c44919a614cc36b4bd1902e209c57c44a9802e0044576844509512f3e52187768a7f14fc7594bc195d60a4c24f8492915324345db872482bf111c0af482391522baa3d3c55d085a1e9a40fc81f1046317472d4a5194a22b723f2c3f90fc92ec61a68bde961f23d45874baf9a7a33325d5c905069a066a5c7c8e518ed2e36221822c94172c2431445bd95d223d42de417795be2b945208176940f295c5ea43ad940e282c57c4125824a0eb4067468f95ce393439d868e835702d4566417795ca269c2fa81ab02ee2eaa039c07301060e425c1cb6b15d12dee573830906062e6c5a94b0594ae2e0a034c393073e) (ReplayFast.packedGroup 6 0x32e40fd44b795d6162c17044ab84c22512204c2d1081109e62c0842d0a99072e63b875080ef299403b41b1867e26520cfcae7053a10542f9418f95d61284216815b0b060c9a087cae100322eb2043c9a70072171a035c6af15d900b60438adf00d60124572802d15c6013e28287d3091500b60278adf00d60a140248ae5005a269c0c785fb021d063e56f806b005a0124572804f050a269c4c5833f15da16140e9855d135500b656f806b00922b740278ae301ba2b942748a1711a20004282859b15da16a4016418593ea2b92087cae30dfd01ae027806b010e043c52b84bb19f5043e50b84d90bd5021e5718a5715da12dc0e9858514aa157428e406b95c6021c613808715be067c0c78a170e8a295c25b806f0fa606c456f8a170e8a006400e819f1136295c03581cb0066013c56e81850c1a1e3c1d980b5021d06c657481b10e262b942b5846d1572141413c88d1091506163e982850b36122c00081850efa2b420d8ca5717aa105c26d8aca810f295c25b8aed03a62954255402d942e295c25b8aed005a134c04381b089a712f42ae8b4c831f2b7c0c784fb13be295c67c44b78892134c50b84b709f61a82269c4490e8a134c511404f809e307c0cfc19f032a2b7c2748a570e8a284260fc03300d602e2027c02f009e02e223dcb9b0a1611ea60ec4fb09d21a82528c83514a1267e31f85f885df0bbc69a8cad19321b94156899e8e972b846c185c90e952fa66718835195d265e670899719612f362e48c1a8b672b7457080a90b6501b603680b8971b2bac2858c22932700dc20589929083390c72789531cae3a4c6508ead1082211c75f8ec10eba3a7c7534b8395c61a2c5da4aad89be0cdc1cb40e3806e27244e08aad01c50c7e573850b063d2d963a38a24877321741dc898a96c3390463945b397d216ca597c925114920364068adc8e1b1f946598c451c9a2b9c64788c90e192c7e1fb83e50c592abe72187f2941b0f9444849e78fda32cc5958706909f08b423c8bcc8983213c439421d95c2130410e49df95be13a450b499f95ba32b43728d4a91772b7c0c084ef117518e67918a0d1e4900562778014879718e41e58ae5062e2b9a4a2c945183e2cba4b9ccfd0e6e01423f1cb9918a51d5657584a10fc506be57384070a2e0bdc0d7875492c703145d78d228fff0fb468d47e382b6123a3ccc29d0b16105460e4781845a232c0a387128edf0884612475984461d62177cd3505dd1d466708cb10e6f317472b45c595ba103c55744d189fe22843d943478d161ab216acadd00c20d1a11dcae5061e30b2091caeb053a10ac67581230c7e142c3d9858b15c61344576823b05760b543c082d10f322b9425380b30b8a1cdc574899d0ea22b7420a805b1a52335466d828515fa2d9211dcae30476105456e84070d1600dc2688aeb0b162d1c5b0475193f61a2c4f3423b95d60a742158ceb024618fc28589570ea22bac14e850b085633ac091863f12ae2b8c2c582e10e7e25dc0b28501050a2bac14e850b085633ac091863f09a21ecc2c5805b061a0c54572876f15da2bac215877d171a0d3411d476f934e3352280cadd0a011d463a78add15fa016c186474f95d62b8c2c582e10e7e10ac4bb81650a0320d458244d195c62bac14e842b19d6048c31f858b0a161ecc2688add082a016c05a850115ba0aec1688ae5115229fa280c957061a0c5457e8ae5050a14043be80010dff14142cd450195b60ccc5c144d195d6162c57188350a1610ac3d9829d0d1614043c0800d0d5a094c059874f122e1ce44cf8bb509a11406571868b15d620d4285842b0f661cfc3328bb50fa21404480803909a21786574824f0166229a280caeb0a16162c170873f106a0a742158ceb024618fc4bb81650a0216562038b0512ad1406345891112ae1ffa268cb990fa21f4c3e4868b15d6162c1708835085625dc0b2829d19d6142c3d98901067e243401c88a915d227ec12786070ad6229c3ca81931572025427e814f08be0dac1a48adf10ba1bfc1eec7510b29048e575858b15c61cfc6a2807b0106048c69583578a822e640e987bd0ed1048e6a2808300f62bac2c58ae30e7e34f400680ad0a1610ac3d9829d15ba048c166c28507a61df411d85e104172c8c0e941239a7a2bac56e84111a8a020403d858b05c22b8c39f8407001a25cc4b18115815a0064215897702ca142c14e8ceb0f6624d428081230ede04544ef83b30416019c03085a109a20d5c009878b064208b452b83dd04760b3458989a3050e117c3f18b1e9a8b2b8c69e8407001a258c0568aeb0b16142c21587b3053a1e241cb834b07a20d3c5f68adf03062b7432586689a7b34f44b188f5193d34f6575858b053a258c69e8d449a9732e44bc87e89a8b2b7452f833f193d34f6575858b1a5634f45b4c07b01062da269ec9631a7724040568aeb160e1e22695caed11322ca42ab4b6995c6074c39f85410f7a2e643b4497392c602b400c8aeb0856162c14e893509be2cc42878aeb166210ac2c5829d126a10dc4b180ad0a161ecc638801909be142c14e8415154625cc5b44c718c922b72287c789071e00dc20a833b15ba143c5764963815a0064575850b08561ecc2c5829d126a2ba421b84df166231c4575858b15d22cc4215829d126a006426f896298e32b7420a8aa312e62dac5b4c55115d92d1e2158b4692c7))))) (q (q (q (ReplayFast.packedGroup 6 0x19940e98be301311bee573808715c619142eb81bf1d8e2ba41d085511d3e3a2c69a8c990dba348c3f28dad15c217246b689471aea360c6c58c1b0cfa262c4d3832d1d263a9c5ac8e390b72202c5e18741197627d436687eb084628b4238883b170a1c3c172891105e332bc32082f110c21bec78586ef983e0b7a36ecae70afa021a2dccae7010e13dc57145518bae2b9c0438ae30c8a06fc2a842e58ac200d421f85b88383190417841bf95c2162c4568ae9149a0b0c1f282a108222fbc19b840b0dba2b7c2778443048e234411682d9008606640df85f305ca0a1c439824f0b3506fe5328391038206fc14546dd95c21c9c0c1884f0766074c566862b0cb71df4018464595c6021c573841715c90b7e78b88571e323cac53180f105be1bb2196ce4d1c72390472b8ae10b92360c5738d6d15960cb4697874a8c832b842e48d831ada32643a58c4502ab24543f689e702aa1be227bcadf14ae22d2178cd3509ee0bc438644f79c9a2b9c69a8c8f09ee1c322beca5713d628ec2be457790a215da062c7f9130e1d144bc80c481832b9c63d8adc817f128c57540878c8a2ba42b58087017e22c457540bf95ce2b8c3e8808715be141c5758ae715be310401c84e70cfa2ba4141856b085626040a380c115be1c9c574842b1302054427382830ad60f9416186dd14821f0405f40c1931629fc1fb8369012a026c06045078e4e1f4c33e87171921021e57187c915c21f443e98ae915ce2b94282848b0cfa021c4d38add115e141c0928aea8a0f2bac57187d315ca2b7c4d3867d1042068c28383490c82196c3e48ae115d215ac0e9829b0ede2b4c3938ae70be614143e88039132a26f44578337010e2b74360858b12de097409686ef105e213a04cc4e9029e15ac5cc8098824b1044092497d9e0e25f45744987979a1fe2322caed1a7e074c574834582222baa135cae9068a09aa092c24709d21bf42218645029e15ac5f788d1045a0b6469886290152026c534823f024a15c24bec3a112c720ec423870b10051fe66c08d8b15c2306c3fc8d0a928f202c4b147298e52251a08bce9f0742045a401cf1715d63c1c25183e28f5f136c61642818502276a39dc9eb11b91cd633b8b0e8d7b2aac3d7468f95961a3a08bc839022d171637680f081df312479487d910762d644228f0910a23c6407742db9e621f62138c27104610a1667e89730e762d8a08bc8451849016635e80590d3e1af456e81170b8a019439a82db015209541428c891a391cd64018add00b21af447a8aeb0e6a0a1419289a9033e2b9239acae116fe171408b80190e69200e56e81170b8a03542078b108b8b016435e864b15cd045e08b838995da309a0f5c55f0ed9045e08b8bd2831f2b7406a85c4822f2b7402c86bd15ce23d44e0898715d625f408b815992422b8208bcadd04aa07ac08b8231031e056414f838917363544401473595d6145c56e8735082a2c4431f46bd8d7a1ef24c1c83b19a2211c5cf457790be15da44fc83f10c2211c44f83e28d7b2bb4574833b175a2bac57486bc878705ac4c183c2985b3a4c6114c258d9a2e7a516ce4d15ce20944f08a2c984720fc753884510262e7e4258b8510be31242bbc0f11e5215da1f1c84b1892217c79483e30aef1f64376436386c63af42bb444d9d761132428cb9f10a1307e5cf8f1c982f2b0c4284b839d5a3b0241fceab107d204e7558ec08fd71fac409485f9eb6217a531cf5b10111bb67ad86ec94a33d7442f4a4b9eba1bb22c4cc1f15d512262448ae084af162412b47218e422ba24bfc9c912fd09e613c8aec8637294456e431986360c62427cc1715c515363e98ae289db2e0c57144cb86821532177c2ef15b908ae1158ae0818b0314265424789da091a3f4c43114c5136e26d89f4818b03143f447a393ba213a1e1c3c319991746238883a888b2bac22285d08d1f2b9471b868e8e9b292c573417d80ca2b8412a8aeb02fa12c65708163096105f63d18ae115d6308c0b185830a2e05f40ed874c98472bac45085d1045925c62248bc0919313344ca42b1934225c20bbc67d0e6605da0f2ccc91192079212bc2570561307e1188295179d1a3e720868e895f345c257405980b22f4e25b8bac97071cfc5c1486f9d3e21ba5a6c037080e040a559c407057224a2437c86f0e6e3aaa504ce9f107e20e475583a11d12134a39bcc950e6e328240dc34d0676244c5744639941218e457c40598f7a01645d68aeb15da0cec35ec1d3119d055e39f852480b31ef45d6805901c70f14575405995d21ef45768bad0b0a2b9c52a867d1036244c4d0810315ba1b040e987b101c6095405a8bd302ae08c402c8ab310061af215fc2bf16991d7e2ae875f06bd2eb63d88ae0919332bc46449f59c9a2b9c67489f4969b012c27c82771919228e30e88a28e6b2bac21687349193232464e4acb9c86395c0f2475f8aba1d7a532c337081625ba247caeb052a127c24742279b32089c6cb4a17804600844a243cb82aa059c1e54a118032006c4a249f599c2278426949df95d23a2c1d08c3e92ff2b9c01b8d4312fd1aee572804b07ea0a0c35d8b5f18c90056286843f030200523a6c2130e9922be01c898a8fff0a8c64b474583f62f32074c0e91d251bfe57282b9062a1ffa357ccc9194117ce33e84848b8f1ccc689454d857e22ba26dcce9132d134e72081ca8977) (q (ReplayFast.packedGroup 6 0x65a076c0ed15c62bb42ae8a5503a6208a076c00f182617ac4fc8aeb01da23dc574856b0e522b9455988b10d0a08dc56f40ed801e2b7420a8c1315d60a744fc89f70bd6295c57185d70e7e19f457085250f321dcc05a88a915d21e144d0834f132a03b446383b30f1e2bc442783770452081c28281eb0e3504e65718af10272122a094c22717521892086c2210c3503b62c5829d080e00c456a82d5021a18fc4d988cb02c21262007c00f15c5037e47a8b3481bb32cc4bc82e4814b16a465f400f801e2bb452a8688814733fc46d83c6811b32bc68580c5198a330c59586e70e0d021e26083b080871c9c42740138d1e3a4a007c5d715ce2b8c00785ff01da2b9c571800f0bfe181412e813f0e7e295c0438b9700262a3c0e987d30fa2166c484887110a61f84575829f009e2b7433888350c02010a027cae10b1602d42058be305ce2dac461866280272b9c571800f0c0a054c09f81410e7e295c0098add0c0619c441a86010fa61f44021c3510cba1bc41bb401395c22b9c571800f0bfe181439f8a57010e2e5c05a840b0b361c5c0008a2f09f6010c0e9825d15ce0ecc3fd8801002606f457580df07cd010e5f9878f02de275c56f87a9053e04a40de877515d60f9c3f48199008621d2009c70502e223a2007c5d7001e2b7457388f7010d003e5708ae30e7e2b9c52b8087172e003c547841713d62b943b8801315c62b9c007841715ca021c5cb873f13d61dc45478ae114ae0ecc41a81d310021c5c27b84ef145e28c451b8aeb0b162f8c221810f009e23e443887110b3618345d08c4d0d92061404682e88027074c3e887170afa2b7c575858b17c6004c47c88710b36161c30682c71742313433281a90d660cd40c288fc8027240457080b5172e102c4f5873f0e2e15f456f84430b16105c5728a5709f2074c33e86651732004c2cd87e1058202d42058a8f0145004e57080b508162b7c2218be3049e18345fd83210f1e2e3c06e8013039e079c30f40a390a61f84331829f047e20141c6404f83a62f8c1d98a8f15c2102c05a804f176e0cdc1a583210146093c2bf859b0c322272027cae1016a102c69980a31405003e5718ae7001e013c0078ae30e7e2b9c52b80a5038227dc4fc8a290a0e1f4c2cd83b10c1a289c3c78377040e1c6c2af876d045107065718ae7001e2302027cae5009d0496607836718c5029657584a3001e3cc464c880b1ada2f0c4a387410fd635d465d8423145a360c6c58ae10b922b8c39f8ae714ae021c5cb8e4d1a6a0ecc41a8caf03a619f428387d315be348c38b8dad029e13e43f2864119ca122c5398c1b189e1c4c7218acb0a0a18345d08ce9050a3a240e58e931c72070426b83c907ae0ef41ed88bf15fa18aa051cae1016a2b3432d400f95c22b8c5738087001e2b9428280a315be2bac5cb81250886053c28281d30fa2119c2cd89090f1a213420580b50b160a7c11f838d100a198c2b786a51a61028e2a68330811b0a1c331400f95c62b9c0f28087014a2bac39f81d315c2162c5f18b970daa2b7c0a784e708561a4422180b50816295c33e88f70cca2e6401689d118a608c45c7808d0146234400744678fa21f4c66c83b0847f102c14f81291a6e1dd416c41e5814a021c5718b97076620d45758adf15c2110c05a86d50efa00c406f81d28227126c478823f12b5037e2738ae10856274425240a595c61cfc4278ae3010e079447c882f106e0ecc5738a570e7e153430b8a7b030620842738ae1172e02d449281d310022b5c2e3875b0b3628fc00088650f42029406f80dd0efa10e40a387bf0b9a1b5a052cae7172e2b8449280b511f2139c1618031101a044c052806708ce17da0f2cae3105e20dc1d98ae714ae1cfc2a686170306021c0f281d30fa2200456b85c70eb6242451f8ae7172e0f6c5cb8ae1124a02d44108031014a2be44d7861283cb2b9c0438ae3172e2b8405a840b106e0ecc39f81831042295c0f28d2103a61f444008ad70b8e1d6c4848a3f0eae152c08980df01ba2fec57541e59c9a35b464c89471aea360c6c58ae10b9236b460d8ae315ce295c53d8e391c82395c4058bc30e8232ec67487eb084628b41428a09010e2e5c05a8e9f105e20dc1d98183195e1dec7838d350e1a079474a886f1d4e211c15281d310022b5c2e3875b0b3628fc00086dd0efa2b3457546dd8d622e5c570892508163a7c1618f0712523a24430844d1e121bba233c4671235185e5148c9082272b8449280b5081600c40898617014b139c54286d719a62c040528aeb04fe267a322c9f714522b5c2cd45b98fb23c5c47945519e0e258a26bcf171e0e218c5c1889f1d3e1d744b1432d89ae215412142df8446166204ccf0b05bd021e573808715c6311c5758ae901322bb4178c33b0ac216040e989aa81332b8c0438ae70132311a172cc9902aa32ca04cc09915d5070669a8c990fca2b842e48d831ada07020dfcc410b3503fe4e480fe81332b8c33e8ae701322b7441a89c914ae1cfc060409995ce175c5708ae315d2154469a8c990dba348c3f285b91d1635b44a38d7510162f0c3a08cbb0b92360c6c58dad183627d41d08e9f0d9a1fac2118a2d08e220ec0438645037e3b1c5c2870f05ca105c71c832d1d263a9c5ac8099106a0bc204ccae715c619142eb8ae90aa22b8437d891712321ce4456858b176e25342dc8a4d0cfa) (ReplayFast.packedGroup 6 0x195c23a805b005a0f5c1ed806c825707940a781d305be2b8c5fb8add081e1cfc2b583d707b617cc0958b9b16b6289c16584fb0c4104ae5e082d5164a18840c887fc82272b7402d840f029e167c08983190256148c1ea80b883c7229400781e301d907960f28ade8537028432341e395c6060c3938ae90ad62b742078ae310420ef41ed83d10cfa2b4c14d836f06d6239c0e980eb03c50b9665e8aec837b35b464c880b1786251c3a08d7503f6028c7278c351d161fac21186cb08e22ba40078d0b037a07ac17e42e38ad634141b3876e83c71dbc0f142d595ba016c57e85ce847f1dec0fd8d0b18f236bc65987c91b05078e09382f30461068e2fa8ae31042269c0d181e281db08fc07682c183a630a211acae904c21b8425c8234850b2b844a487dd19a62cfc60386e10439049e56e8127172106f67208e4f1cae06f211fc0ed0473003c114cae30f9208860918ae084332edc47c8724842b26ec4e1867d099a2f4464540ed81da0662103c38715d903b62eb80ec83f32a142f4413f9a6a04fa0f5cce1132e285c5088239183507061af81a992960b12076cc991ada360c57085c9128e35d46c580ed0351037669a8c9915be348c3f280dc82df0ee417140ed82de07040768c5514e503b657081c101da2ba469f8bbe81db003c5728ae1038207440b780ed03d62bac2c1855d085a1b844d0872b15c6060c410867d15ba29cc20e8b0115a2102434a8b8706b907060e08ae283d71cac52b89c118821cd454d41c181da35b464c89471aea202c5e1874119761fac2118b9d001e05bc0e08d351a421f94575877b15c23cc46d6874b1c8631dc0a081e515ca38e40f5818315ba1cac2518f3115ca38e418b87f319921cdc33e864b109e1a040e98ad11d2a0ae426b8e8907ca241c2c5871f112107ae18b87f31d1633242698e930a0e1a044318b8312f90796395854d148217542dd41c182de2bac0f28aeb02de03b400789a10c9619f447c872b109e153456881c101961e0c45141c195ca13e4570858b057219f43958183109e074c56e83b3042a26543ee80b50432070442441e595d2054c57281cf8e5617d4520854d0cfa3154513884f0f06237a0e0c48713a106f66b68c99199205a41e585090df22cac255416f95c62bac0b78ae10d0629520b7cae315d634d464c8d230fca35b44a38d7510162f0c3a08cbb0fd6108c5ce80ed001e348c56f8ae103ca348c56f864b1c9e33a40a0867d15c22f7c4868b071342192c2c5829d0e7e053c0e58add016a05bc2b5815315ca2fdc0e9833717c634e45568361039e255a0b7c64b1b5a19f44d081cb195e19044a98add1c9e2b845ef890d160e162c39f84a3029e3cc4744899703a607045f18b990cca2c04749894515a2265426b8c8f12821a0471b878d09f205bc62781bc83833a243258e4f0cfa2b845ef890d160e1d744d0858b1e2e1cfc251814f1e623c1c56e8caf17c619044a98e931306135c7638681192e2504498878d037a11240e081f1160602844a281bb11d6323a0f2cae91d160e840a9847115ca38dc2f98a6117ee134c56e8caf166235b46c180dd1c9e390472b8ae10b163cc46d681d30c8205a45f18e93128a334464788630aa1073e5cd8cb68397243441441c18ade159c4f8859b014218740fc80670a460bdc28a8318837b288c2cd87f50c3906c605a8aac81db06640768d6d1932251c6ba85d715c2360c2e48d8b035336b460d40ed81da06665758aed085a06160e9881481db175c076800f15c22bac0c28799032f060c56e418595d6003c0768ae315d22b840b8c67d0e56213c0b88ad081db2b8c6d685d701d9054e2b588b0822f1cfc5198a4f144d03b633e873f1a6a326469187e515be03b40078d6d15c22bac14e8117127a254c4d386410e9632bc6568d471a920be44968a01082a02d43cc877311521eac3c48ae90362266440289cd15e215044268bd1150a308208bcae115d6162c0078c99101635b45e18947036a03b43a081070d96393c67481410cfa1cfc69a8d230fca2b7c0a78e9f1e623c1c08b8ec7080e00340c28ae1001e03b456f8d231a6a32643f2880b1ada2f0c4a38741020e06d43658e4f19d2050408b8ec7001a101c575858b09463c5c2e48d831d3e3cc4783856b0aba2ba474484db1d2620fc75384d7170615444238eb31d6a24e41d3812912ce25b435f8681032e054c71b81d301fa2b7465686e50fcd06160b8866503a62e6455f84d5160607c44a280a1192a20fc0c2829d15be22c42328ae906162684480805508f6299c4d6418595ca38dc720886f108e200c1528c8f0c821d2c6578cad0386280457880b50f3222a430c85be82e3101c2c5829d076620d456e80b50ee608541e9816102b60b5456a89b482df162c41a8add042a056c34a411795d6128c78b8ae11c9e33a433e873f029e3a7c7988f0702de045c570858b1c9e33a433e8e9f1e620ecc41a8add195e10543cc88a9042a19045748e8902c2056c7218bdf09b63a4c3d2886f1d4e26a45c281d315ca03bc08786b6822f19940e98b99157e2c0c4a28c9502e2222c08b417195d6128c78b8e9f1e623c1c5748e8915a23a4c26a8c2282df2bac2518f171e0e15ac2ae8e890f5d054e1f1889f0e16323c094cd6d12720e9c0948d10828333f44b98317132104fe6478a1714220f2c35f823907f633146618b2b0dce))) (q (ReplayFast.packedGroup 6 0x1574571881b19e2074a03bc16d15ca073c5718a5b039e2b940b68ae300ee11dc09c407795c6009457281cf02da16d45758171029e2ba42b5842b0a1a0604274824712461f0c11a819d13b2095c2b883ff00ed08d6322831282db2bac0f5823480ef126c574856b033a0f7c145857100ee05b46528428839f2bac0e7823583a62bb4216855d19e22c6c594420b95c2162c45e417195c605c20f5c02515d62b740f2c5d7095d078e21681d30221073e0128ae715c61f2425b8ae083832b9c57a82308353139c4cf417789862b9a0b8cadf104205da0b6cae9066e15ac2f88a8d046105a639f85408253393c20d893b02d10436574856b01360e7c19b836c815f0d8c20c8e8907421132046c8210e660fca036c291131900960128aed15d6157457181d315da29546784025804a2b94036808d0c1e2bac5718183106a19c456f814f09f2175c5708a570e7e30140e98cb50cca05945cc810d0c3e162c45e82310c7e09fc62785f911810236036800f004a2b9418b8e391932202c6b681411786251c3a0840d1aea03b469a8f071c9e20940468ae31b5a060c41a8671020e2b7c6918c350fca33f457584a302a62ba474485d715c2360c2e481291b16306c78b81231e6202bc0128ae500da060c56f8aeb02a604ae574869e815f28240574129829e2b8c57282b90a6e14f429589010e7e19945dd8a6b17320a1c13f81f708fe18a40508b1f0fad049e1fc88be815f362c74f8e391ada261c720893d10de3a4c4238ea71096217c07886ed0fb23ca4624870b015e0a92046c06d0ce6023456840af82521a02046c06d004a2b94574818315be02ba036cadd001e01b4076808d0bae2b8405a8aeb053a162c605408d95c602340128ae515be19f456880ef95d202be0a98aea811b003c0368ae30bae2b84046817115d502362eb8ae115ba2ba43cc8aea80db00945728aeb15c601b40468adf02a6028e3258ae8811b08e4571850700db08e4571873f01da2bac2518f31195e2b74007802515ca0c5c71c8c99101635b40a08bc3128e1d042068d751a6a3c1c727882500da2b7c691814f09f2054c6718ae91d121d7423880af0572103c3ee8dad0bae041c320808d186a1a044a9884109a63a544318cd10e16305c051885f01e216e437640af804a2b94575806d15be054c57488f9193d028e29b853d0a5607042f1875e80db00940078ae515c61cfc0768aeb15ba208405188f901de0ae420787dd0bae153457081d30fa219f4057866511ce11244fb82b3049e179c2a583d107b60b1c5f2826d024e05b40338783014218fc291894f0c8e119462b878100d902be0d4802515ca2bac571873f001e028c07785d715c20ae447c882115ba19f44d088e7132a11ec0958849015e12920d4c02515ca2b745758ae30e7e003c05180ef0572103c2eb88f9104219f447381d30352008414241c18a6214dc29e852b17c606f40e08a72837b19f458041a98fba18fc142802303522c22077c8f90f09028e01280a315ba2bac00780ed01de11240e740ef81da00945758ae3001e028c5728add15d20f942eb8ae1050609ac0e781d308f604aa051cdad1d1600946b68c99128e35d46578d3515d62b9457481531a42338c57187c915c2172411f893d1d26360c763800f062e393c71c880b17861d043bd81fb014630d46708141081a209423882390e7e128c7988f070e961a044318b83170a06f44278a73105e20dc35086db146a3c5c07741bd9e623c5c0de40ef8a7e03ba0e7cae50fba103c15c8ae9050615ac1f28d0504d60f44606871908ca284c291814700c21e8a0c8c29d0cd61ecc5c0414197861faa09fc77519062fea08bc67d1042082a036c28704690096571802515da34fc2ae8aeb0b02074c08885690a8e2ba44828124804b2b8c00788a515d601b4224842b086210bc460873f14462e6c0128a6115d601b42158ae317ee003c22488c1114a175c076873f14462e6c217843115ba1df40e9867d0d4228f40958bef15d20f4414d8116804b0a742c58755027e19c441a8a01005219946338b1d080e009209fcadd0f4a1e64574867d15b504ae56e840f086210bc3be88cb123e01840958489060101b657588a515c6003c036829d0246079439f813f0ce220d45008af10052199400089f718ce230460e847b080e1ecc012413f914a003c0768aeb00da2b8c56e87990e4a2ba45db83d10249009643a82d30602009401585c0824b19f44d4411394fe2f8401c406d95c619f411c81e5029e2b8c39f806d11f226c45758113106a2804578866503a61f4c159884d1732209c40b8a23183a2bec09281bb1862198a089c00f01da2b8c4528aeb00da23e411c81e517ee119c0898c99101635b45e189470e8236b408381b50b9235d42eb8d831b16306c5ce8e4f19d205040e98add081e32bc0a78f170e7e3cc43ae84a31e0e0f5c1ed83d10256064474481eb027e2b8c0e7413f9a460374622895310823a4c4258cd110be03c437687d91e5231243858863027e162c05a85d91c6e030c27c869112921c6403d87e311cd06462b582df05c6286a095cadd15fa1a4a089c14f136215742d28a7314d611ec60e8bc1199611cc4d68d2d022618a208bcae30e7e23e408b8c9703f20852036ca61114a08e45748aeb03ca053c5718bf70e7e15ac076800f15ba103c0f181d30cfa0b7c09588e71732) (q (ReplayFast.packedGroup 6 0x360c6c581831a461fb40948ae10b92306c61c86411c8621bc3f98ae7062e06d441280511d3e1cdc41f8681054a1c3c74a8ea7106a19944138817080e0a747988f1712022684563899508f626fc4e68b7712ae18e43588629021a04ec0578e89029e16640e1413f95be1eb2062cadd15da23dc03440998786251a012caed013200941c4409980d2031404c8aeb15c62bb42eb813f071212bc007413f95c202d45768c6100d60a7428582bb0432074c5f1816d027e2e5a0b6c7d1082a2a3c0358adf0dc620845de86270cc6216442982430b36161c12f8ad711d904fe392834f082a02d409f4113853a101c43a409995d62bb40628ae30132309c08940c595da031409cc025184d031656e8aed00d223dc5a78ae7044101a6062806915d62bb41c48113801e0792062caeb15d201a43cc8cf681331e644ec406980d22b9c56e8ae315d62bb467a8c270136003c06280ef00d62bb43388c27030622ec5708adf0b1620d457483e505420262077c9eb1181031656e817902d10266570873f0cca074c5cc865701de08c2034caed00d62ba4571831715ba20d433886e5195a0e847458e9f1e2e326440587bd0e7e35b45e1816d1d8e36b40c180290cca175c56f8d2300d205e43e58139040606d47278113020e0314320882519d224f4721868108e221bc6088077054a20e43ef870f013105e656e88350ce231643518c6e82db2bb45718add0f7a026c4f5873f00d62ba441a867115d60cdc15c840702da060c33288c10bae2b7c5cc81d318c22b8432b80c70f9a252c5ab416d80d60ae43de81830bae2b7c5708407066e0a740b481d318c22e644c28657115a05b20b8ce9f07421b32035c06b03a5042e64c8add195a1b943f640ff8b1608441c540779d3e277a035c06b15da309c0358aed00ee2b9404d80c680ef03fc03b806b071103fe0358aed0bae2b8c0358aed15ca0824571867d15ca01ac57680ff15c2269c0b885fb17ea042a0b8c06b19ea2b8c0358aed15ca08240b880ff15ca01ac5768ae3034605e457541a383c2068a104c41715cd07865768ae90cfa2b9431a8633174e269c480812510b608d4219892b0e46166c39c86f7148a08520bcc0ff02f22b8c572806b15da03fc0b885f30347087457540ff80d62bb457180ff0f9105b62c5850b053a255c1ca40ff95ba2b840b6806b15c62bb43de80fe82db2b942da812382462b9a09dce951d3e134c366816c81ff2b740358aed0472245c5718ae5027630244e680ff13e61c8c0d189a703c22b84572806b15c605c40d1823915da2b7409d80ff15d61c8c14f8917181200dc0068ae70a16255c2c58abd0cae2e640b441e195d2049454781e10dae0de410486cf0b1908e6572806b15c62b745f08aed15e1068e56e8a6115d905c65728ae30cfa2b7c3718821149205c40d1416d854a2184431870f02d908d65448a470511087657087250f32110c14e8bb70eea0c8457482d9151e216c027419d853a2b842c58be3016a102c2d085a716ce0cdc55685d900b60e641ce85c306460c6457b825109490636570844317de087423c844082f32b8405a82d108160a74285858b12ae2f8c556416d889a04320acc341059d04965748a8f0ecd04363ef857680d701ac6138ae5024a01ac5718679021a0564071410d95e604320acc06b02b104960928ae2826f19ec33b867e824b2ba4035833b0ab61ef42e9410d91fe29fa035c09b021a2ba40358ae7026e04340358ae515ce2ba404d89b1054e28e442d86f5033a16a45718aeb0b0204945b2880f116e19f43ff413795ca216c51c86f513620a9c571813714b232fc45b8747127d04965728ae91362216c22489eb02da151c319856f120618b2035cae315ca0434574809b10b628e40ce806b046a06745b7817915ba04940ce85a915ca0434574809b031a199a092cae1065d01ae09286f7120a23fc4818901054605b45b28b7d189601ac570418d82da1f1a0bcc19d0b522dbc0868ae50136280411c8ae10cce2b9457489b110b611244f589ed02da05e42a1818d0ef108e633389ed189508d65718ae5021a026c51c819d17ee08d42d4873f144908d65728ae91362216c224816d15d61f1c31988fb10222b82086cae50136067410b8667021a2df41a24217889227ac1a241eb90c622ca0d8c3a119a105ee0a4817a834b0a740d8419d833a2bac0d281cf869a1a0a0d2c09b033a2bac57085d715ca0d3443388c50ccd0676572809b15c62bac33e8a390cda1604462819d034a138c5b28a250e922ba20cec5810cfa19b44d38adb0bf6177457483810fee28920b8c7970e121c9c3b2416d95ca26c44f689ef045e16da09ccadd0dca32b464c8d7507860bba077c01901dd043601a80c681df2b8401088bd167629b204dc1d3004a2bb42ae8aeb19e229545714025839e07ac47b8ae900ee026c0e7802515d6054c56f8283021a03bc2838ae281df0a0c27387c10351026e575807715d2054c56f81eb039e00941dd82830ad6300c339836916821a1404d8095007208dc12d8c1309ce10ac259865e804b073c03b81eb004a23dc0774025839e07ac2da8077004a2b7c57185030b961f2439981511a2a2b840e98aeb02c62904399851b0bea162c248848f14da097409c8ae90ad605b4390887d0b5e0dec224821682db10ac4c04139936218dc1964077839e2bac0b6807715da) (ReplayFast.packedGroup 6 0x2bec34384cd0c6216f455b8aa90d52214c47085fd11fa0eb42d5404f804a01cc575809b01da160402781d30f4e1eda039c135018a01cc573804f15d223d44d08aeb004a10fc0358ae3026219f439f87c5132a0fcc56089311282339415c87f50c621f5435488e0826b03140768aeb009e2ba457185d7035a2cca062c04f018a0436490809a818b01cc575806b004a074c5738cd701da0a7420a8581009e2ba457185d7021a19f439f84a9069a06b415c8bb1011a111c4508b7100c20312076c02515d22b8c0768b330b5203b4027807315d601ac490809b15ce2ba415c813508922684571873f15d219f447a8127158e03bc3508a97041e232209ac06b00e62b9c15c802501da013c57589210136175c0e985810a8e15bc093cae30f8a1cfc4188ae9134219f447a8665132a2f5449887f50c622adc35482c681db01cc0358ae715d6013c012892115c6026c39f829d0b02335c08685a9069a0ae45ea8b9b01da19ac450410d95d600940398ae719ae2b8c027806b0f8a248404d873f053a10542c08ae90cfa19b4567824f114203b45ea8b5312e903b65758ae7053a10545cd849701be12345af8a4300b62dea06fcaeb091a1f32039cae300e6013c052c67d011901ce57180ed01be026c57580250b022b7c0278ae900d6049c52a80a5021a1e144d0867d11fe240c36083810da22cf409a85a3117613bc0c0859d0caa01cc21f8588826b037c055cc47013501ce56f8aeb004a160403580ab1a8201cc1c883a5075206e40a78b0c821b2bac06f810d0136219c62340a58136003c52b88310f8a1f1c62380a5154e04d44e741278cfa043406f809b15d22bac52b873f024e26845ea81d31416262a093c86717a904362eb804e81db2b8c05140df9242013e0278ae2815f26a409b8666809f013c570802515d602bc570802515d62ba452a80df15c21ef41e240df972e2262057c4af001e2954392404f809e2b9c051404f95d22ccc02784af15d5013e0e980af15d62b84574802501be10b4362858301da12b40278ae90c762b7c3938821134220ac62d884f021a28d438840df95d60094570858303a2013c56f86e30e4e103c03582b910422ef457484b900d619f447a89a10c962c043188bf101f902be012804f15be164c393806b057220845758ae10b062ba433e83bd07b6074c47385b301be00942d48ae9134223d40278adf10422bac5708a3b0c221b8c47e8ba5089202ba06fc09b00d32334158890b08ca049a027c02515d601ac570858315d2013c28b84b102c60954222806502fa326c3e782bd180201740d980df02520702027caeb009e01a45748ae1172e081a034c069009e03b45708aeb184e0f12034c069009e2b845758025070d04e62c187a680d32ba4325867d00d62bac01287dd13d62b840e882b90e7e160c09c8ae115d60094035804f15d226842c181d117c601a439f88f913d62b1c36c87dd07d60ae440b8b0f17aa11ec10a8afb02ee09a40fc8a950456043c2cd86a904b20b1c4e38c50827306f4262847a80d31f74570858303a22f8c1f582b9087e142c529841102ee30541158bfd0fb623642a98068809f2ba40278b328253074c109404f95d62b8402783c481df1cfc41788170cc9013e0128ae900d614ac47c853702522ba45cb8025006a03bc02a8ae9004a14f429b8a8f11f214ec02741298136053c27c883d08d901564f580ae809f01ac57587dd057200945708583016a27f43318287098e13145fe8190804b2b8c1c4809b15da27ac0278025121a19f44c481290db21cfc02a412995da2a0c55286d6809f2bb40128ae30712026c0278ae911f22de4552873f13d623e44d086d90cfa265402ac215146204a2027c05515c601ac575804f15ce1f742908ae103a6162c5f1840f0349044e162847c809f2b8c027873f0712281c04d4055804a2b8c1c4809b009e2b7433888350e7e199440b80870ce21cfc57689eb158e271435e8054809f01ac1c48aeb15da0b0c027800f19ea2b840b1811315be22ec221813904aa2fbc600879308f208b4265826f0c5204ec0bd81d309022a2a09dc18d03a504e60128ae3009e2b9c5768add0ce220d44e9831b0b2e194409786650fa21a7434b4113809e0e240078cf515d612bc0cb405595da1b6402a8994810f2434576405593362be42b989ca809f33d40438add15d6074c0ce8aeb15c633d402a8adf010e2b7439381d3109e0ecc035804f05862b840d58a0c810f041402accf515c201ac575804f088601545f7811280ab2b7467a838915da2bac5718ae1106a19c4035850b05860f9409781d30fa61f443328b990cae04e41c4809b15c600945758aed00d6021c02a41399662120a089c8d1022504a65278a2e82272fbc642410d95d218ec17a85ef03d102be51d872b144901a614c8cc680ab2b9c15c829d080e2cc44ab82c4809f09d40ac402595da04e40348aed103a02bc2058aed004a27ac0348a8f15d601ac571873f18c21dc40868ae70fba0a742eb81d315c202d4392821917460d3c33e804f050e214c2b6824f143e044c1d981610cca082c4108055098904366678aec818b2b9c14e8beb16f60b7400540af95da0094571813f00d62bac571806915da00944f58c610e7e1dc456e87bd018a175c33881d3035e34d464c880b195a1b9404c896b1ada1d046d681071c9e031c71c8c351aea)))) (q (q (ReplayFast.packedGroup 6 0x3a009ce4d0025003e0bc81970b89002e575802500162b8400f8cc10016013c56e8ae315d2009400f8ae1001e16a44898122801f2bac012801f087e002c570800f15c601ac00a804f15ba07442678835021a0d4c1aa8054802b2bac00f8ae9001e013c56e8ae315ce219c489400f809e2b740828ae91202013c56e800f1342066a007cae9004a007c01a8aeb087e002c5708583009e2b740358015184e003c4a18ae30e7e305441a869f15d6142c161843f15320a742038165160a037a00fc12f009e2b7400f859315bd007e012800b15c20744575801f00e6026e19d88ce80e7007c0278add15d23a24093809b00e6002c570801f01c501ce503807300ef164c691407381da3a7c0058d831932013c56e86e5195a02646b688ef101625ac3e58ae10b9233fc3f584230d96393c04d80731c7230d40358ae7062e33840b48ec71e2e042c63c893b18d63a9c4098b850e1e02bc5ac808512720e9c43084b703861a0469a8b74803f0094059800b15c2013c56e80ed1d3e326440586e5195a02644b587cb1b061fac035853702560e840938d6d013617244778cff084601dc093809b004a002c570804f15ba07440958217016614ac575806b0ee22b8c41a86710cca304c5cc80c7003d01de76380b7018e2b9c72786cb1c720c5c3bf8c350a12056463c893b018a05c45c2870f15c636b46228b970d023a2c0a488631e2e3a2c26d8171170a0e845ac87df15d601dc0c88d0f015504ae05980250a6e14ec0768aeb00162b842c1804f15ba01ac5748901024e026c4f58673199e2f7c573829d160e037c5cd8a22824f013c089c9e515b902ce059800b02072bac1038ae081df1ecc25340b78ce602da059cc27004a002c57081d101662bac012800b15c204e2059c00b15c2009457581cf013627ac077802500162b840278add03a22bac2c1806b0ce6333c573829d15c615045cb8a75164e11ec5cc8ae91312066c4fd897f0e7a158432b83730166015c45040ef809e2b7456f858e81db013c56e84ed00162b840778aeb01da0f12077cae30e7e03b464c880b009e2b743728cad013225ac00587cb0fd6360c6b688ef15c2172467f842301363c5c035864917ee281c5748e8b1c722b9c72786cb062e30d46708dad0b26306c56f8d231276080c320810281db026c0058ae1009e2b740128aeb00d627ac0898127025614ac57181830e7e20d43388adf0ee2199453580ef182629d45cc8827018e007c57480ed0cc6214c578879f0d321a8c3ce412b813627ac57188c1025503b64aa895115f627a200fcae703a2007c076412b95ce026c4f5806b15c61cfc0938771009e2b7441a8671004a002c57081d115d6160c06387ad15be04d42b08aff0eb2072c0998b990d462c7423d86570da62fe40954135938a19c45748b0e8257019c0e04127809e2b7433986ac8157215c0ce80aa80a30e84028410d95c61ccc42741039d8e2fdc07fc6491c721a0474580e903d603fc0d88b850e1e02ba05bcb4114e2304a055c18d02da03c2005c5d70015015609d8ade80172bac012800b087e0154055804f0b020a740d681c7067602dc57440ff87421742005c00b00aa2bac012858103a6138a005c10d0016013c56e812a80172ba40558055001600940278aeb0b020a7439580b7004a0d3446288dc801700940278ae915d61604055829d001602de05b8adc80172bac055829d004a16045748055069a101c21688b908ae09e407f800b08ba1dda062c67316c2134c3578e8b127626842bc8e4e80ab009402a8aeb03c502de05b813280ab02ac574805515d6009421f850b009e2b742d4864917fe1604571806b0576244c0628b290f9903165718671169902be3ef885702f603c452580bf032d01ce0578a011472240c5b6405595d602ac14e80250b022ba4035804f15ba2b8c49088330ce2026c09a8adf00aa074c39f87c50cca02dc15c840716de167c2d281030892149c0398aeb15c61cfc59e829d08f60c2c3e681d50189040e01281d31242015404d8aeb01560a742c0806b0572101c5b785470ade049c571873f01be2e6c5ea40b795c61f1456e86711066192408189a1006e30dc593838b141e181c05b869d0b610156027805515d102ae0d180ab15d6009417841a395d22b9c0278054815724845718ae70155067679582da832f3ca416d41919e163c620c6cf31195505ee7988a5082f33cc442f416d9e62118a0b4c471107d056667e883880a3014441d414999923a5209fc11715c504d60468ae2826705a4571411393aa1af2061c2bf15c9015656e8ae3106627243398b19120623fc1c08b4307e604cc304869b0cdd013e0128aeb01862b8402a804f03a2222a061c5d70269015609a8c27026a009401a8ae301361eb456f8aeb009e04d4012813f02920154571890d0cfa026c4f58ae708f601ac298853d0bae2fdc5708537018614ac3ac811307720a0c27983be82272b9c4c4803708f60baa02ac025026a14c429b813f15ce14f401a85d701862b8404d8ae30a56013c575806b081e0ae43ee805515be1d64089414995ce1e64452413f827e309c09a413f826a009401a8ccf013504ee4688a52826f238c556413595d600940e9804f022310b408840ed850613e46538c86818b05240fb407395d22ccc2d4873f10621f1c4d088f50cfa19944ca80ef17aa209c4dd89c3149e) (q (ReplayFast.packedGroup 6 0x2dda01acac5032900c657181d300a603b4018800b006a2ba43da8adf0e6621ec5394053801600d4027c97b15c900d6571867d006a2b9c571803114e6230201acaeb00b22b74076855d0016013c5728adb00fa00d41ac82730bae2b840e88583031e014c049407d80b22b740278ae515b6105457180ed00c2276456e803100160354575842d0aba2f1c2c1818f0172046c1df863f173624bc63a4035809e2b9456d8aeb085a016456e80ed0016175c570818f006a014c05b404f95c61f2402782b900b22b7457180c1057a2d7c059809f15d610b4570807d15d60bec19280ef0e4901f6061800b15ba2b845758583085a0efc03e8033053a0c0a027caeb15c6013c061c47b14e5013e0598aeb0182240400580e9085a01642eb8ae1009e2f0456d818f046103065758ae300b22b74076800b00321f24029c02115c6157457081d10b0630ec2bd805281672b8c076855d00162f1c4ec409f80b2105456e405995c6175c02c809f12262b9c570890101da074404f803100161cfc1268ae50d1615745398989068e2ecc4c58a23006e1c045758b9b053a013c67380b2813f03b4018800b0e7e0934572855d07da175c53981d31182288c570877115ce2e6c027809704462d7202cc68b1202267452d89a9192e257c5738037175634fc57585d714e611ec14e8ae119ce038a018cae313b200c4575405595ba20d4637405383a2027c049805315bd00d61ad83d8803f337469a8dad15c6015400f8caf106a049a018c035087e0744018873d15d1014e5718821160100c6492881c804b2b8c012803115da08a2012c00115ba20d4345871500a6000456e805915ce20d4345802518de059c07d405395ba2b9c30789c90f2215940ef81748063016400080310e7e2b7457389c9106a1a2c0604031801603b412285a900022b7441a868b0062030c61e84e90aba10d40a7873f19020a1c1a680530f9229ac33281d315c229e4581876314ee032a061c00b01da09142d4855d086a074c4938b1b0016074c3da80a115d200c400589a10409027e31482450c2a3432029c4350d86074a018c00b0062240453a805280632bb42d482c08003047c57689d90062002c08f800100a72ba4013c8ab15d9000600580d9048a21dc00088d115d6110c18f8233045a00fc06a8965004e014c212824f0b162bb448080b50816074c3de859b0086213453b8c530042027c09b8663018a1862029c06715d6162c5768901050e014c14a81d30f921ef402184e104620d9448e83ab0cc5014e1438aeb0b162bb448080b50816035402983b7066e1d0c33180c31266295c3a640c38c3208c40214053850e02d43b98d3906c22564331404383a61f245f1400180162bb40e9804312020004050809d00a60d2c143812b15d5014e43680c280870d2c005824501aa2bb457483e9013a144432984df123a09c41b8400192020004005824501aa03643de87d10fa6194c2cd8a9d0e72010c12280b5081603541f4851109be24741188339051a14cc5ca404380a614441f68ae50762010a029c00b048a102c62989010696002c5ed809f051a26742f28125174e2014498839280872f840c78ae68063102c00580d5023e2bb406c856f029202d407584e902b22404549809f10ee00c4029800b023e2bb40a480eb02b22a4c0a7809f048a15bc021816c80a7036c21c8053028a0d2c06180c9133a074c0a78245186602d42728623150204740508119037608040b581fe828b053c122866109ca188c0a2811d03fa0462018c00b013e091406a83b3106a00c4031416d8c5207bc04b8d3115d505ae4ac83968087002c0a7824509d2010c52e415995da002c574856f184e30ca075c56f01aa2a4463f8a8f15d209141f4833717ae0bfc07583ce8293317c08fcaeb165e219a06dc18701b6259207dc83514ae1cfc0b940d995d600345708867165e148202cc05910ce2baa02cc00b00b21f2457088771569018e0e984e480b3002c4698add00c62b9c02c814f0f922b8406c8a5b19de2ba2062caed098203143e840d995ca012c5ed80ed048a13bc0c081a11136074c4d2409f89d2002c571801d00422f6c5758b8d078a1bf44cf8ae715d2033452d8add0292027c1db85f30ee5027e0058ae317b62bac1e284e90dfa2ba400e8021133e0a1c5c68ae7085630bc698856314b62b741f7849f019a124c08f8149088609cc06c899d0ade027c12280fb0be600fc43a4149806e19f45d340e395d62b9c14e84070f661ad4071408b88922bac31f808a81d72f640758b7282772b941f6822d13ba01043a9413989f629045848ae4826713ec520813315c904d61408ae882670ae411d40c195ce295c060405980b2002a02ac16b1a6a1dec02a412b85ae2b62093cce30a5a32ba02cc05915c5048e56f82450096235a086c4db18ba3382082ccdf01bd03b61c48ae314aa2b8c5d68aeb184e2262074c9a307da262a071caeb0b1624d45e74015995200546498c6a81bf2bac2c58295071a0e6c24940cb95ca0fb402582b918d103164ce890d153a26e205bc63f0a3e08b2027caeb0b0610b45858d25009d003e4228b8515d63c5c251800e81670af426840ab809613e411d827f02dd01f608e8047062a01f2039c58b009d01ae62a80cb0892125a02acce3003d013e58583be804b2b744e48cec803f12ec6834015955e03a2007cc49182e) (ReplayFast.packedGroup 6 0x2b84098400f97721f14332800f0193224c1174027910a009a063c33b15d2241402a40c5838a072457b40c387e22bda060c87f110a166a00fc065003d02f64c780150c7902e644a88930b3502de0b2832680df243c0374073921e01ca03ec90f00f9028e48780a281671dac1be403f8556243c3b5803f1d4502ae0b1821a813f0ecc4188ae103a21292031c06315d500f60848807007a3e1c1da40938f2e090a048cf291e56128c78a8f188087010c118404589d20112045cadf009206dc3b040418082062c3c3408983ae050c0f8406f884e022201fc03f013e3a4201fc03f01263a0201fc03f012239aa01fc03f0116395201fc03f06fe01bc38e403f807e38fa051c0871c9102866c98da8813f39f4049ce6701233944045c03f1c75021e705808680fb382403e40739c0e01ca044ce0300dd00fe1318703007e38b2043c461007e38d203ec44b007e38ca039c421007e38c2037c401007e38ba036c25b0312057409e406b84a602440444063806a28ac28c8ae6805b19d40164059800e0ad2012ceb3004a3ad202ac9a10cfa0052028cbc5131d000e001862c809712f42a740458a26060426e4043875e2564574403f9c52225a01aca2b179500c6250814b08e500b631986b880571f1c3e2802790fe08ba012c96112ba090a00fcae70a260c1200acbc9131d000e421800280271bcc001400f8bbe000a006c5db000500262d680088017107c0044005817a0012000cae315d6002c33e800080172b8c0e98a550061000600f8cf70016003c0008ae7001a2e6407181d3167a19941d9800b15d618ac126818e801b007c67b800b15d60004573802500262b7c0a7801515be33dc0058aeb001e0004573873f008a310c6778ae9018600dc14e800d12ae29bc5cd84bf14ba009c0ca40158c5200540e980ed00fa027c5748c3b03ee314c4ce82310ade028404880b9049e232c2c58b0a804f01bc291401383a6009400985af173621f42248389003e33dc0058aeb001e0004573802700562ba404e8a7d17120544281402b95ce030c01b829d001a255a013c00b15d6314c04b8072804b007c67b800b001e000457380ed0dfe018c0e98b3900022b9c0078aeb001633dc57280ed003e1bfc31482b90ed2269404882310c7e056c0128cf718d9009624a88cb08aa114454f401f99ee004c005800f00022b9c00f80e3048a2b7c0998a27144a2e6c4b8401f95d6127c0008ae7052633dc009800b001e101c2c5873f003e009c0128adf001a2b9c2038449085e10c458e847b060221dc116803f005633ca012c497144e13ec6218aeb0b16127c24a856f001601b456f80ab018e00942b58c5701860a1c6108a7712620834082402799ee000457380130016003c203806d15d61cfc00f8adf0156031c006849f0526009c2248b1d08f60c2c073814f08d5009e009873f19ee2bac2c58497125e289a00fc00d0b16127c573806b15ca08ec43b83ed16aa0c3c02989e30892022c0b086de801f003c009c00115ce1484110400f806a009c56f838902322ba47838e8b1ada34841578bc3005a2ebc3a087eb0e663b1c0008e4f0a422b846c185c911de33fc21186cb055e2ebc6c188ef17861d0457085c919fe1dec69a8dad003e01643a58ce9021a32a400980510362003a01ac02715be1ccc08d402d80022b9c25b8c5e804f0004573800b004e1aec5748118804f0304574800b004d0006000800b15ca25ec01680ef15b900b60168aeb0002002c572873f018a03542908ae10b16003402a88c102ae02dc27d8035037e2bb201acadf009609140a780430e8600d202ac877001a162c05a811d07de1044195813e805b00040058ae512f60462000c00b00aa2b7c0008ae90a422b8400ac14f01da33ba000c087002a148457080b500aa2b7c00580c101b2024c4c9800103a603b461d8245029e2bac016858b0c7e010c39f8a570462339406f408795ba036c574800b00aa2b7c01340558bda027c065402595d22ac409a40159382021c4ca89a7019202cc0058ae5004a1cfc00a852115c2015456f809f03a6008413f8aeb0c7e06a407480eb0146051c2188a2102c21a4425f8b9b0aa903ae43b800a81d32bac217828f0926047c5cd8a268193015456f860b0a4202cc0058ae5002a074c3158aea81472b9409d822d170e093c49b40558016009c0514025816603ec56f8025188d005637f800b15ce032400a80e91382021c4ca86a700a903a606280b3003a006c00c80d50c96193c63e401580162b9c4e08015064a2c84363401595ce192c00a40c98016038c064824d15b9038e399824515bd03260058ae701c62b9c4e08b3d15c2032457540e39382021c4ca885d01662e6402380d507e6027c5708245162e2b7c32580eb15d215ac396828307820f3464688bf170e03a457e40c981922c8407140ab95ca0c3c055408b80420074045411f947604e200ac3430015004e00a8012823b2b9456f81230849010e0218aec82371cec57640c7818e2bb208ccb9715d901b60368aec81f715f457640ef91ee2bb2075c48515d903a611b8aec806300c42b440e38062226206dca5b15d903664358aec81970cc457640c980620f12062cbb315d9030e5d38aec81832b6c57640b9940a2bb205bc9f715d902ce1998aec813f1f4c576409392022bb203ec7d115d901665718be9024d014e57381330c86))) (q (q (ReplayFast.packedGroup 6 0x1ce0fd80c300e6236a073cadd195a1b94156406580ca1e2a020c1db008103863f28cb281bf11cc5aa846e812f025c57340d581aa3972067c0cf103d01ce6d18072808b01146bd40d9808a0402013c3e9004d01fe27f807e810f0adc04340ab869a02aa06bcaed0b0a07741aa854881432b846c185c90141034e2a4801e80970c3c18a804a814b2b8c05240a7814e0e3a038cae30cfa01c2066ce4f15ce207c4128c93019d010657085830c99005600e8014805b010401640b1845a129c0694011882a02d414b8010804f0fd442e8ae5131e2464013405f9ada172402f40ab867e0cec5c98ae8812f097c0c98465026901fe03f822d094e021e13b8ca280db00840118ae705761194149850b16250096012825d005901465818d30809704f40924045810e351c06b82af1a4634845a28d48808702c4576402d805a3aca020c261004900b675a8939008500ae01b840700a1005e57284e701d5004600b8011094e16141c5402995ce00dc31e8b150611007e57180b8802b09f40744013912e2bac215877f18be00a456e882103a610d4289855d0026268433e888315ca139c399802d0a26220c5728733002619f44d0802915ba019441081d303162cdc3328ae1076600ac00a898f006e007c0708315024900b626e85a30b3a199459b83b315c2347c00a898f006e007c0ea80ab15d500ae21a890100d9004e0158821086a144c2d48045002610d42d487330aba20840e9818b03120364025867d0a8a2cdc5358a7514e62b840848aea805319c441081d30a2600b44d0888315ca1ccc44686651a062cdc01483b3024a04dc1878291120a02f2016c02b104210d428985a9008a004c21a85a90e661574410867103a6062c0c48b3700961614570401389ba139c57285f51362140c016801301bd00ae04b802b0f620102015c097005601060998ae08057025c56e855d0256074c21a80cd0a2600ac57284e70082046439784dd0b4607543118147020903060a38622812f039c34580c10256074c21a80cd0a26157408d855d0a261a2c09581d3086a03340158ae509ce046439984dd0b462cf404b411b95c234044418ae509ce1cbc08d84dc81830304073c7bb01cd030609581d3086a0334289855d0d1604c42ae843500562b840608d0882632b9409d84e702320904399872f09ba2cf418785a315c2271c2ba81310a3904ee57281190aba139c0e98435012e04ec2d18ae10f921512095c1890316129c26c855d03a610d4095854481c3038400f413d83a22b82095c4350a2604aa070c0e10601025e572872f03aa188c3b4814d012d04ae09e81d30aba10d40c581890bae04ac570413d89ba220c564413b9a022b94273872f062a0c3c68641198b3a0462066cd190efe033462f40e78f720322066c8971042157421a80cd15ba0194014851302721ccc33e866503a60ecc5dc8ae101ce031c684413995ca220a099cadd00ca09540994121824210a2066c0290a2604dc48281390b5214bc29c8b9300aa225c44980cd112e19c441085130e66220c332889516862b941d98d0314d904e60148435030904de2ae84350ce220846848ae1106619943988b43112504d60338aee81cf340c57780e7024902ae5708583015504960928ae0819b0334073863c823313ac08c406d83a2157403680b18b0a02c2099cadd082a21a2014c02901921f4a098cae111062b9444688970a26340c31488e5015a08c40a687bd0c45037e57280de825b395c635412b8b0a129c2a7412781aa396a082c06b020903964e2868b131d034644a889315e501f640c807c814720640514087810e0392035c0d100d503ee6d080fa824b16145364123998a04b4661406f8d1a01ba03cc89300f1047e2c0822d094e287208ec67f055228aa08dc00508c9025e04b8464807b2b0c7ae803c80e736dc03940d3852e0e2a01ecf1b1e521f6401e405f84ca01ba020c05f01a60102082c1050459046612583fd0ab1043655d8630821316442c186d6820b129c375403f97ba09ec4ff89b7007d00f611e8809007903ee3f78072803f007c57340ef9112223c11740ed8fe201ba075c28305d903a626f833b06e901b60a3806c81c7033c72d40df9102221c11740db95ce0a44209830a81b306240c584bc809b013401782e881873064039c9b700e501be4db806e8163129c28e402b910a00aa035c1d906aa02c403540638a16018a059c3fd018501ce1c18072810f02cc6aa407d80fa243c0438e4a81ab01f472340cf80fa3912063c34d018d0106164804081932254064407f887610f4116400f934211a2002c00f000a2e2a03ccae3112a2d0a03ac9a1131d01c64108b36800b01d4007807103da14bc294853915c61ccc0028b3d00f22b8203ac071001e07b429785290a722b8c399807480e314a429c8b510a7214a45a5800f0a5e14e403f81e700e22b8c39988211645024e3cd809280ff2254449807915c2312a03cc021003218a405680ce80eb2b8c041807500f10016571807f000a01e60fa86591645003e596800f15be14a429c86ab0042006429780790c5207dc4168ae30e662c8a03cc00f15be1cac5708b2d0a7214a406a8079167a07da06ac53915c22cb429481f11679032e1c28e9e801f2cb429c85290d5614bc007807903ee0924571873f1645003e29c852903e207cc1118ae104922b8c00781f30446) (ReplayFast.packedGroup 6 0x225c20e800f15d6160c09c85a30a161674036873f109203f454380a9000a08ac0b2809f01a6154c4e385231432009a00bcf310e7e220c4498895127a3a4c6688b850e1e005c4318681016a24c4076863101ba18cc51d8117023a2e6c424403181a2002a016caeb15c200ae00f83c4804b1cfc09c882116020ae451d872b006a018c3ee8176802f2d643ef885714a203c452587d9017e3ca2005c88d00162bac09c801f002e2b8c338802515ce0a74571867115da157428b8733011a074c4278cf1076602ac02588970c7900960e98aed15be057c0a7842d0aba33c458d82e5000a05fc02d401795d6002c09c819f15b9002e00f8aed0aba2bac216800b15c207446938017018e2b8a00bc01f15d6002c57083c515da157421681d11a4e0cfc76388831c7232644058d6d02822f0c4a38741014635d465d80cf0b062b94370808f00e20c5c69a8e4f01c633f400b814f09f2054c3488ae91d12268401286731726001401b889708ca0a7405e80fd0a16022c7988dad005500960a98ae9029e10b427c8691067e2b842c181d115ba2b8c33e800500ea00dc018401795be060c038888315ca002c5708adf003e2bac576855d085a074469386e1011e2b7401e8add00e2220c57283171ada32644a38d7510162f0c3a0800b197638e472780e315c217246c18d8b010203ec49e8c9515be1dec69081410146033c67e801f15d60f14576855d085a0744693833f1d8e160c370808f1a6a2b8c33e8727000a11946d6884f01da1a0474a802515ca0aec03680fd006e01d44c78ae907ee005a012cf31004a032c1aa871f005a01fa01eccd7082a02d4571867d0e4e208447380050082119444b803f023d00ce20e8031912e03f2005c00b003e2bb4575855d15c6074c57680c719e1002e00f8aed15d610b4047855d00e2220c57283171c7232644058d6d02822f0c4a38741014635d469a8e4f104a002c79881d30066053c27c81530d2211cc5748e8909361274238805115c636b42c9873f0ce2041c6918b3d01c61f945818ce10062070c0248073032a24f40e28e93009a3b1c01e405195d6220c572803309f2007c576842d029e1a44047807103a615743708add15c633c420a867d112e001434a404d95ca0ae42d283e10fad00ce56f806515c500b627f803e804b32bc56e8f07107e3a9c4228b83170a01347848b59004a00b2005c55d15ca0aec27385a30b3a2b8c39f867d00ca2cf456f814f187a074c24e80510c5e0c540248195018a00cc005852280a3053c028403f80c2148a016cc9916b20214016803e811f007c0cc40819a6a0202045cc9901cd020656f8d210ef60382038cae711190196393807080732b842e48d831ada326401c80ed02a900b609180650059011602287ca80b30ca402c402b838625140158ce11c8204b401ecaeb09463c1c78b803d1d3e1d7441d8cd10101020e44b88be809b3c1c0264081908a2e147838aeb1e2e128c041403189f200c2026c04d01221f64525808101e100f641f8ea7108a2e0c4258b850079020e60b803c8103099c42b8c1709463c52026cac31e3901060208ae08077013401d4025844e009203dc0d9014101be202812080cb33143748cc28077393457381270075016e56f84f901be022c31f403b99c2278401d402b83f600aa026c127132d00ee72080d50ea100e65708d830b9201ba017c55d09c900ae2e480c2804f019c0324011912e009c5768aeb053a10ac67580110c7e142c3d9858b126a00ac20a8add0e9e220c57284e708ca0c1c02b804d00fe116c06b402b95d60a74285842b19d6004431f895715c6162c170873f12ee05942808aeb053a142c2158ceb002218fc4ab805b0055009e575829d085633ac008863f0a16009c56e841500b6225c4ab802b861a0c545728878804f225c571868b15d620d4285842b0f661cfc3328bb50fa61f4401589010072009c2f0402b95d6142c2c582e10e7e20d414e842b19d6004431f897702ca24d42ca868b01de255c01b802b131e2b9442e8465117e00bc577402797321f443e987c90d162bac2c582e1106a10ac4bb8165053a33ac28587b312020cfc486803911522ba44fd824f0c0e15ac453879503262ae404a84fd029e117c1b5834915be217401383dc80232bac2c58ae30e7e039403d80830022029c1ab401181ca020c03d8aeb0b162b8c39f8011112e02b4285842b0f660a7456e82cd00222bac56e841101ca020403d858b05c22b8c39f8407112e023c01d811481cb00442038897015a2bac2c5850b08561ecc14e839706960f441a78bed15be060c56e888d0cd10046008803b003e192456e8aeb0a1610ac3d9829d111a2bb444b866b094e2262008caeb0b160a74285842b0f6600ec0728add082a0044075caed003d004656e8a5f067e142c00888d50cd2015457140e595d6162c0538b69007634ea053caed15c61cfc41a868b099222640028556811f00ec056801915d610ac2c5829d126a137c598850f15d62cc4215858b053a24d421b803b015a142c3d98c710032137c285829d011d00ee056801915d6142c21587b30b160a7449a8ae9086e137c0538aeb0b162ba4598850b08561ecc14e8437126a006426f803b168e08b4127889315e1029e56e808f882a2a8c446403b95d2023c19e80a7007621745a480e515c503a6573831108060c2a018c03106bd)) (q (ReplayFast.packedGroup 5 0x190c00b896901b62f9a003c88315ce00444418ae5112e00bc18e8015112e00bc5738ae9002628644418ae5000e00840118037003610540338add180a20d401c401180222b7a01cc097012500be5738883096a08ea00ac03b005e02742b08883002a2b92019c4490a3d00be1fa8138801b1cfc01d80d10c522b740178b99001900ae0e8855d007200cc680802a805f0744017402b800a08c200dcae7057600aa008cae5002100560118014801b074c00640198036006201dc0b915d9007e00f82e48073007c1034035803e15a2019c01f113100c600f8042805b007c40a401d803e151a00cc019003a1a52015c46515dd009e0e680c0804b2bdc059832900dd005e1d1827f00b1004627c823b112d003e575842d0c7e233428f846509fe08b444189e2801b161405d400b88760d4c043400380f2000c570888d00222b9a001c12f01d601e457081d115d6007c04d801f00062b74744800d001601e4016400b911a01dc0058e9f00f2360c64c800315ba1b9465680991ada23bc405896b0f962b842e48cff0fd601f40668e4f110638e4071813915ce0c5c67081691d8e3c5c08580fb127631ac7538813170a1c3c0578b59010a24e41d38861096e070c3408d3500bd003600181128017000c56e84ed00f22b840058aeb0055002e00f8c991016000c56e86e5195a02644b580790f961fac6c18d6d11de2b842e48cff00fa3c5c09c8649110622345748e8b1c722b9c72780cd062e038c6708dad0b26030c56f8d231276080c01c8ec7110603fa001c01f15d603ac0e9811115c6000c3e387c50191000e5718ae1000602d40758aeb0b0604e4005800315c203ac5758071018e1c92005cae70e4a335c20a8789112e19f406881d117c602e40818535000a119407e852301e6018428f80b0800701c40018adf0e4e003433e882101d62bac570858311ce074c0688ae911ea01544d0867d15be208409c800b021e1b8c5de80330972001c086400d811e03ac0018adf0b261c9c09c82b910422bac570858315d219f41de83db03a6239c2d9800d01d616a433e81d315d2268447a800315be20845758ae10b0628ec30886e311fa2f8c5d2844900490036005806880072bac0018ae10172081a001cae115d603ac2c181390006145c258816304aa11140be8c9b0f9e0af402e81b3111a04a40bb400380622ba447a89a1001e18ec55082b100060034615400f9d1203ac0168ae911ea015464c89471a6a011403d8d6d1aea32ec03e80cd08e2360c6c58ae10b9219f44d088971c9e003c3248caf1d8e007c575875d0b063c5c09c8dad018600ec41d801701d600b457488f500aa2b840e8867d1342) (ReplayFast.packedGroup 4 0x72b8c575803b02720034068855d000610b4003824501f203dc5718adf0cfa02940e98ae1005a00d45e38005110611940414007801a03442ae800b000610b4571867d03a600b401a8005067e031c4418897112622540048b0718962b845e3800708ca011c29188bf00ae164c07a801f01122b7a004cae300062b7420a801918960024570400781a2000c003802a801b2b8c0e98ae7018e00d2004c0090019002e0018883009d0026446800795ce001c4418010800f004c3998ae70522001c4418ae5061e225c01d80d103a2157411d84f109ea005c224800b005a1054589806b06120024030807f004e00cc112821f01e60092005c897000e004c56e800b0076220c399825b002a069a005c0c904a6220c5728ae7047600ec00587330042112450a800f0076161406881d10aba007401684f509e22b9c148830f10ba0fc44c780bd006e00a4004830917ce019c41a86230f16116405b401795ca2b9c11d84f509e213ec068855d05220c3c321801501d2036c5f38026802b2b94573823b09ea13c427d80d10aba0a4418781d10c86014c05e80e901b621745f389e30c46114c01840138e662b9c148803b000e220c572830f112e005457480d10aba08ec61784fb09e213d4224844f08a6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x400084008000400000880002000000000000020008000000420000000000000, 0x400084008000800000880002000000000000020008000000420000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400084008000400000880002000000000000020008000000420000000000000, 0x400084008000800000880002000000000000020008000000420000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000400000880002000000000000020008000000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400084008000400000880002000000000000020008000000420000000000000 (by simp)
  refine peel_all [53, 58, 87, 101, 157, 175, 179, 202, 219, 230, 235, 250] 0x400084008000400000880002000000000000020008000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000800000880002000000000000020008000000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400084008000800000880002000000000000020008000000420000000000000 (by simp)
  refine peel_all [53, 58, 87, 101, 157, 175, 179, 203, 219, 230, 235, 250] 0x400084008000800000880002000000000000020008000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
