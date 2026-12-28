import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be27c4781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x136e6627e)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf45e1258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x128649276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3344e88d)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10de14426)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xdbdb035e)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x14224447889) (leaf 0x141e7c284)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b264)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x13b66f4dc)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfbdf025c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11f88e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13065927a)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2dc578a7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11361f26a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xda1342280d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x144858)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x114197) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xb155b2b4)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x138840)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e899) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf85e925a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e88c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c5b897)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x12689c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x144e82286)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13e2744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x124e42274)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x133836)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x13e675282)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x115623444)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11ae2e26e)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1035ff3fc)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x137e6827e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5b036)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d82a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12a64d276)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2d44e895)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1348b8)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x16224446889) (leaf 0x142e7e284)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x112a23)) (.fork (leaf 0x13e2744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x11b806)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122e3e272)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12f82e)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x17a2ec568ab)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x114621440)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x11ee36270)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744a88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e8ac)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3d802fe)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x13d84a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c4f89b)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x145e84286)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023f460881)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x126645274)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023e440879)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12581a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1428d4)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x130830)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19224444809) (leaf 0x134e624c2)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe3fa)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xce595242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13766727e)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x12964b276)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be33c4f88f)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10e615428)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14267d284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xed5d3254)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb6565234)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13be704de)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744a81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfc5f13e0)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc6d8623e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x13165b27a)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c5b8a7)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2043e)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb255d2b8)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x11de34270)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x105e04406)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c336)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744d895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf95eb25a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc357f23c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d653278)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec4e89b)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0xdf5b724c)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x13625449883) (leaf 0x145683286)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x125643484)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xf61cc35863)) (.fork (leaf 0x16629451883) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f677282)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde13c1780f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1346614c0)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x10e195) (leaf 0x14585a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14785e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11be3026e)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1422741081d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x131832)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x13866927e)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf75e725a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc157b2f4)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13c8c8)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2dc4f897)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x110619268)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1438d6)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4e89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13a844)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10ae0e264)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf625e)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17e2ec578ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x114e22442)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe2dbe37a)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b288)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f899) (leaf 0x185703604))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x123896)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfb5ef25c)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4d82302)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f65727a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394568a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13583a)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x146685286)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x85)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13b846)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10d613424)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x11218f) (leaf 0x14167b284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xea1541a815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13f8ce)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13783e)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x13623445883) (leaf 0x136e664ca)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf4de2258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2bc4f88f)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10e615266)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdc5b124a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x16224447889) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb5d64234)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12163b272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10960b414)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x13be70280)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xc658523e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x130e5a27a)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c578a7)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2026a)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe0dba372)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1448d8)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1388c0)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e891) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c244)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1408d0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744d895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xf8dea25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc2d7e23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x104a07) (leaf 0x12ce52278)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x14227c4e89b)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x110e1a432)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xdedb624c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x144e82502)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf0dda256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x125643274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x14e29451883) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1338b6)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13466127c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13683c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe3dc024e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6b8d3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b62f26e)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x137e684ce)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d8aa)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13c848)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3544e895)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10fe18268)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xeedd63aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10a60d418)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x13d673282)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfe5f525e)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc7d8830e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13365f27c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac568ab)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a512)) (leaf 0x1ee3cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11f637270)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x107607262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13ae6e280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc4581300)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13d8ca)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2d4568a5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x111e1c436)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84506)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12c828)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10d613266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12589a)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x140e7a284)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1308b0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f84e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de39c678c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11762744c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1376674cc)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf5de4258)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x129e4c276)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c5788f)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x134838)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14267d4f8)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0xeddd4254)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb6d66234)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x109e0c416)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x141852)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfcdf225c)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc758723e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x20220438861) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1622bc568ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1aa25449815) (leaf 0x148689510)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb2d5e2ba)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x106605262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd259d338)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13a66d280)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f2fc)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x12de54278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c4e89b)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11161b434)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x16625449883) (leaf 0x145683504)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023fc60881)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ce12266)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x142854)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15224444809) (leaf 0x134e6227c)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe45c124e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d197) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe7dc838e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x11c63126e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1318b2)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf7de825a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e80c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x12be50278)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c4f897)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x144681286)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12b8a6)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13de744e6)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150870))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac578ab)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe35bf24e)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4d62234)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139842)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xba15426845)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f280)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x12fe5827a)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3945a8a5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xe05b9370)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x146685508)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf3de0258)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10de14266)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb024a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14167b4f4)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1025fd260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13666527e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11862926c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c6dd4e71863e39be10f821d1b7139b633a884c9b53213c3688da90da939ae10a82131b7139a60fd82011b79399e6578cbe9c1b38345954e659c1a2ca2731ce0d164d39867068b249cbf38345914de19bc2291a72ecde11489396e6f08a429cb337845204e579bc228fa6f6cded147139566f68a369ca737b451a4e519bda28ca727cded1461377e6ef8a1c9c9b377c50d4e4b9bbe2862724cddf142d391e6ef8a149c8b380c5064e439bd626d2720cdeb136538fe6f589b09c7b37ac4d74e3b9bee264a6f8cdf1130538e66f889809be737cc4ba4de79be625ca6fec9651bfa379c4ab4e379bfa254a71ac8410c3d38ce420840c9c6320f41f94e2f90820eea716c83b01cd38ae38e89030e4138a640c861b0f0d389e15680be9c4b1a943a4871a9c4714fc463853c9c43111c2d64e1f908600b40514e1d843636e270dc4d10a79386642682f5034e07b270bc4a10946217270ac6050f2e1db2709c6050f2e18da708cb3d167e383e30e81a91099383658f8dc71641382e424817909b615e2704c04f0091381e4238521117e147a702c98b131a378e1f8805b109d377620588489bbf28446e28a129bdb28b426e8a2e9bd329245258de589ee211a6f0ca3b1b9a28f26f7c43d0126212a700c9fd13f6273c44689d09bf7279405989e69c07380c4fb89e513ce37d47018df91bd627dc6fd89a5136a271c7018deb1bee27dc6fd89f913ba277c4e789d1138626cc70089a29beb26e444589ba9bf7279c4f2899b11022672701ce031bf637ac4db8df9135237d44cc8df1131237bc6f08de51bd237b46ef8ddd197a32ec48c4ddd9bba249a6efcddf126937b66f6893e9bd337a44a64de59bca25726f0cde112d937be6f7897a9bf737ac6fc8df71be237cc4e589cd137226ec4da89a5134e266c4ce8995130625d46fd8de71bc625544ab8951128a351c4a14dfb92ca257c4b080b71bf5380e6f58df91bee27844f189cf13a237fc4e389b5134e38064c9898b10f626326ffc9d1139e26e444389ba9bfb37f44a08dc1128537f66f189449bf711f44224deb9356372c4d64df99bee37d44cb4df79bee37e46f58de71bc6259c4b4896112aa255c4a889451a8a250a6fccdf312ed37de6f889849beb37d46f98def12f137d66f889869be725bc6e489709be325f46e1897e9bdf37846f5896a9bc337946f0895a9bcb37a46f2894a9bd337b46f4893c9bdb37b46f78cbb1972245a6f7cddd124937b66ef89329bd737846f389589bc337946f089489bcb37a46f2893a9bd337a46f58cb9196e24526f5cddd124537a66ef89309bcf37846f189469bc337946f089389bcb37946f38cb7196a244a6f3cddd124137966ef892e9bc7378449b8de31bca32cc658890e9bcb377448e4de39bbe24aa6f0cde11bc632d465989109bc7377448f4de1925a377e41f89289bbb20ec48d4ddb801222f40054dd9801222ec0054dd7801222e40054dd5801222dc0054dd3801222c40054dd1801222740054dcf800a21b40034dcd800a21ac0034dcb800a21a40034dc9800a219c0034dc7800221940014dc58002218c0014dc3800221840014dc18002217c0014dbf908220f442c4dbd907e20ec42b4dbb907a210442a4db9907620fc4294db7801620e40044db5801620dc0044db39062002a6d8c75b001536be31a80069b5b18cc0034dab8c62001a6d4c62f000d369e31680069b4b18ac0034da38c52001a6d0c627000d367e2fc80029b3b17dc0014d9b8bea000a6ccc5f30005365e2f7800a9b2b17b40054d9389d6001a6c8c4e9000d363e27380069b1b13940034d8b89c6001a6c4c4e1000d361e26f80069b0b12d40014d838966000a6c0c425000d35fe21180069afb10840034d7b883e001a6bcc41d000d35de20d80069aeb10640034d73882e001a6b8c415000d35be20980069adb0f640014d6b87ae000a6b4c3d50005359e1e880069acb0f3c0034d63879a001a6b0c3cb000d357e1e480069abb0f1c0034d5b878a001a6acc3c3000d355e1e080069aab0efc0034d53871e000a6a8c38d0005353e1c580029a9b0e240014d4b870e000a6a4c3850005351e1c180029a8b0e040014d43800e0dfc0024d41800e0df40024d3f800e0dec0024d3d800e0de40024d3b800e0ddc0024d39800e0dd40024d3780060dcc0004d3580060dc40004d3380060dbc0004d3180060db40004d2f80060dac0004d2d80060da40004d2b80120d9c0054d2980120d940054d2780120d8c0054d2580120d840054d2380120d7c0054d2186b6002268fc359001134761ab80089a370c240044d19856e002268bc1b1000934560d780049a2706b40024d1183560012687c18f000134360c680009a17062c0004d0983120002683c187000134160c280009a0706040044d0182fe002267fc0fb000933f607c800499f703dc0024cf981ea001267bc0f3000933d6070800099e7037c0004cf180e20012677c06f000933b6036800499d701ac0024ce980d20012673c06700093396032800499c7011c0004ce1808a000266fc0410009337601f800499b700f40024cd9804a000266bc023000133560028021000d334e002801f000d3346002801d000d333e002801b000d33360028019000d332e00080170005332600080150005331e00080130005331600080110005330e000800f00053306000800d0005) (q (ReplayFast.packedGroup 6 0x21242048ea09fb313ec2808dba9c8b177c4258179109217a44224dfb824e04946dc4dff8812120a783cf0710a137ae26d85349bf30ed41db8df783e62132701c50f0a2236ea720cdc10721390e28585051b75377e26588469dcb3b944244ded8d361a5c6dd4de184d2099442d4dfd8e3e241c38d4fd59faa37f46f08ded1c9a28ac6ef8e431c82380c6fb8df91bd628344fd8a0f137237fc6fd89bb137227f44fd898b131a026422988429bf7264c4d38dfb137626e44fe89fb133626740578479108937ee4da89a3136627244ee8dfb13e5390672089c31c8a38044ec4e439c8a380472189dd13ea380c5074dfd9bd229527eaca5714cd37ce6f48a529c9b39346f98df113ea3f5472189de9be7282c6f889ef13ca279c50489fd111e27ea6f8cfd513b627646ff8fd79c7e26fa7eace3f1c82271271fce3f1faa3f5c6f88df31fa637f27ebce0513213f567dc89a09fa73f4c4228961076e257a7e9c95f1eba25827e8cb111ba22c4a7e7cb4b1b9e2d327e6cb590ca22d6a7e5cfcb108a303c1598c0c9f9730347868c0e9f93211c62f87c718c13f1e63f8f7d18f938ee64f8dd919413f166538ddb1951390e72089c91c863ee46fc89a49c8339047e28e051c753f167dc89a29c0b262c702884300b226327e1c05500a6213c39988429f833ac46dd86450e353efe42484db0bae15fa7decac7028a2b227ddc8511db63ac43f84fb9933637744ce4fb793f627f425884ab1b7d3ed65c58b9f17422e445c98b8511522dea759c84909b6175c7594fb380a201227d8c39708d93ebe42887f70ff21abc76d4fad833e071c0c84fab8c0e1b627d4c39b0a453e9e268853a9f4b369c6d087669f431a0c7d04fa38f5e24143d54fa18d1236fa7cfc7bb0f593e76215839707213e6e214842b1b753e6629c8f931ace36fa7cbc76d11f21dba7cac6cf109d3e4e29a8d870a713e462f184d50a693e3e5f08be31e4a1c0c4274f8d90a21fc448487f69c3b085c70e4f8b8f5623bc3d84f89864a21427c3c5db09053e164268e691b7a00bc7574f838a3a211a7c0c84d055a3dfe01a81ec9efb200c19988509ef721142438f6b1ef3124c6df4f778b76211a7bac2e905d6216a6d9c4731085365e73a8dbd005602b26d8cdb11b2e36cc42e4f7380fe020c6dc4f71858e0b146dc4f6f909a07cc0fb88731e1a21127b6c84f0daa23e436b4f6b908a121c6b884829ed31b444274f67895a12bc42e4f658f321e543c987971b7e129c254885c9ec731343cd8c4e9ec31bfc3828dbe9ebf04bc43b81329ebb00ec1dc884c9d631ac47584f5b8c7e36ea768c84b0b6e3b427acc4350d621c727abc5910b1621727aac53d118614ea7a9c84b0bb215a42d34f518df21bd46df4ed1909613c421685db0b493cfe4218f3f1da235bc6b8846a9e9f07c44264f338ea63cca7a6ca7f15253c2624a84971e113d2e06188449e93212c27885aa9e8f1b644274d859ad636146dd4ec18c361f6c7604f459092178c201856f1dc13d0e423854309de12e428f4f4187ba3ae279fc8431afa35e42354f3d82ae212a79dc4950a9e17c279cc78911f61e3279bc4f91e6b12fc25b4f338bd620d2798c8470a5214bc28e4f2f9ade35dc2444f2d98de37546384f2b89a236fa794c4bf1b753c9e31c87229e4b2f841368be29d9b16dc7664f2384160c8a762c84909b63b126eec0631bba2112790cbb517913c7e60c8dd318353c763eb87b29e2332247884f1b85760c7a78cc8ad064d3c5e2c088489e2b185c3c54f138c2636fa77ec84d05fa07c277fc45508b63bfc77e4ee99dd2324a788cee919213c3e3ca879310b93c363ac82af10993c2e217846e9e13205c408885c9e0f0ca444c831e9e0b3bfc2444f03908e1494295851c9e03212c0ac88971d753bfe461848a9dfb115422d84889df7205c2f088349df313fc3d74ee19dc2212277bc42907b53bd62628dbe9de70cc41924edf90463b7a778c4f10b9a3bbe2a2853c9ddb15142a4885c9dd71bdc42e4ee9991a375c6474ee789b61e1a772c5e31dc13b7676e88449dc715cc2b88dba9dc3206c76fc4db0aed3b4e3568ed29dbb120c46984849db715bc2b68dba9db3210c2db842d08d93b5e27f87ae9adb35b46dd4eb786a2212c2db84f11d6d3b5627a87b29da71aac6dd4ed19092160447b85789d9f10bc3a8871e9d9b212c2e5811d02ad3b2e6be8d8d1b7d3b2629a88e70a6d3b1e33d867d10b93b16424881b0fb615dc2b7856d1b76185c3c34ec3908e146c47385189d83213433888ff0cdd3afe42584ff0b513af60ac884a9d033a044274ebb82aa212a75cc6b10ade10d41ed4eb78ad216a275ac5db0b493ace4248569103615da758c6af1b753abe4268ead114607c2756c1f510993aae6eb83429d53212c0b9815e9d4f057c4254ea586462142751c1b9036636e273dc1c11cf53a86424881d0aed3a7e40287f29d3b210c0b2804d014d3a6e4258165023a056a74ccdc5097a13ec25b4e9782be226c0ac4e9584d6099c6de4e7989de39e2749c5bf0b8a2172748c7f710a13a3e33f86791b7d3a36425834d024a04240aa4e8b88e2210a744c7430e962172743c827109139fe3758e7e9d0b1cc4394885c9d0708841118db89d0336a436a8e7f8dde36fa73ec475108539ee0dd8db89cf3135c25b4e778a7e238c29c4e75818e03246de4e738d1e) (ReplayFast.packedGroup 6 0x43ee5ef8bf0a1f32f745f850f7976a2f2a87acb8d174543ce5c78ba2a1e32e3c5d250ef9c922dda706caef1c1943b65788e0ca1d72b0c56c50e9958a2b6a726ca9b15593f567ea8a8a9c7f27ac72b4e4b9c9638fc4e04e4b937a275a733cc971ccd395664a8e669cbb325c64d4df3992a326a873d0e714e93f568738fd514ed396672c8a60a1cf439c6f98e5d1caa392c7268a28a1cf39645324fcb9cb2298a733cc991ccd3ba66458ee89f8f31ec7e3500d98f24032796cc5d1e5938de62d8e369bcf302c6f34e39981238e278fcc071e3e3f2c6094f1f9e3e307a872cbcf21c72eec870cbab21bf2e547fdcb7f1c233f345b44e4996763922728cb391ca1394e59b8e529f9f2ccc72d4fcd9cbe3f347e78b311c222d027e7cfcf169d3f367e68b5c9c1b2c047064e6595fe3992731cafd1cc53f4657c8e609cbf437472f8fd115ee3fec5834fd19fa22c5286ecae121b72b2c86ccab521af2a7c86aca911fa729f4723ca6b1c9f37a452d4e5794023ee26f4cfc91bd2395c7278a2313fe391a6f4cde914993f264f48e3b937a274a71ec9511c793f164a78e3c9ccf399c7e28e3b19493f167e28cac9ccf399c7e48e3b19453f267e28caa9e5b3cb46368fc918c93cb67968c749c6f38dc6358fc918c538de7968c729bcf379c7e58c169bcf3c7c6114e399c723f2c60a4e399e3e3082702ce051f963042702cf1f183939267248e051c222d22702cfcf16ad39267e68b649ca339447248e11168d39267e78b549ca33f345b14e539ca639447088b449ca33f3c5a94e539f9a2d8272dce5b1ca638445a14e539f9e2d4272dcfcd16bd38367068e5b1ff62c3a72dcfd1163939967328e5b1ff62c3272dcfd11635398e7318e5b1ff62c2a72dcfd1163139867308e5b1ff62c2272dcfd1162d396672c8e5b1c96289c7294e599bd229427dccfb91cb239447248a249f7337a45274e3d9c7a3ee47028e391bce38dc7e950d3874200b44214ff7980630047fb8c01052a300a7fbc735109d3c3678682b3108939c6428833f1ce13e3e5f08be31f1e3fda868cdc70c8a185c2fd50cf909e0fac37d86d4a19b370c1ef83daa197370c1f383da9f4f150c7d350c99b86013402450c79096176c7f64fa39f461ebc182884c9f5b371c7d64fa9908e151c7d44f65908e1eec26585209f3b37047ce4f359b8a3cd27b3c7930f2a3d9c7b250c59b86013c10680489dff3bfc4224f339bb63cca760cec110993bde6e18ef69d73370c75c4efb9bb63bea861cddb106943060de81b70386389442650bf9c8a05ea709cdcf1c2539e66e28e789f6702246e18061041a046c7d950bd84c221fc12d50bb908611bc4658e7ca1731c7446c8724a16f212c79e889102b542d6428832911360c8a797cf2f108942ce6e58072a1630c9c42850af863e2142856c32910a142ae2bf8848a15315ec42450a78afa2122852c5791091428e2918846a14308bc427509f9b8e17ea6eacdd50fcd375e6eb882aa13b373c31b509b8cde21326eccdd906a942660538842a12f11b4421509588d6210a849c46f108542462d3884aa11f168c425508d9b96109a845c6d3109d42266e381909c67377471950878daa213a842cdc907a5420e6e9875ca10319cc426507f9b8a038a83ec22d109d41ee118884ea0f308cc4275077846e213a83acdd3057141ce11a884ea0e33734276506f9b860122836c0a1108541ae0558842a0d3028c4215067814a210a832c0a91085418e6e08026a0c3373407e505f9baa0c2a82ecdc90085416e6e284b6a0b337440c1505783de213282ac51f108d414e2908846a0a3146c423504f9bb220ca826c1f71099412e0f6884ca0931fd442850478fee2142822cddb1069410e3f88850a08316a4425503f8ff2214281ec7f310a140ee0608844a07302fc42250378642214281ac15b109540ce0ae884a9d2f3a5c425503189122112817cdc307b540b62468844a057120c422502989162112813c4871089408e2d2884aa04b16844254fd79bb60d726fac84709ea1efc28f500b8f8a3df43b44e4b9c96402c5028a0713fa27ec7008df52016281470089fb13fa281c24c884513ce27ac4ea8fd7137237bc4dd4df59086033c42289e513d627547eb8df19372112c4dd500ba01637c44f389e51bea37c44f290252016408c7eb89d7137a38f47dc8e051c72379c7e98e37129e21c44a850259be22794805884313a227548118fd69beb273c4ea8df51fad408e4dc807d13753d465f08f5117c5408642585a311da169a80fc733087638aa80ec1c7039636e280dc851103615a47c65019811e022c6dc501794f2152c53d50159bb60d241ae50139b8218f41d983909c37150c70d4f939cee3e4c2a38dbea0231bec380885ca01f1ebc48087a89fa73f4c4b14df19be227ba7e3cfc7190540367e38c80a01737c44f84e059c0a263a7dccfb9133d3f860de81bf036a3f843d4500986020bcc42d500798ce1f4c63450059722080c5c95003958e1624564500197c21bc45f14fff958e163c5644ffd8e9a21127fdcb051c8a2c0a7fccb910d022e4a7fbc6fd10b93fd62bb88489fe7210c051888301413fc62ed85a09fdf371c1048fac9fdb111c2d04feb85fe1f744264fe983d621bc0f44fe78f763e8a7f2c5d710913f8e74287209fc31f5c4264fdf8dda1ba442e4fdd908602ac43780a69fb7))) (q (q (ReplayFast.packedGroup 6 0x151c92e52679b7e450c309878aa4cb191c426511d8aca159c2eb84db223a36ec8b38d4d1bd5498e2ed85090b59498634f86a11b75412640d87ff2091497e68a8dbca147211c851925d91ba3e0a92dc567109149660149068a4af2b1c0a18ac8a4ab15a475f525384de09d442d525190a215a440e9042a2ef45dc927c569109149364258165216d492e424881b09b642aa924c9fd093227ea923d1431e7149166ef84c902693d4e425856910963d4c2ec88e90b41490e8a1876ea48318043b9523f8c0e36fa91ece3d1f8a393c80b8f4ca4771ccc21c871ca473079c91bc1fd03fe216a91ace6903364132919c05700b23da2918c72f0e3948be1d183951c8148b64269005173d487e774900d1e22487a915d0a511e23fd2700c5d90ace3802914c58707fa42a2913c08702ca0d3c85b52258b6e015c42152239c1e3dba910c7ff1fab18043b4521d9f8a295c90e8fd49f8b287c6ef8a209c7b211c71e90d31f89487e64e8e66a43b3964873521b8882100c817521985ea0b9a90bc445075a456a90ac2990501484e6ee840904b5484640d87faa41f3c343a68260a41b067413390bca41727f406789faa3cf479c3c65209806600dc42287511099351e14382809ad335a46a38dbaa40f11042228dbaa34f211c2a384f5234d48166dd84d91d31480e4238dbb1fb212f46af5201a062355c81551ff9192424a8fec495092e21728fdc8cb1e8d47e64228dbf07523dea8fbc84509220ff481851f585ee0b9a77bc4031ded47ce3df8ed4a3e3212c08281731e0147be42387c509923b0a8f6c84d0fae0ed484d51eb834242228f4c2950e82213a76ec84508123b728d8c05d2361479e6d38786a3cb127424d885ca3c705cc42251e18a8636fa7dccac70b262b22700c4031fe9392e7258e011f7133765b78b84a133426466e9068a3bf2f8413b8be2a3bb13443c68d910a79476e6198c40a3b3165c6df51d78c2a36fa8d2d1a520a946f66f584db2379475654e8aa4a3a7212426790ab1b1e14f28e8cd731b7d473e0648844a39b05cc75e51c19fb247028e5cac70b2e2b227b0cbe11ec22f8a8e4cd751ade421a8e3cd811af2421a6c4d0a71b123fd28e2cf471af63da28e1c119023636e28e0c4b920b546fe26d87d11bd646f66ac853ca3770ed44225175909216148ba51b993fa27ec06b80d91b7946de82d8dbaa36b21140b99038a3672f645f64d679ace356c29f51b1809641ba8d7cb2d22fe2cba8d6c84b02e6041475d51ab834642226afd0511abe414a8d4cfd90f55469e6fa91a591b63e0a8d1c7d11bd546863ea9044a33f161c6df519d82ea216a8cdc4ef09e636ea8cccaa51575465e4228755108a10241da902aa32b212426785852155464e6c98d8b21554646422849107fe40c28c7c851023a46361989036a3170bbc173518990860fbc2e19096a30f13d442351859092136c20488231fe945c62db91709ac335946b09092a28f451c4245183810202146dc51818b66457c2d6517f8c16065c427517d8e5a1cec787517b8c0643428bccdbb22ce39028bbc33f0682410a8bac4d3215545ce2d9917189e216b270ec109021638728b7c6070ecd3b1e74785911d8d45b606e80db10b545ae81288e9212145a63ed8deaa2cf141c2818dbaa2cb210c7b39143073642ea8b1c85d1e1e1f043b65161854a01ec1404f998a2e14547cb5081a13642046d18f98a2bf13f427c8dbaa2bb0ff42c690a4a2b70e64720515981e241fa894d0192251455e6b98d7d2061455627c8f34a233213c3049118a2a7210c1f584911d15454622388430e660fac24885b71d15453e3b78dab0ed145362ff909ea29716cc8a4c4ff0b59451e1fe8587228b3c5c47290a6a2871e5c3cc8dbea2830fdc8664de39bc6210a89fc3311efa40f289ec4ff0f761eca89dc1bd010a449289cc60121a144de40d8848a26b064c8445133834a4222898c8510662048c7c4512f8bb22122896c2c3058236e2895c09122530a941404fe789fe3f9a893c8510ffe40f2892c029020e418a891c43f205d3b1e763858b1d1d4486327871aa23f1cd414a884ea23b36743c3511b97da2fbc7928bd5176e2f0288cc84f0e5e3da288bc84b09e216cc82051159096141c2279024a0d7210c835887920cd444e6188c429c0b309c6028e04a2232f945fb4fcd9f9a2f5a86acbbd17ad43765de8bd09cc32e5c5d64e5f96d62e027e7cb6b170d3f467e88fce9cb72b3457150db959a2ba27e9cfd3156d38465508ab69ff72a8455e4e479c8e2a4a86fca5d14e537a66f48a6ca1c3297453650e5a1c643945f350e39f9a438c5e94fcd9f9a43845df4fcd9f9a437c5d74fcd9f9a3fec5cc4fcd9f9a38445c14fcd9f9a436c72d8e5f16693f367e68b6ca1b7436c73090dd15f5436e86c90db15c9436686b90d9159d435e7e990d715713f4e7e990d515453f4e7238fd31529391e7278e471501393e6f48e4f14dd38266e18cc71cd638226f4ce571bd2297a887ccc31982370401a8ea3004d3cee2e08dd11e753d066e183f91e813cde6e285711e6d44363f286249f8f20a43114e3b905e18827e4c82d07e938fe1a9817c9c97392c71f4fb99c9627ac7dc8fc91405395e7258e571c7627b2796cf2d1f8d442e6248c58a213312c62b51079892315a882cc2d1879440e6168c3aa2032ff46f350ff97be2fca87ecbdd17e5) (ReplayFast.packedGroup 6 0x346e68d885aa71f0af415f8db8a71b39046dd538b90a23dc481b538990a20d3481b538788764e162eb856922e138e65fd8e38a7070ed429a5381806e418a9bfc16702c6216a9becdbb1c8613542aa9372a6f744b48f55379812e36e29bbc39f21a607929bad143098e1daa944c847072e4a229b9c4c120b549b61d6926ca6e31e5c30a8788a6df479c6df536d8d1e186499a536b90a20d3c7c453698a8e14ea9b3c0351e954d96406904e9aaf358c6ab853ea6c718548df8dbea6c30594098535fa40a36ea881c2a9050148166998d2f0aaa48126f7c089011a36e26b6cd6d1bde210a7fbcff722054d7642585d70c9e14249a7535b8e661c829accce519ce04c29abc84300a63f729aac6450c924d1a9a9c7cf22793c7e5f49277a4ee2fe478f53518b6e4cea9a7d347204933be6768cf1026133a66748cef02614d364218e8b117e36ca8f0c54723c14d2e27f85b7268e16b29a4c0351d594d1e2b385651b754d1636386cb0ed14d0e6698cd113fa27ec8dc80d110864924422532ba65e1c74399932aa683191c3a8871aa67f1764422533d9012413a7bbc84b1eee4cee81188f5211d4ce6323930ea66f17f484f53358c02427a999cb9111522e4a888d1111c094cc642584f10bae4102997c69d0416213a996c64d1c054cae105884e9eb7190c7ad532990a240dc45790b0a64f21143a8902aa64b1d44991c7330e4d4c86425902511aa4102854d0a711c242a298fc5050fa21eba98ec3fd10914c6e9828dbb0c9a1c6a98cc43507c2155c98053178fa2390c3d4531589921eec3b45313908e0e7c2e59050a62304b46758132a45b2124558900315762b42941c84313a24a0a7dacfb524594c3e39288d70e354a4691b9290a61b0844985c33106554c262a184cf0a793b7e76f8848a60f2124203856f1d414c1635186a71b754c0e32686a30e394c063538407205d3ffe5638ac91ffe166442e52ff8426064c0d991eaa5fb200492152fb821633040e0802925d94be656b8ab115754bde42681b71c314bd681988851d754bce8a1878ca5e321346fb88a11e9d3c167828844a5df023483152318d3248c2976cdb91ee6418a975c3b325d313cc973c3971c813ee67dc91cb1b7d4b9634c92e38e661c72970c08925b94b7e0b581651d6b3ad442552dd80c241ba96dc07500ee36e296cd275186d4b5e0ca8dbca5230ba47ba9291051e0a8483a52d583d607a4869911f212d4b4644f9078a58f0fac6df503b889e11346dd5039a072220c81d51598202456294ecddf0ecd4b3626e907ea5470c6418a830d069a212c9518dc5259a4a742238845089e113496392d0a5a720743fd52d19b8a36ec968864d213d4b4630c8e0f21794b1e2278dc5089a36ec21d884322fe180496352cd869a212c966856910914b3e1f186011b754b3642588490bae142481252cb84ba228412d52c98c8a49e2963c84f20ee21e483d52c58bb23fd2961c0391df94b063c788e30f114a8e1a692a3109e1a643ff884b256a212295fc7ff256d4af62db88469bc701646f152bb9e9e3ab47f58e0f0f0d4ae63908e2b1edd4ade3b588dd0ee14ad62b4881b0ff54ace6e482731b794ac66ee8eb2a55b213c30087ff1e8d3f0630c909e9c4b38943a486491f814a8e951834d061a0c6c95652ab8e923b028e7c43b08a2473c83252a981ca41fc67c812ea0cb210c015829320c9495638d912124a94ab6956884710964aa4955916aa3e71f448f952558c9a3b8a8f9c64123e54ab6423884b04ce4ab4955884b24aa2122957c5d710914ab622388450876210c2d985bb255a10ec22885bb1fb94ab69498e74a557175c42452a98ad22122836c5bb0b6e41b40158842a49f212c722924f22d54a96952884aa5470d3402b92a310854a9e40c87faa39f10ec22391cf10854a962eb9116a547212c21d92a30ad22122951c84b108e16dc81052a181ca03ac83f529fa0f241dc02881931b714a762278eb09adb01f422588449aa335446cf8d6ca5372dec4268b9b173a3fe45b38e5ea533206c8215067a0d233a48335297840e021c1518d469ef312447bc5295908a409c4669028a52704b467d8130a523032c066885aa51f0394076907ea51b08240d29134a517211c26487c720a14a2642384c90f7641428b9c5db22e54a1e3239278a263214440d87f0a50b214494282c722623dc2942c851066242c485681211cd544c67359130a507392c72b920b13c94a0622184fd075e456a93fc5ff201541f6427907d1156428293ec84f041649ee19890a0a4f31d44223871a9d6b111c75a51019b9a36fa8fdc84f23f6422a7fbcff7220138166128ff71c093c7e7fb8f1e9f973f147e54fd1a35e3f42729d1af1ca543667e28e3d21b22ba2728d1af1ca143be8d790ee9cb33f1472c50e79f8a439a7e9cfc51c7a3f4a86bcfc51c7a435a871ce3d235e3f148714de99c7a3f146f44f2d9c7a3f1486c8ae29c8f3f1471e8e469c9f3f1471e8e4e9caf3f1471e8e569c973f1471e8e4a9c9b48747264fcd9f8a46bc71e8fcca00f401c7964e37a00e38da882cc252209440e61291029c733fdc71c4de79fee2ffc6f35277984a30a293acc25185549ce21984371b7549c607f81031b713fc67f8884aa4df210c1459098a4db10ac2858e40a4d704240858db8a4d31ed43db885ca4bb211469e83a71ef53ea64238fa90736)) (q (ReplayFast.packedGroup 6 0x3f5aa69c403297153461ce8dbea99f0afc15e8f72a99b14243e887aea1033dac840549d8c125272a65cb7b26662df2a64c849190a209464352c3a586213273ece8b118239f2a63c143027e36f2a62c84929870cfc41293eaa9832a3454794bf823e212c2b58848a97b176c42254bba5b23112a5cc6450c9236eaa5bcd411a7a450aa5ac7970ee1396e72d8fd0a9673c3439054b1a1a6211aa57c1b7246e216c177904ca5d710e432492ea9b5b1e5c95b4da39b4636b496054ad9d2a082c11c4da59b4a36bc96054ab8ea64682a54cdf1108a279c9058e4e9adb213415680392507213417e81b72095395e6f88e57250537c64dc89bb1be235b44224dab9b4236ac96054a7a76e2e227e4cfc9081d52962ad855d1b75528e42484db0fa2479aa50ce69027248da7cac84f1f2a241c8454e579cae392c92489e6a93f427c6dd549d909e1cbc7a352178c86485aa4dd379054651a2a4ccde300ae422a967c84f23f64b3c7b654979c8a16747805495a75e166c9e054938a1e416aa48c78b11fa1e32a47c84908021bbc7058d791ed9461642485e323095236069820520e94f7614193dca20309cc37f9100a917377475c8848a913398c5688ae6a90f1f5ca098846a90b082ca40548384ae22ac12c5479a8f2410aa40ce95241a097402f8dbca8ff185ca3d547d89b61e42731d0e71cc53f468738fd09ccb439c73250eda1ce43b2706d0e71c1951ee40d93eaa8f323cc81f5325885e4c92839c84f1b7a3a540ca9072a8ef3df481f5101a20236f2a3ac7d71c861ecaa39c293109d51c63e787b0a10321343a89080a8df212c08e8165278151b642485e309b60ff4915546b841e1a7442752d38d4a4b4a670cce119c6095aa34c285040e0a02a33c8430e7a0e7c84b4fb597163ed274fc8510d323a7a8dac845007246d2a32c123043e018486451d5a0022f3297ccad525f2400c8ea546389b22122a30cf7d100204b29b4c3ab26d1517e1768f96a32f465c2f188449bb30cbc6ec545d8c920ecc84d545b8e5e18e439252a58aa64a92a2cc5e309b6160aa2bc7ff254d3fae29f853d1eba3fac82554559b163e5aa29c5af0b722172a28c3ab0a8e14e2963d2c7109d513e2a285491d1151366e78dbea897157c8b9535799d24d5a740cee3254d4b1e9638e80a8930eb49ec53e5909e1bac9f25447a28618543c754459a5e34cc27784bf09aa46da793c7491e4d50be327942ea88713d44235441909a41344398df6a87f15842b18dbaa87b130c2c2854320e150ee42683030072412a71dce3b0c1d50e64228079108550de72285d71d3550d642181651086031c9ab543389b2416a918c641246150c62ac9210a85f11149e9542d90a24f9c82151538f76211a9ebc84327ae22fc8a950e795ea4ebc5795105a20a439ca158a70a1cf439c543542b94f229ec44a8a68a8532ea45d3820f0d3a213aa13c4c90c121da28b7c80f0b0e16148a1916f1b7d509624f84a51b7d508e2849320a84339148978f00a0cf210c0b29066a83f1024900541d8c821f443dc87b2a8372144735918c9c134b6c7045419887e110c6dd541787c640baa0ad3592165504e3d888eb0f5150461a8810502c14b8e6f692e2a81f082c99792e3109d50362f2874f2817207c82254099036156440087faa80f082c6f0825ea2eb212440d855922ea467c8555405a7623ac438d54039c8614d2a00c3b527b14ffe2ec842d206145262ec842d22914ff621685aca7f749dc9fccbe917d640045e690dca7ef1f5c76a53f5909605947b98f3c9dd71bcc77553f38fa2478427a8540a7e31f4476453ef908e150c9f6c4c520a54ab66cc884f255a1ffc6d292c71ed13d761db8f5d10894fae26d87d10f0d4fa602b812ca7cf083c34c884ea7cb181c8fd53d19a624f429f1c3b1075e412a9f0d22f22854f7e1d883af1e9d4f76144885aa7b7212c0b280871e7949869309334a7af4f5c42153d98bc637aa9ebc3eb092236ca91fc7ff2286490c95f84c5247d4f56425809123e14f4e352874d0e354f467ec8f9ca79f05b491b53cd958e04fc56453cb909e41cc43e9076a7930cd46ec53c78c9a193c76d53c58f764f0e3e88ed4a783212c79e888920654efe3ff9274a3531eec8d450e9a1d22ac455f53bd869a3dc485753bb8c9e1eaa6bbd0931aee425a729c165023a058293ac851207a23dc81f52399eea48e28aec77b10923c3c8a1877f22b9379e6f392749cc7398c7295105a1ce2a2293ad2752209392693a8c389ca339448d78e4916f14ee67288b74a76f39445b95379812a4de29dacd6d086221129d9c3050fc621329d8cd6d089621129d7c84702d6172c42152bb9ada11244224eaf9d5e4aea9d6cf39109a1e343c487df1c1e07b29bacd3b26e94dee664937aa66f184499b53ab9a6234b43279316a753214408f92989e2b185c78a88e50f1d493e0b9924ea42f13cc90b5229a452212292ecd3b24b94e9e1cc8846a093412442853a5885a173c24a9026a74715741f29122a74321443ff87f2a24b07048924e0999823822902cd3724094bfe16092fea73f06ec15e928ca5eb4bd44255159857e4562700ce0110914e7617d8175202945ae8b5884aa2731a5c89c4e319bc638c29cdd17f107a183286fcfcb21bd4e661f184071d714e5e399842f0e414e56722922ba45621229c9c64f0c9a36ea9c8c819207d) (ReplayFast.packedGroup 6 0x1f447c98d3d2a1547a6423913705fa213416f85b727aa47a44224f8da7264b92893d4bf224d44de89b8647108e1f443dd8ed4a26f546489b94bf20420474424881b1f1944de89b884d2a323b44a8c93c710913b4676892e4a26f546434c87ff226e1fea768c2e305be0b8416a8ed12a32211ca8f80912a3a0fac42488f70ad23c0473e8d7d1ae1547617e82e305be0b7417082d52432211c3e884f52a3e0244a4b8e1b2a32212447b84db237a4dba6b8cd711c15547e42387d1227a212a768d5190d323b42a3fd47f1db53b4676891e910893b46a8c86990fa2211ca8c84f5108a3b4442682fd05c60b7c16e82e105aa4864a8f951d246242e43d0864f0c9a545ca90950327ae48faa81c1651e7a0274a8155219dc6498aa8fd4bf1dca21241fe951eaa3b2114a8e88472a320b8c16f93db27ae5482a91c39b092642eaa90c84709ea1eec7d4923eaa3f206c2f184db23ce3e4aa8ed519108e211493185710ae61f449c9913ca2c308641459160aa371a6471551498ad24522a81c09b03c95406a809502a5ab0474847505b89aa416a873c84709ea1eec9f74f939c3636fc1d38f92aa2b05b40b19032a64b3de485d54178ace505a6c3c8470f321314a488d871c0d546642888472a324c942db9514a64b5464a5f8851108e04749715515823a212a867c5d70b594b8e42584ff211d54664248851108e0b7417182df0fa254649d785b727824b8c867869d0d361a5ca8a90aea19f0b8c2db82df275e40cc72292e32782214416e93291efa0cc43dd87d109ea4c2442285c90b821ccc26d91bd296a14f46df8513219e47dc7cb87531e1d4b8e16f87d105fa213432392e30f761ecaa8cc8472a321f443dd8ed4a5c7140427d8ded25c64c949ea8844aa331e9c3d08647109a545c17182df05ba0b8416a86412a32211c9f793291efa212c3998851065e0cb4a5a8dbf07d639f47bc8845278251bc0b190e725a939f642584771cfa4ddc0b2809d1e79546642488470fa2546489e540f8432503aa8cc64f0c9a175c9a55517908e151c1cd8f82aa0b2394a825515867e209442284db1c86178ca61878d23ce4774a5591bd1b7e47dc38687450f661edc8ae55138c021dc2a81d5052a053a2e6ae8e8aa6e7141426a9372a267214419f91332a2337ec8575417880e505aa87ce7f07d63db2a86c3b31c8136be6d78770aa171eec91f55098f7218ec3d954578d22515aa83c7572089541669e8d4121c9540e8fb91f8a5672f845f191df25663d82a80cd3b1a7e439277bc3e31ded52d630394b4a9ff180430b909ea9fb4f9496354fb8c023da2a7cc5b7108d53de6a08d3f1ef240b446291f6a9eb2b1ca638ac8a9e73de492e83a729e3233c8164ee9874a36ea872d1430f1e3ce430984d31b7d3f1610c8f069c7b372c73451c789a63ce28c6c851042246328f4c647264939f685d94b11cfa47a47454da99b52471c6df51af97c209c45f14e058d0e36fa68dd3dd24293c467378faca01b40347884d1983ca07a468c8d1aa1cf0be491b54c18e9a1c8a6f8c68d0e9a4e5aa14d4291be253048738e05235e38f47e290e517ed48f6a608df124793986a148e60a1b337c4a6090d8a1ef50a487b4f21a8523c827e9cdf129823f4a86bcdf12982435a871d429298237c487390e29bd337c46f44f2d9be253047964e479be253047234e4f9be2393a725cdf11c953d36a608f4c9c9b5304726521da982487454d8aae9f9b50a4a608df121ce3f32a64d4c91dd13c46a648f10a9df50a45d854eda9822a62a75d4c1152d53a6a148bb2a9cf1e9c2d653a38c361e3a7f2c42d1ef211daa01c3ad28054ece26887992921467e2c2919e99e71ccc21d871ca3d347a40f2547590464faa7d1c43b0b59487ea649007243d533e4288f07024239baa6ed2bb02a205240a9814f00f2020ca6e94cf299a3e8c328864f0c9a3b8ca3a92bb02a205240a9814f00f2020ca6e94cf299a3e8c326864f1dc61a647f38cf32766193432786470ca221146e2907f272621247f2840321964e8c09653b382a20524a7092bb02a6053c03c808329ba533ca668fa30d3219343278ee30ffe1fec7f386511ee639bc9bd917f0efa1dc2a3ac84f251a0a4c7b98dc51d6245dca3a8ddf2766213c105833106554ece81e90431efa537c83e884722fe1eec3be876ca8eb3714a3a820b06620caa6e8cdd110b533ce95d81510292054c0a7807901065374a6794cd1f461a64326864f1dc61ffc3fd8ddf0efa3e5c3dd88469f4719444288e7126520cfc6e28f7d215e191c327864d272651ac105884f1fca41fc6ef81a7108e1eec7d182d10f361dba7d1c50905ea211c3dd8fa29fcb069c42284dd01da03c47f28cf310924d1c201850921963c5c9d18135065e0cb409d81431cd24ecc7ae8df91d5a0a7480453b38a6a40ac9d98f6ea9cb2b4c54e8e10a9c7537ca3054cda99e53740a98151299a06dc90c82ed108e13fc3e887b299b7336c0fc54cd908e1eec27f87aaa99f533c8a994cca9c31eec42354df8ffe015c427547590a2193c3268eb11dc6449c81e884f00ae51827f3c8510d32449aa6ec84d29ba533c7f38846a9bb53743dd8846a9bb4aec03c808702a6053c42694dd108a4a1c35886af0c8e51d2a6ec84510a20cfc857946b2681536e3a886470e3d436e86d8e62a9b31eec3d754d78bb2154c8a554d58556)))) (q (q (ReplayFast.packedGroup 6 0x5636a5f8f88ab171ffc95a55899efa1ffc9945587823a3bcaac2c6011f81560e2a9919f0ae9499e7be87ff206d395626d91e6a74720649d14df39be63952ab0c4db2ac15416a829266ab0351948928f70a9a72114a699326aa7737bca9d4ef384163bcaabfc3e31ed1533e19f94cf1ce155f6422874d2a8d465678b88d1232948b6916947eaaf727f4a1289faaaf34634459956caaef22cc81b5575836a440aab9ce4b21c155c61ff848eaadf2e7ca7655638432558aab6c2111de555ae4f38df113a155a619880570261559e4fe916d13f536be19b8daeaacb159425d84cd2925558e19f90aea7f743549fd55619046186c3c3505d805e4172aafcbdb17d9541e4109506aabb2a745588f2caab71d342238720a943528409b9236a58f34fc69c92c6a82f10cca0b50f7903a1fea969d3c725a539461d38538a9ef53dc4224e09998e332470452619a6234dc93051498b6e4522a22cd370ada511297dccc519864bea876d0ed1ca138367068e50a1df43b48774e5d9c1a43baa64d4c91cb937cea648df2a9d353a487b5559a9d22f1aa76d4e91789441688294ec9ccb2bb473254eb950a53aa7f5c825109152bea57884ca5230bac948549b836a526a740c6a51d01388e7118feaa10f13fc84353bda77a21428d0c5e523413fb67f6884a9e7f3cfc4284f239e462142a91d523108541268248846a8bb5174426544b888e512a9ffd3ff10894f4669693d0a6eb34fc9ba535d8c9a4d72a06c7e12819546e34d951aa6e715549b9509580ee4252a55c5eb29555256a5f9494a8cb01d4a3252a5a54a212a940c63d25014e969d28844a2ab159426c91549c5b377c7164e359c1e38d2aabc5d7234555564248567080e175c76f5553874e409aaa8c4d9258946e623d908caa6f27f44fd953723714b1642484092589360ea488d831f2d3f4639f933c9e5b3cb47e8554f8b7a16c4787554d8aa616b2702ce051ba1552e56890da9ba339fc8a18dd11b7d398e6ef812ca9e7211469e94f2a1b3436473155498e9a1c82aa3c8450812208c8fb90312402450ca48878f09a618547bc5545886a10e46dd53398e924ce2a78c8451ef253c47bd4ffb9e9a3fea9b6c64d26d93e3e411861927d5374630a8607213948ae42488230812178c26d922aa35f46bc6e88f8ea9df2e74a77552f869e54baaa1c44d2725433e28490ceaa8321343a891ecaa7f27f406a89faaa7b193c326937caa7705cc0b05539a0062acaa9bcdcf284954d692e8dbea4cf350c69e8d4124cd54ce32387a89fdb17647f655319c923112a97c2a3036a434a730cb67109a2df48028e60a5370ea494a4e8b9d16425a999d4ef26664a6a99fcb852a1554aea95807b267d54b60b791c302c154ae95d8087204954a695d81532049549e39786410e393f16428833f1f8954966e68dbc9ae32bac7324e7d8c9a1c649ae551d9c061ebaa8fca8329d53b461f18f6ca77f4efc428537b9d464dea893c32d06553c8e1988f22aa370f94a8d537b9cde4dec6dc550b973653baa81c3f921994b9670b9142a59704840918db899cf339c67892caa46339bc79f551b8aae486a8f4c5671ded44de7a68aa6a2033d3470851df97c22f8c8ef9100a9ef0ff4a7b50e396e22e12880c705220147466ee902ca55b2e6ca778bc0a6df46f49b752a9a2861e2a7f7c84d033207ec756548fa9ea373c7dc54e5954e5392a11d4bf023a212442585d728455396558922d157653927e3cbd51e3d3b163ff87faa8ff2b9c7314e2f9e9a2a9c55d53779eba4f6442254878c8e521a844c19f21113cfe19c832d1f114dbe8ee936ea343207c8d05175989a1e6c62750498a86131482a5125806601dc8925419a83236ec1d78e409e233c446dc5431900a50c27a3c5d710914256014910ea1a7086414580870501418e01490629a331d2432387249bb305a414b8dd8a10f52fc08e90249b5f0cb48584e619cbe3982873c08700f24ec49a088449a43355429d53b58aaa155c6dd5039a072211274cc4d71d31340675d8d011e795466a8c843b27693af62ee9044a76b54649da82df108e0b8c75e88511d9a0b7416a82e10fa2212c780811d1a423cf40b1816702ca4ca47be832d06621eec39984f521ce3ea46d787130f6536be6d783eb210e44646bf8d1921a642526d7cdbf0c0e36bc7a34ebd9d7a211c27a82f5109a1f443dd86470f653af6a8c8ebd0876212a75ecebd2a324ed416f9049085e5462824c845087647c275ec6991d7a52fc08e904910913af6a8c843b05c20b7c17182d505ba546421787d1276a1a64399884709ea3af475d8f3d1c8a059470d884928f6468c26d91bd10363d746a491e71b7e45d479f839f26ee434c0f490631c5e51fc7624e2f9b7e372c7ae8845109a38bc73483bd1f8e523c7f78fb3045208ac9548db8a91f36fc70788491036523c9568e349d8b3b146b9924a9d7b4ed49d788d51d7a3cf44248e45297e136c8de881b1c363b8492591e723a154663999518a85350a48718bcd20024442a8cd519108e44dc2db884b0d324ea4a8c91e92a36211c89b85b72462213417e82e305be0b8416a92e50f4e212c9d787d120664f04a818e45108a4f5c7c98d3d2a154ea608e93a9109147a6a8c8699108e44dc2db884b23d2047489351e9908e47a489b85b7275e546417182df20664f049ed8e45108a4f5c423884509ea) (q (ReplayFast.packedGroup 6 0x4c763b48d851ed14d4e3239352a0cf419c34d869722be111caee87150696086442491551bda48bc38785d9039245fc8b0952f225e408c93385b90b5e44f495b87cd22863c3c98e849d2061419eaee88490bb2111c8bf952f20ce1d143a99060a0cf5774a97884922aa1764223917f22d6159caf9c4ff272644f481187270f9a1ca4aec55dd888e573c8bf82fd2bba3914af9869d0d2e1a6c8af884920ce3c3438687510e8a1d4ca4f88b52bc645540db8dd92b9237b46888dc11ee2048c02694651e7e421c0b2814d02ea05b483791b1246e37746de93df205a37349498f9d1efa3f746d69424a10f111c8bf9060a93f57cc34b869b22be111c833870d2bba2124ae7869d293e3c1c8aa8ded245e0cf419c87530e8a3c344838e4522fe0bf40db8dd9210e1eec83095d924ce05cc0b692b7209e48dcaf4549fabba39141a695f30d36111c833884922d615943a9874522fe57c270fc69b088e4e4c6fe5067abe6212422391551bda193c6fe55f3abe621248aa82c7116a577472284472b9e45fc17e90670ea21d143a984ff210e41840b2814d02ea05b491880371ee2370c9c9871d19e6447c70f52319bb206dc97892fb246248da70fc8b51bb20b1c0db82fd1eba00dc7b88e6f009a3cfc70f92371c82488ca4f506189fe45548b590230ace5762833c84922aa5774722844722fe1c846fe864f0c9a4e4c9a3840322d605cc89154e7867a216aaf9d5f3036e577422382fd1092539c78687510e8a1d4c68882fd036e1eec27f91552b92376472295cf22fe421c9949589256e1da419687930f361e546ef9453204616b40828165029a05d40b6856705ce48dc9c981df03c23bf46799067021a044c83490611b79539eaee95f3109206dc722844722fe0bf43908dfd223e421c3dd864f0c9a56243b49347097e45aca738dbb020a053420190cb05ce0784689506182524182af9d5dd1c8a111c8bf834d22d621242b285672be61d143a995f0abe75774722834d088e45ac4248dfd0aca159c9c955f189fe576481155eb849a092482555ddabba57ac45a8d09058e56e422388490bb2455434d89072be21a6c34b915f088e408c8bf87450ea65762af8d3930e3d57be8ad95ed9eba4bc2af5c1b72bba111c42495eb1bfa1a6c8aa9392abd7176434d869722be241c223917f05fa3c3438687450ea645546f6922f2bd645542ec915f088e0d3481187530e8a45fcaec55ebabd6041408e95c105ce1eecac495d9256e074c82795e8abd745542ec869b0d2e457c223917f2bb2408aaf4cf0f22864f7c24d931d2059578e40784c90f761da2891d141224648043649143256d4b963c9879525c95776aee88b51a120b1cadc84472bc621246fe85d922aa45ac2b39392abcf0cf4a6a55e59eba00e481555e3888e577468488b5058e56e48bf87450ea621242ec915522d6159c27f95d9204557760db84ff2bb9576e09081232039344e9d785b720d15776aee8d131092576c22382fd1bfa4f847f681051ca60b9c87395e183a64bc29f0c5650ace4e4aaedc447069a37f47f685650ace4e4a6fbce0f0c3637da689c8490bb257743a88f0d05fa3d3c3a98745088e45fc68988490bb21d4c3a2844722fe0d348118fed0aca159caec4d1383a60b9c0828fed204615942b395d8abbb13fcaee512fa97e44bc8b555dd90925774a5f811d1fd9577642495dd1092573c689915526523df401882fd0ea234443a987450bb2111c8bf95db020a1eec17392b70ed2074c3c987951bbe3dbc91194531a0a16b4adc856720fe4e4c07593351b7a4d1c6e593e0abbb4554aee55df8e5e3d6c39155dd9eba111c01c85d92056100c9c98dfcabb745542ec84471fda408c2b395d8aa4f111ca934d138ea61d1442485d9088e45fc1a690231fda15942b395d89a2334446898f6eabb316e42d78f0f0f764e4c3d992b70f92201ca294dd985d63762aebd0df202e547aaeac4bf0ed1574e08b9058aba317646ff55b9820a56e2a59c34d2b82210c80f87330876041417e81b705ce074ca5992c2ab830d3403c95c0ab9f212434c958aab9b339c02980c700be33bc85955cb9a22344ca2055c98062080497855c7908610ec2db91512a46450aae2c1011b7144ee01b913aab870a8c14055c1820a05cc72955bf8876423aa26c593289a531aadec78f11ca1e2aaa8c84910465542addcd3b098e560aad6ce572b5945168a28848ab3f2f545b8959eab733dcc72955b789b21e32a08d1c3282156d642885691036411aa54c84313a252a2ad9cbb721b956be72d90032ab93f4eaae8fd32b5d56c67fc8b66ab5f400c72d55ada1be547aad5c6090cad56a642484db2b4f46f4ad0cff52b4242aa840c1c52111534e6e28dec9dc3212440d84db1dc2492c8de95a19ae656827c8c84d0bae211422383b51f22534c84055a5837a458299fc84d16fa401499f55a39c8a3c02acec5d70a125672822c74b1042179482255a18f1a479c8c98dbea64f470c9fa51bba3764c9aacfcb852559399e7dc8dc929e95326a648e66ab3b16d47d151959092175c2a99194aa73436ca9c90d8ab3735346a993d8a9e734eca7955998416463a840c84d108a176c3a89080a20701ec8815597a7722e228cac849099e16148ca5595858e3dc496ece6f25b9564e7b88f10ab23459c8db558f8ea6502aab6c8d11e2d3a1e40c8e872ad9) (ReplayFast.packedGroup 6 0x1d4c2ec90230b7216bc7878d131f32390423d847f0f76418489e94a10c0e1ae43e48dbf2bb2514a74ed58b21721cbc399911f1c3e375c7b995b902da05d49188f5d006e3dc47378e9d23623cfc8b691d09baf1d143a984470bb213fc3dd906111f2375a83ac0dd20e957662ca908ca11345843a28753088e176427f915521122794ae08481213a408c9c985b90b5e576478786011f324e32844c447225e458484491552b120bf43dd84ff0ea257243a287530bb22ac48ef95270e0e559c082816505ce19343279393268e100ca8190cb0b5a451477a85af1abe4914a6381fb03324ae2ab3c447213a4e4aa93c447225e45848ef958b26520cc45db875116fa401452b8e4b2bae39648828aab157e4be490e90e92112549c5b390ef21ea3c8419693e11c3e31dc5fa8f632b121eec3a68bcd0e8a1d4c7868dd9185e42e4398873313a2559ca6b913d294252d454e87c92af62a947ff923d15762b447088e6521b64edc5b78fb5267e53b45e08bd917aa43fc88d8ff71c724b64884921f020a3c346ec82fd034e0cfca668f6f273a4f3c729521f987e3114629921f1c6e31446208c3324ee2fa48d7833d2739559e223912f22c256243dd84ff1baf1d143a98731088e176481185af1e1e42748aa913d20c21f2430086bf28a636ec4098dd7245e165477a51df94ae392caeb8e59220a2aac55f92f9243a43a4223912f22c242245fa91551ec6562417e87bb09fe1d44ae48b7d0e9a2f346ec9005185e4f8434e86990e1a241c6f68c7726523c1c79f922f25020cc419e833f23be523c5b38e1f176e30fc877956721ea3c8487c8ff7220e535ca5094b51dea2a745528abb15a239949db8b89173e53b45ec8bed1c724b646228c53243e38dc6288c41186649dc5f48bd517824cfc5b790db1c2248f44e885b7072e0fac7f25089a2aa562417e87bb09fe1d143a98f0d088e17649f0821905161c44a978281211242748118081230616e42d795c51e1e41847cb8f990c02377c6dd907f245e39040758ef51c7a4f7a8b0c44722c237f48aa95f92b8242749c95161a2c257e62ec95f906960d342238dfd213a45ac2b293929c3f0ba40ff8fe8abf3111cafc82c5058e423c8aa8dfd1c3e448c39055f9888e57e48aa869b0fa244a2afcd5f9088e44bcac487bb09fe176410c952f213a3d4c8b590231e0e15942dc85af1fd657cc9c9913b22525284a5a86010d7e1ca43e687c9268e3c3c42e922f2bee375aafccdfd0e42448e326864f224557de2ca8dbea11f0a8c10c908e9bb30d146ec55f5897e1da28c9cf5b0e393dde0fd82011eed42762ec909c9abf0bb4a2f8d5f0b723c3a94ed29d0269364e6c9956d232544be08e912ea13b159c8b553e38b66132482954a1898a1e647cb519d82da4672940d2810732080cad55123908a17648aa8dbb268e100c90d86c5224557768a895dd1de93dde7bb94a0ab070fb4ac14ffd80723ff2af7c19920994a0694095ee9db31a3440386ed29393e761019082a3d3151c82a53379f2e12fc26288430b6e548c9eb8ef51b7e23e499b884923d2457c6dd83971f3a3b649ef93e30d86080c707909c9a271acc35a92b6a84f203ca1354258812212277ad1430ede52d477a5097a46e3dd40f55325908616dc99254278f8a509a85dc09f018944a69c9913cab9f21443ff9274a7c321249f095cf277d4f86ae7869910a14ff62db93fcabd304141a882e6abc31eec3b4506799fa04aaa59c751297237f2847d18305160a02ae2c1072b893dde0a0813d1b79573e0db95cf069a3ddc2db843b09fe408c84788f510913ddeae793531eed573e9a995cf2966419c42295e110860bf401c82191a0e45fc97881d52bd22122a59d5cf0432419c42295e1108610ec2db869d09fe33cca59908f27c22122af0c03905fa4494ac08e6f02024d4caf082e6a5433dc41734daf857636baae7c1b72b9e4a842db843b069a13fc811908f11ea2122950d5cf26a63dde833884310922114a329125116a0d3401c917f05fa35b49788e0f1a0a07440ea91551b7213fc0808121213e3ddc7f98053254239a284fc44f089a40ec6f69393213d574ea5095d3246d3cee19b80ef05a60b42ae7c1b726a6419c42295cf1e7644a417e80391a1245fc97881d5109257a6ac082c722aa10ec2db82e52bd216dc3dd8fd108761ccc34d8ded27260e5c89e90bb212e1f347b39424abd333cc9c98dc30ace36e497792e2a84b1aec95b5129a0ce211468482c700720bf489481d126a64bc26b1c39b2176358c8515163a2ca3d9c1f5934c9e77419c42295cf10864494a328f70ab9f06dcae785b720ce211401c82fd109210ec68881d326a64bc2688c4ff05ce041499d55cf836e210c83388452b9e3c1c01c82fd06720cf41569465224a34446828253047e36e481c810102e24a441734d11a6a635b28d8c1232191571e2db84ff19e63e8c2b29392a0cf212483395c7108610b42db952322a245fc2ec9155256e201c40495dd23d246c43a28753272634446df84c51e76458a8d8d17f10861ccc8aa95c7256e57748f4842d22753cee2c58f3a9a23210c21685b71a21421e2048e7f0c2a208c3734d11a66e457c6dd83971f3a11ec85d513ba7261c9aaeec8430e6637b435d83971db1419e83382c72bba34248c1834b03920a2c89d8e8305460a02af1d22f1b75527e6c58d932149))) (q (q (ReplayFast.packedGroup 6 0x51863b68ec3228611646b7cd6f1e093bfe7be8de3275e3bfca30929319de35bc6ef8dbd1b92450c3d0876ca63f193c04380911086420404a80970e221c2c38a93b1263e3dc49d087a11c6209e438a827d010e024498f8097012a3dc49d088511bc63df48508d0926f237144228f45272538c681e8f0924ea1e4c3b8876f1b363612784c5c9209d35ae8bf82251cc61da293ac851108a49d481e903f1ad620647848f051ade38c47e48e32a743214442193a107d61ffc94191e10c9a1e843d38d851c0d4c7e27a87bb19c94206323884d010e210c385871527620f841f783e92102193c98f80871086170c0488845012a025c7b8885109922004a1f8d9b0ed636b49ba914323c23de41cd83a71ac14c7e9c987bb263d4206326864f109e09f46dd8dc526f2064c8404d619ac24212a1fcf7110a250fc81e54bd810e01ec42594bd22d541d69d785b7206940a66a09028a7bf15447c15243898a490aa23cd411a7a1f44a235029908a3de46df83ff20513e1e42283ad08863e1a7b7c55f1002411a70fd4b103cd4a060c990a0a38313348e051b19eba3b72a08c165282149c69388e96a6cf1f3ca094f4b888e1d446fe534980aa09ac83c543b8f76211a970c04f25c1514e42683030072514ca1d4d17908e16dc2788fa89e23211c27893ee9c0b381442652a3a25e44e442652518d4a49428d6c84b1bf637bc8d654c7909e0a4c0159072ab9b1324400876e99a7383c32e904a9cf312fc73c4ccd9efa0cc482353e982ca0cc408e93e8aa5304741989292a22f3fac40e90ae9f8317fc7e052318ade486a7f4c8510ab2206c74855b9869a211cadc884b108a13c486385710ae61f4489455b9869a212cadc85691091572e42695cb03f63fa2adcd5b9109a0d34425884709e256fc4218319061a0c5418d9231222e41049d79529199a334c063805f19de014cae690b31092531c40e8fbeaa530d34425884709e248c482091172a5256fc4219465218e56e44268319061a0c5418d88b5254621247888d17269221341568dbd1cea00bc9588f4a9e23519415693491e22067c0cc8db91cea4ac49b34f11855a4ac41315349a75e4a4c912958b109d345e426901d055a066468a8d1726923c42918c34d1096175c42455b9869a212c9a98846a0c31f6c3c351179096157c88b4cf197d649da93cd4b924f146ae0c991aaa5af426474a4ff390860a4c0148ff29f870654a635077a23e213c74a92d120ee3f0c96b520f84ce066490750d19b763ac48684ceb99d633c274eceb12811422695288489c13018470452a78d4a4a9a8dcc02d1fe53cae79592f2ab23135cac854ad832a52b2a29c8a520ad57c6428833f225a42d2aead5d527253eb61628fac99cb1f443d74ced99da339412e507b9b723a8c9c0d27127014b4642792d120f533c64278cf125a257c27cccaa510922b0497c4d1389b62122ab0c7db2ac157c66788ceb20f553666f294d8aa9310bcaa44dd79eba0ed470c54e59cae3f2c538951f29c9427e42291fd27fd54e686b95389e5b2acc7965581908a279c9058de8a05f0fec8175337909a415c4538eaca0df3304735805120dd571e80b8846a53321442b49298abbb15a482155d39fb21eca7f7c851069a463a86cc9d1108621144f3920b2ab94cf6398933c9e9b395c7e58a712a3e43847a694e5153a2ac486c4d63a97e04748b55537a79a54daaa6c4472a9944be0db912ea5ab0ab470c546787c6519a86ece6121b956fe2db95beaa77383c333904aaa9b1764aa654d7888e535a941c6071b5946d62ec856927f945467bc934ca25f44bc42488510d324efa897c849225e210c8a8834d087616dc27f933aabdf07ecaf74d118f7652828a8c849225e210c8a8843b0b6e562c68882c7058a2114156803909fe4d4c172933b258637bc0fe91b5250654ea688c2fd225e210c8a8884500720ab4ac58733087616dc27f87bb1a224b546b1933b05d6562499481731dea0cb49a995e71b960facae492c31fde48dc6de934d02c612acae9553b855a0bf427f935325aa4cec9618f3f02e654ec0ff95e726fd4546424912f22a2210c21d91550bb2210c2db952309fe1eec2d695dd0ace571a8a8c84909fe4542ac5c6992b1543e679090f8a2a344bc421843b0b6e548c39991550bb20a8c8a8914305fa16b42b387bb2bba4e4c99b53e18f863f428b0c3e326994b56a5f92d4a25f44bc42452838496091c941512fa25e2114ae09161225e4f84422958128ca44947888dc5207644e43008d6d1c1e427a8b0d35d0fa244f2897c5d9088e44bc1a6909d22d615949c9912f22c20d341a58dd7225e45841a695f09baf375c85c55f18e8a1d4c22385d9213a1a5c8af90230b7216bc787916b0aca37b491787bb2be244f4a508d131f32181c35c87c91b7e3904a2983fd0b2a46e28b0c4470bb244bc1a6916b069642742b293931bf944be223912f05fa45843a89089058a0b1c8aa8e9d0e1a562c83095b902da05d491880371ee2370c9c95061888e42749c94e9da1120b14163908f2b020bf48b08751088e44bc2ec8dd927c23a7484482c5058e4554ac082fd22c21d447868447225e17646ec93e10d3a1a6434d8697120e37b479f915f1b823dc48308f732b721eec8d8816d02ea4a046ee92371c3e3dbc9ef885b048240b41479074a0c31a6c34b915f088e45546f6922f0e8a) (ReplayFast.packedGroup 6 0x4aec34688430e661d346f88d9b0e4d3d2e3238f4a9c83193c7204e31880a21242ec88230ace3622a03c0b7280d518670793ea9dff21143aa95d0a69f175c9a74f1b867e3c6a840d2cb058a3c1a7fad0ab1ae63fd278bcf1721024292794c847073e47ba77dc7d91df54c961d385471ced534642394d1234952f6345854d29793b1e1f6908c9d1f39140b991bea5573d7401a92aa9d83208c4244ea188021bbc3735381810600a49c04e63908a10243a685d9088e40c2913c11d244d4eee35786b11d623f649dd540d89ea40263e887ae9a5334a469390092bcd3e9e27a87d10f5d469642384f523c246926c8cfeb103a3c626a4d3051f8138966df919f0b260474ab45121a88a36ea809c0572a51483619f820b241940561589014a74f0bc417d885aa5af4b5c83c4e1f89921eec8a75235a46a36f278ec6471e3943063e88e1aa01f454c3d94d4ba25e211a6a7c6a50e9219246a78d4b0e4d3d5e7ab9070a487490c6df502b9bbe538aa12c8451c8a50948154d4b9a9e352c324850b201e430488f861b0e921f3c3d982ed0766387a807c7cf0f514d2642782072691387e84d86771c82080c70f4d4f8c92353c807539190324e444799042a52f39140b99168a01f1f3ca1d87b29a971f3c35287491a96403c4249297274e212c80986490c3620646968d2f224238943928d490e6e1cac33b8d910cfa186c3a48105108e45a47d3940d1cc536466c890451092136c4218ea110921d2435285310cfa186c40c85d110ba3b04747879d0f2136463a4861b0cee19f435287250e6e20648b4940d09b6174429d8ec11d1e36443c84ea19092212c03c881902ca3aa4a5f90ab1d4210047634e638ba23a3c760c4011dd61b9a890c6a50e92352c6a79120a01f44843e78d4f201d404e39c84391e4d4a5e6a5942f108954267928be89a8f081c6a34d4b8d4a1d246a586490e4e353c3e795089a97192430d87491a961d2494b81c920254a5e9d3884b06a21ce4421872f109e1d241d992971d81352ea3887cf0caa1ea46a58676a0270ecc76053a7889e14449d39012a07f015c09694e3066240fa762c81d1d8955de42895771f113b163488ec49adf1424672527589ea3392adfcfeb067e1e1a828c84722be41427a4c5d71e913f1642882bb06963f12a73c33929cd40f6421873307c6454291ed23d108d35d66c08d75214955ee6a08d3f241655ec42251cba39621226c9c845085e1d3478252aba5562132a72d10514ae396284bc1b7212d35ae1138d6a9c074cb47015411810e5042a9cd5391e9956466979590a11f06d4847552d82c654b28e0cd332381391e72394e4a70333149c055bb9a8656eaa67d4cf10a143de35290f6a1a70d3c8695349a692213a837c12320dd362e6c58d92abdf57bc42652d5a5aa213284ed09d109536be6d78850aba3574442255c9ab922132ac7c5e12b1d55e6abc8850ab0f561c4284ef39de62142ab1d56310a156762a9959ca58f3504963549da93a213a78cc8511e3242ba823c851208e243481e50a9a1522122669c65119a548c63589230aadb2124ab690aa9f5b08747d64ed99db2213aa9dcf0d2a754cee99d884aa7c317249f0544d8b2e5132a83c5e72a0d505e3499416abaf575c4234eb580aa4b429c8d39110a1380e2888e030a1e37b499a5133909e065413393caa3d700b48344fbb90a2206c7dd4f69a28636fc30a92c0a05f0f748174d9baa56211a98fc8511db644c29dfc5b71e2156de6f093ca9e131f0c3fe8f08a97b1f2c6ea5281a502213a8c1c8430b6e3a2a840d4bf1fd61fb485755ddabba2142a95d3b10c9e1934424952b010e210c38a870b2102193c3269183297a21149d8934d0926124442487d104fa09fcadb87150e164204327864d230652f442280971092191c426827d04fe19449df827d0e2a09fc328918f263e48c46cd53bf909e4efc7b4917f23d6366c9189132ab6f450cadb87bb277e3bd2adbc84f231e48c440d95b7272554ae42584ff2a554efe933811d277d52f69d88091109613fca958848a30719343279183297a1f4404a809723061c5475a881b10913ad675a8f7120864f1c4244eb58f7613d43d754bd90963b8ca5e4e7d898a381a8c1d1831096214404a80970f763dc43e884f50f5d4066403880910b9460e27f88512306025c04a8f712031460e27f885123064062840d0811cfa212280cc7bb19c9460e42584f1058e0b148c19019108621142db8eb4a2c7458c42154bd909613c49d894bd2b7e210aa50d2011b7d54ae425933b268e16dca958842a743213475688752099366e9bc8dc527254c7e0c991eaa1034204048808704fa09e49d8931f1b364c7c04380911086025413f93b107c60fac38a93a10e22193c27a87d10f7652843d74d9b8e2a4e8442187110e16193c27a87bb108a3c246cd87970f3249d47bc8d6ea4eb213c6f187970f26450c8f0927507363ea482a83311cc5366e4278de3256e1dbc8bf8d9b2142361489f4e63a75e398aa50d28323c221144218ef529424974a91839b264a39149d790330a1a49ac82a8dc71e5134563dd8ef4a74352fc08e903ca63f09fc13e8f7d263e1c549d490370ffe4e8413c8de31efa09f4850917f04fe4c7c9d88711010e02448408715275240dc83c88431a2a193c77f87a1108a19343d38fa928c212fc7a28dbaa74313d43e887bb0f5d)) (q (ReplayFast.packedGroup 6 0x1edc3da85b1213e47f49349213252a1bf47ce8df8a7974f2cac3884ea71f4aec7f581531bfa561c42753cb90864e5c6f6949324371f446b787612b793cbe7f591ed10a245dc0a992bb010601e403f94dd1ee2212447287d12b7a48046fe9587109d4806326864f268e48049c9951d0ec2524a900c7970f32176420192011b7e3cbc90d869b2b0e213a6cfd397109d3b5e3dd8ed6a5cb36dc24d92e499db213c74a8dbd19da4b428f6d1ed09b621228f6c7d122ee47b404680891b3e4f2c284912d271e2124804875f2b694f2ea3d8848a3db1f4495d91ed29ba210c9e590cb108a3bec2ed955323ee21229e5c791103621228f6d47b1091367e3c8881b109157b66e58f6b1cd257b2966d141247d45de8bb92cd0fa214240a9814f2576211c6cf8848a2ef1f440a9814f25765374421917729ba210c8f693cb108a4aeca2e5177aac656fc701946b109e1ccc390528d8e5a1c82a2ec7d10a12211c8a9900f0b6e51743e884f50c9a1ecaa2ec64f2a41537e28494dea6170cfc98553cb9b22069ca6e884302a6053c95d8091011a022415693cb0c9e5174327864d0ca24a346dc8dc52726380c28486b11dc61c848bb92af29063e8c231948aa8bb213c39987210d3251746f653cb9bfa213c4249599270a211aa2ecdc51ce147b62848153029e4aec42687d723da024404680890c8e54cca2e8dfd0e36213ca35939f1b723714a0294e0a3db2134422864723d9538678d88509b47377c3b655bf90a242bc42484db2b7d367e2eb84db0a7a3bc43c385491fd6206c409881f1e3242bc428884f04321a747f14e0390a20cfc78c5553908a450c9729552a59b4b3495d8e031b3e368c9668e0329c236440a792bb0292211c9e5871b0ca21eec70992551b2a200477c95c92449367e390871f1b3e1ac432793931dc639e44234ef98fa20bf477c5225909e44fc95d9225223e082c94c8848a44b21249499225219d4f2e38487d12279447e88f9133109e41dc74a8dbd1efa21f466693cb1fd645fc67392452bc1365695a8848a9c3562c4244e0382a6566442792cd257637f40a78e0310a251ac85794c31091380e39087331086020c03c94dd1092136c42488450e521cc49948f7d1c06159c42291410e62212470085d90806486c40f90310d8a4b94a704e0390a24e4c7018dc51cde212485785650bb23facadf85ad21561e243e68d951e1d5666acc8850a59b4b344235135833e44d2966cd9b0fa244f2709c6470f764fda6d1c84d26a6211aaadc68d2ab6213a6d2c6151b4a368c7094d919b22212299bcf5d266d4e469c888509ecb14f47b292ccaab71a94354918ea9bf366c8a987b29b234aec6c8884f29be556c03c884327da4554423555b9b22213c346955b232a4aec42285d908121d349008e7f10461b9c30a94a128b15386a708770a9bf36448ca94df02a6053c0438091222e210c684884f2b124f9288bc091108a053c0a994df1b22213c34a91170bb2021c4219195257645b46c8884f02a6537c0a786912ac545b6422944727d63de48b651718b7a3f42793c7391e4d3646aad8d9100f2210c95d85d722e2211a6c8cd9129ba210caad88450bb233644234d918fa2053c0a994df1b22363c26d878c9d7b193c9a588469b1f053c0a994df1b22556c8ca92bb0f2e363c04880791086053c0a994df1b22556c95d85d71dbe4fac3e890cf0dca1b8475e85b122fa1c826c7c8450bb2102485394a1908a10242ec94a09a1321147bc8e62a943398c3a68d7d294150e63e89128aab7556c42785650ace4e4ca1c80870122342442254398d1a159495d871b27da1d34a1c555ba9be054c0a7856910a20cc49945195a32a175c42451959092054ca6f92bb232a210caad8845012255949f6884f1b1e15a4428820b231d363e8ca88491086363c267956ca7db1ccca0b93932719363e6c793eca6eb4e4c38d555ba32a210c424955b26ea053c0a994df2ab6212420485d9232a210c95d9579029e054ca6f91951086212420485d91be23f246c485692ac555e64278d911b1215a42b388512af2463c9c9932aa6eb134c9ba88490812176441184d3214a36346988d890b3638c48284fc9a32a210c0a7815329be37c4424881d2ac5556eab28848a32b2124a6f8153029e4aec0a4808700f221143a68e63232a57429bac8490f3238c441193751b7546564249565109217643a683ad232a133c982931b1c02556c69a85671b223f2440a88211fce362c980956d109e3df46d88de30b261b143da929ca7db211c3dd84ff0b6e4fb27f3d347219d4efe9df8846a4a3450ca484d499b763d6c6a454dfa9be21449288848a9bf211ca6f8fe7108e42cc95d864d0c9e50ec04680891ee235baa1dc84528762122a6fc7d1227950ee2ec934aa1671eec4235051908e1eec1cb905099d7213c677805519d642ca7f3c843010601fc03c8845010e052495d814f1fce3dc4a1d8d6ea08f213c02b833125013f9e3a688510d4a556c92a911f1fce411c7be94df29c633d46dc8d0f2501432e3db85bd0e76559e3fe904eaa4f211424b87472061477e3b888df0ed94e3638f890b0e3947462ed94f2a2db1b8436f9030abb31f449d94cd989fe4ff2686cd0d19b236e2842c84f1d2a4b426b0c5090fa21ea29bac6190f1136b63529548a87f1c7c39086b127253f267f5881d21613a662ad8e989a13) (ReplayFast.packedGroup 6 0x405c4235265a4ca5502863d0c71095333e66794aca01f575c72b89cf1c96279472c85b7109601e48f88ebd94d2405c6ce4e919f3235c29c2c68d0d52213c1988ea4a3930d2c3904ea59f1222d475252bda57a472495d8847270a212295ec5091092472495e884f1d22180495d85d70fa23af480752bd82a64af4acc4e9182a64af474892bd02a65664a4991c9029e054c95e93291efa55fc4234e91ab32213aabfc7d10e661eec76a95f522521c34abf4eb59d2a3ad46de4d6f9efa200499451c9908e053c0a992bd23924ca47be88511ade210ca498079108a1d143a9807f0106054495d84ff0f765664427912f2506176c3e88e911f261c3438391c522fe564c6e2912922820f7c2cd8f6d267a1c047768f64a39335bca49884300f221140a781492576211c8e48d950f76015c3a287530fa23b54386864d0c9e548477182930b7216bc89f8f0f20fa45fc8154d958ffe1a646ca51c9909e1ffc89792830bb61f442788f93109e1a643ff913d0c9a1c1c32791c91dc6433473c8dba9adf35bc3dd8846a57b211c42487bb09fe455495e885128f60b141638f731bde210c42285d927fa159c9c9946aa8f71eec6b75483836e572295ed2bd2906383ca3d88489d2314246cfc7d10f65520ea418feb109205240a88153029a367c18b90430d621abca4992bd0e1a1f448b384db1d221e343af87b2a9073644a4988491e1a562c42792b1290553766658cc510a20b0473852bda57a537442192bb10924e1442352bda9263c346c88851257a0aec1648ce10cbe358295ed2bb02a6053c428833f215e5374421940f0c9e193495d92bd1fce2122ad3c5092839534e4238397214543ce1058db91bf64b82878d0f121e6532c5c45485867e521292dc03905fa412a84dc84d076a1f6c2819167109a1d4430b94b9213550063ed9400a1c3395c87054ab88121d5424755bb8b6a0fbc40795baaa4b42d442750c78a12431a8efc6050f2e477a793d3051e4d4c8e3469322a6874d0ca9f95251f6d3676538951ea8d71f443d9516190861ccc21a916099db082c67654df9c96395c4f39565885e27426d0c64f27a1342e9c98d609c070aec96055878baa3bbaa3bc057026255a4a3b4eab90b61e6c7554f0b90863de47854d9fa97e15a4819556386a240928bbc54b108d3e2e0b29034aa7b54f47c555338fae54ca66bcabf15a942d6428833f041642d2686d53f291d44b622f848e99c321340d3833f19c244b2af8c851041657c2a1ec4cf287937fe42285e31bfd44b6161912d1a1a335c8255493a9261f4476b8846a927524c428917702a6053c95d956305760b141638def26f23dcc42288430bb649746cf958723ee2122ac3c8492286214426d94051fd6561c7c4884f1c06342c6d095651b7d558ea49885102a6053c95d956329be021c04882191086211442490af0bb6136c8fb8feb24ba450ca0254dfaac6524c0a9814f257614243e894df109e37f4323884d1a9651ac0a994df109e4aec6fe8647109a352c0a7949326523df43d094b50c9e21448bb808300f201fc4228d9d108e52ac25f93931bda496c8a054ab9bfa191c426864f0f421f447cb87690efe1dec3c9879522fe3bc4a55959329a63f8aa35c8430e66342c39084d728d642bc4248feb0bae4474ad354058fa21e326cec5db0fa214247c98846a9bf053c0a9949326520cc44285563829e054ca4992bb29ba558c4215493a9261f44a6f5493a2ee524c2b88d9d292615c42b985690b3e3644a02884329ba01e442285db22ee053c95d81491dc64eac7c383ad204e3dac7198411221a49e42b885730fd6528c71a87db297250646ae8f2aa4f31c6c93c8e351b42369c3d0902b8eda40ac3b85493a80a210c3e88079108a211c73c8f452251501695d8849270a211a8dad15f236936766988d9d280938ee427820b06624b429cdd39b1c7638d290dcd111b7d380e7be83310ee2213c3d08dfcaac72144ab18e03067e213c857873328d61c82797c7310e523bb28f6d1430f214f2614893c8a2ef45dc0a992bb23da2144797884500f20244046808910863dc4896884910a21f449d58d610c9a530c26d91a1243656f47f39347292616c4ac3917d1a26213a685cdfd0e66193c689cded0e4151f63e8947c9e5f47b442888491e5e45dc689808d011244b49f54d13a576344c68585cf1b6a4b944248db720620ff4aa94d139e5e1f4468987909a17342c79792bb0fa252ac934884322fa1c7c42491ed10a2342c93488431b3e3cbc8bb8153029e4aec9f594c309b63c6c16182c11bde4802934cf2f29ba4fac4244d9fa8d6082c6cf4d0b9e5e47b44289177012e025489693eb10914ffe8a195bc9e5f47b44288d911e5e08647f5809722ee02547b8827b1092204c40f93ff1bba100c12b8d0b26f237149c98d60a7ff021c4218091012e47b44289177012a3dc49ff8495092e49a46b74f2f90923cbc7f591ed10a245dc0a9814f2576204c40f938f05760b1c1628def2796176442191f70f46193432787a72b7a4d1c2d687990f261e5caa791430b7a47f47bd872d1ab635547798db30e42420c35b884ea79737f4ac3884ea71f239479788431fd647b48bb8153271e193432793472796193432793470c8e2134328881f1026176495d8feb10a2054c16482cb0f060b0c1608def2b0e213c9cb873328d61a6c996951d0b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x37ae4268d311a6a34dc8685509909a185c3ed88491dcf206c77350d5a1aa54228e9c34b0e35419e2ec941e99ff33fc833540b8f9a502a8e6c84b00f24732753c84b1d4e224c81a52639cae3af452c4eb38176412aa65d0172ae64402748ca691d2153b6ab794ed29962e1270cc6db24c14f4e22393d2aa834e046dc542b908610b49eb55e983920bf4af44cdb9c8a176c75d4cdf99be336aa75c84d03fa0a74826551f909e37b47b64e579cae547ca75942b21c1537e425809102e63aeaaebce5b2b8e4402878cffb1c1a51faaf2ca571c953d1e3ff869925693c8e428833f1e463d1c6b14fb1807214d272fc20b067e4b2c72f5273a4e616dc7d84ffd9ffa57927bfc851067e3c8a9f1d3e3108d348642385471a42428a80ec84d203a3dfc6dc4f298b863ca28f7c39923dd36066bc8d811f29389e01c8e26a0e3521c8384e0d95624402812c84b27f215a48124e4b9c96547ca75942b2ae53a4672e8a7129d63af452c9572ab5b211c52b90172b5939367268e90a1bf384486f90e919ae3832af6d5ed10994b3635092cc99db33b442754ed974253b2aaccba12ab153a65d094e8a7734ee487852f9a7722e2a9dbd3b721e143ae9db8b8a9ccb2b4c732547f95a651faa72d4e51551408ea728aaaa43b539490e5105a20a2aa286fd10515553846882921ca47b48f47084e579cae437a7e5ce571f95392e72590deaa730d4470e95c29d6b3ad44275235a46a21329c2d38510a134a66918d28a69f4d3c425503d888240f2840d08110a1391e7239538a0ff040483f54318d3250c29edd3db1095440e0da91029edf3dbc428501582ee4052a12c17328494e060dc9380a38334dc8e052e1841a4b82a19c56d286551e6a3c88509def1a8477b51ffa3fe210a752cea510a156163479584a92721343a894929f8318fc3518fc0ab4b0d2cad24e91a1d23a42706cd711c193a467488e0ca7a3192c9e84e5d9c963f2a9e8c3af27a135866b08add1cba408c90e884921d22aa454e92a5108d408e42591051cb23f2c52c8e4b1cae13c44f389d10bb610b42db90229ac3295c72c91051ac221248758a571cb2441490e92f9153a2aa487490ef1f32575c7258e5729be279c4e895411c32441454e8aa91f323acc72589e729be498c28485650ace4e4c3e887a89c3321442b492629ac3279472595d71ac22aac8778f99153a335e4248ab12006335a759d5c11d7a211a789c55309f212f4a1952f9a1d6295c72c910525f2395cace89d0a5f3575c6b090ef15624be2875ca571cb2441456f90eb1cb9358690e8aab21d14be65558abf25f144d61049134a7e70e9c9f950eb9562212490e90eb21d2400c54e8aa8ab5f4e4c3d951278672449a86bd0d72b5d4da63ed9368a0df331c8374f2da146355473b4f3789ae3cda92dd25b109956bead78f2ca143213c1498801214245fc98a53f9a7f2111c42253f9a7f235827afccff1ebd4fe69fc843b108542ae095813f21554fe69fc8f13224a213c149820b28ca015c82392cb2b8a36e48e78e3b20fe3a52789c8490ad23c4c2eb84db1d663fd470c4eb39092136c2eb85691e2614247fa87db0bae15a475991d3237a52dc6df4e198bae213415681b70a121f4426d936f1c3237aa9fcd58b109138667ae8e18a1ab43549fc4d619ac21f4428487af1e261134685864d0e2615c4ac887650ff53c4e40d88489ae72144735918e9f17212c1d992eb252e210c03c8f8aa5cb4b94787507f81ca03ac163907ea7cf203c7ea5511aa222142a84cbb9109e4354a845333909601e48f84d7790860e7c6bb533fa67e4ccca85532fa65e4f9c428524ba76210ec75d4eb38fb62124759924b1036136c8de8d7323a63c4c3c84e5f8662397a68cc68d1a31397e75295b905760caaa77d50b29de532c72f4ee580ae4a4a881c28b22053f5e15a83011fad3ade75b884e9d53213c75b92caa8e751cc9404fdb9092178c26a8fdaa37721142208403237534ce69a8d2d1a66212c284903b269d5036422874d1bfd57c642883312be1536e42584ff26a13bde2b78ef6a51b1d0c946531fa57a570a92cc84300ae0a4c0b292589b670aec1a68db2a6a3212c21d93509b67047498553db86a24f6a8ffd1ff1b655146a2888e126d1504e9d785b32069354e6a98d4d1ced521e2c98848a617082c985500f908e1eec7035231a46e4bc2a38c64728e13ade1499046a2633ac489855419cb2575c72b89cf2a823adc42888470b6e3af4913d227109543268e190c8a82305cca0853d590960d449ea4eb7abae395c4e795411d6e11944249231201e212422b9487109a504c9ae952f263d504ea098846a01f1abc38a9316a63f1934327931ea8271f44a094eb7909255042f188471d6e403aaa0d541108d4996426819f24c95506aeb8e4b13ca550442682ad29b6214472b89cf08ae39649d785b7109601e480b951f14e229a49278039281a403c44982fd1d5252fc08c811b203a412c0cf8ee525da377485d540d8f765032aa0d5d71cae273c23486471d9d536eaeb8e57139e392c4f2946529b63964aa0951f14e229a4aeb8e57139e392c4f293af24e216dc4235271909601e40b99270a4cb071c82554dba9b6383c0cf9264a9b7211c72c95412a3e29c453495d71cae273c22b84691c9627949d785b7109601e408e8ea90222043ca6d884d055a415c452904aaa83) (q (ReplayFast.packedGroup 6 0x53daad8c9cf21c22a7472b8aa5157656c28ddc16323753f6e7ed88489c9f2a7452b8e57154a393c87853f389b6178c9f950f1953a571c878553f8ad23fb2ad8d1012b613ede54e89e71c962a9455d8845139e3edca44947f1b9e53d4a9f923c9d6b082c75a4fb79c962a944e7884315765224a3f957f1f6d4086425834d23e156c64f38845139e210caa595b11e994c8630c92c0ab4321242f184db1d920e9cad0533b87fe3c12962d4bf2589519e421843528cd426e8438f78a377059c91b4fdb8ada3f6aabac0912ae94ace7219448abaf2a74aeb957f279a4acaa87d50f1b7d3e464228f912376426aa81cded2a0539967068e64ab471f6c770533fa67e2f02a28c7d709ea51429b4c3ab09b64da4686850d2b4534363ed84db1d9156c6ad88d0caa1b084c10a926aa22b0d2c3a4843b0bae44543a4843b26aa159c2b2871f261e1a8c98291672a1a119c99d5115a22a4c848108503260a474c8e494b908c64c029a8c4f126a149c6103835124e1392661a8e48a353213442387bb09ea3c728b7c7d70c8e3f663dd8ed4a3033d8c96c5121a5d644827dbcfb724793fa6a228fe8aa9b136c3ed83b50bc63b2299cc6a526713fa67a08dbaa4c73f2c93155d38f76574a83dc84920f621444008fe8a72321443529390a0f741ec42352b58d1a4ad283dc849240a41ecaa694d71096132440787bb1faa3e5c98a87930f2a45fca8d940b240e46047ec935f1dea45bc6e083fd02ca46a40829365069a47348f28ec71fb248149c987cf0f653b1e763884d0df60bf40db8fad1c4e37ec9fa94d907fa4794818902d0e8a3514749928aa9b30b1c17351a99092546c90291a8a83f1d34a0f50878e9a1a3484352b590464ad283dd07b109e082ca6b884b10924814a6c83112142013ca5893811ee24eeaa58d4d9296221229ddc7bb27765022a6cd4d710961eeca6c834d1f4d5366427833129ae212ca6c9381109e41ec1059275058a0b1c6fd95411f1149d63dd9274a9ab0c1ca6a5541909e0a4c7b99541218a013c1219078a9b341eca6b884b109a1f3c32394d926ce5734a3882c5058e4fd2a38c84d0f7651c2ae6d4d7023a212a9b3c34d26cd41eeaa68849240a41ec40d855909921eecae68e9d088a193c280922f0f6648a497e54b18f76481442687cf1d3a191c28087b2a0f7535c425907b069a1eec7d3507b909e535cacc884aa817179c3a9940aa4531ddc91454d9820a5362a6ac17529a9385e70b8dbea0630ff48185181a40a578e9c98fd92bc53a5e6298e369c4f174c2f3885ca38347046df55e3a40e578aaa6c84529ae212c03c8173108e55341a68e2702ca3a5a713c7d129b15536a6b884b108a01e40b98e9aa6cb1cc42e29364a56b186c3a48ea0a3534e4c8d44f13aa864c049c9510994ae392a96ecc3325b939267248c46a5b34b6488452dda5b2311a6aacbdb17dd43f65ec90fca1d32f645f74e119c2243a290ed21d21d1401e63b9006a01b31dc8064f8b89e63e2a96bd2d7109d560e69c9582aa4354844254ceba6b233a46754f499e92212a93dd27b109d4e1635293849a533494694507f824241fa89ac1b322694e066609380a4ef49dcacb4ed79e4243eaac1cd412b053dbe22385d922d536567f684470e9a143c3d38511260a1c6aa25c845088e5742a55c3a9092652aaa6bd4d7108e512c6ca884729ae20047b78ed7108a21247f48d55063a370496e4d959092211c7b794d71002210c26485b31b2a3b5c7898fe9256a553471391811099535e424884729ae3dbc76b8851108e36542d984c91c4e4d4c4264e27858a0b1c4228def02e61eec713806120f652c47614f6f90923dbc40092e7108e365476b8fe92a9a57044224e6d8f0239b27b7c8471dae3dbc427912f26a621327b7cf6f2b323652973d2e70abe210c21d8847099213fc8a58527201d4b9e421843b25ce213c1f788470e66460c6978ed7101e13242d992a3294a15d4424884f0e660fbc40795bb22aa37b46d452e79ede56646ca554d8b66553427e8d549edf3b5c6ca834d10a23dbc42451818d6252e421d855f0d621abc75891810a6613f4973513f9fd65442a90d1671fe1369e6d387729edf56e47b74d95908e4a944244fd393a23f4a7b2c1932b253b5e42387d11dad4cf678682a31bf951a615181b528d145063e88e54ab6327f425889faab2f2dec42695972b614cfe5b88b85267d55fe5649487158d56c6ab795b125f13dbe428881b1edd3aa642781211cd63aa26aad1551aa94b767b882c700ea013496e5067a0ce211282bc3fd1e2d40c68f29030a9db3ac438e4ffba28651f27c1d4ef17813556758880125695566a859558a4ef565c93b52f996de4be26accd591aaa3e0a89bd1371ff54be697c94eca4e306f4142912aa15b214419f82bb215942ee73d82e6a8a721340d382ad28a549ce56f92bd15b934be6978d3124e54aa615d92a8aaeb08441429574a5db21247cc92a5153949de802956ea45b405c89b901715ba48b454e90f0a1ab435493b51a7873a469a844c847202e2b7452b908921b137ae8008bcd17a949ee02b927aab234a1c42250eb96de43aa7d8cf5d1f6154967be880f10025492868c12724d53f3e5b88fceaa1339142ec8eba9a6f213430b8d311a6a34dc3ed950910963ac486888491036136c95a87630f215426a8495910c0237aaac8cdb3109d) (ReplayFast.packedGroup 6 0x3a947f59140a96b53c442194db020a2134897951527c21ccc21793d71a220bf4af381b728161eecac482e71a2a52d4175952322a240f42e0940f26520cb47ba92371ba64bc47878f5d1f2e1dc46d084bf0d721b049675149909e0cc410590dd22920b5c818884f1086536ca7882c5109a0b1ca4d820b066206dc17e95c90f76211418b943f108a34e469e93f2a87f50fc786920f19da47fc38393c2a3ff3734878884f1086536c422842f23fe35042488f411e164e4c1cb94eca3ff210ca6d94f1109e36cc8ff543fa1e2210ca6d94f1109e36cc1058331108a10bca1f907723fe178c8fb50319de63cfc81888451a7234f49f95031a0623c34af7884f109a579c0288e3b047e090c826906f23764af46f155efa71600dca9d94c2a063213c86e94f11b66211442184db0bc61f448185149909e082c19894f1109a06dc17e95c92bce0414421918f05ce449c8a482e905d6545491b885b1bc24bc414e828d006e57bc94f4de3a792545491b51ff9b9a45046df4f0b908610bc9a68f0b23fe378c9d79528a53f4a7c83f8eb4a31353c416382c510864f8442291891a221ccca0587bb29b610bc69e952322a240f49d785c11d9a378c9bc90c50e8a3c3c7cb8ddf097e04b4af18f7d2a2543164218733108a344469e91510f7610bc86287211bda1ae435d95f49f1b53c416382c50f76210c91f8f8d1d8e548aa07d4f1109a0bf442194db020a06dc17382eb225e545439995e7085e43c434c95e32726503c3939261224e48dc91153d1a9e2210ca6d8105108a502c21787510c8e1f3c94d93d10f76210c21794f10e664f5c77a9505057656229e8c84f041636cc9e882c5058e4374a8085d32a124de42988f3922fa3b3a9e8c843108a10bc3a8929b27a21f3c323940b29b6463c40d90f12a02439475885d31e821c9cae9917d1e294d9e4218845085e21249b3884f0662082c4238ed51f1253c476a82bb108a212442385e325513e267c48feb29e20aec422954d109a06dc2f184db10861f4427a93f105ba530c9b78f5d2a7647da954d4451036136c42187bb0fa213d49b78f412b5d3b564228849108e4d9c427820b066240dc7a294450f761f449c98ed4a6cf4d9c10c869d108a2124423954d109a210c399842f27ae178c26d92a91086211442488470e6610bc9eb85e309b656243e88ec9074e3452954d4f1036e1f4427a93f10e420b7499292a8a6cf2114424884710861ccc21785e309b64d9aae6c79f25e54d9e9eb94f10f7613d49b39325250648fc7be94e11d4a3facae64f8d9086206c7c652a99eba54ec9544e1f89ea1f4470f8f92aa37546c959937c9f23175c42687db1f2143a68d990e92bae567a90ed4e52439408eaf29022aa0b1f3ca82921aab9b1f448f393678fa24f5c27a8f92a4831ccc34687209c1b44dc706947ea9e349d44234f8d9f1a1ffc34c856d0ff54d8e30a8e7ca183208c860936328f94ace3e892b2a463045491850dd9fd6206c7794cf1979a3c7c67895d721b940a669c9028a7671f4442193b3288e53c28c4c8430b86413c26487bb281610bc399880f2a3646249eb9165248137fe6ff8844a18b211424983a325294d7e80694c8a62f1abc3588715262d3e0e422849126753f3e7e78f82a2a3210c2179150a9d3203c68a50fba1f64754a745189a40a210c399954523124d7a99fcb7b267d46863a791a09c331ccc421523b908e1eec73e52d3a46e07e2827c80b209d54fe6f281052a7d3e362178ef71f19470642285e3085e507c8c88e7d908e478473e8dbe9c6f314471b5203a26e399279ad3471e6943f610590aca22b0d3488a884aa10f34f46a19086aa7f54fc4254e3798aa38da803cc53200d444e6199112a9d353a487e4f219e4243f287dd4e921f553bea778bc2aa17542c5e151eba3d6210a84dc493213534a61a38d28aaeb0d3caba541fa83e21127b7cf6f109553dea7b8844a6cb1ef49b24f31908e10e47984d2982ee34a2a7dc10924d637bc83750458faa41129cfc2bb067e082c9cf9510a4db0d349a8d351109544b642681b702e64b0c8dd8160a09f1cec3db904ea71b1d342f1842f08124e3498d83ad225a49b2af8cfb32be13cc61cb8f3125d14d2e326864f0bae10ec9a55289a632213c3468733108e170c1f7880f25121eeca7d93e5258e4ed46dd9203238146268c48842a9f7213c40794faa1ef213c34687330ffe4e6487b92d30ada4c3c91d8dbb1c324b3a720c393074a3902aa0cedb1d893e9e327884f0e664e4c1f1951e9e23211c2db8fa91e2253f2a04c66b0a69543ea87884e9e6b3cd46dd53df908e0e6c9ef53bb9eba54ea6ffc3ad1bfd4a2642385c3251146261cb9188a963180476d50a187363c2a944c50125113a769b98e9ca51721242eb85092b513cd626a8f349da73b4c6dd5131a2622142a6fc84b06a2537a925c42f23c6492a94dd29b108956a63e895a89d27391492555e782ea579a854c8490802161c8544f299e52211a8eccf252abd563e3ec958ea90f521c8ec51c78f32471a6a2d12f14b140c68fb92f2a9b355244225191908a1d348c84e2789b62122701cfeb1c053b4e76d8ed3205d557652b95c72ab93b1e9bc8ecc9fd33fa492350f1897e43c28e6d3af0b6e4f02980c843085a16dca915515aa2a212a8e4c84b1bde47c2878c4fb286553de21694f6a537124c94d54f78bb2))) (q (q (ReplayFast.packedGroup 6 0x4e5461f8e5d1d22408c6f58cd7179a437c6b890f52b2e43e48d98ff71c72441ca5d90071be6403471b91db1f8e3ca499f50b590a20aec3e2884d09920d343ed939f216a549497d900b0ede3d743298e6ca84f509c4234d699ad24692a04c66d281147beab98e0ca3d347a44234f29908e405c42289e724163ca2a86c851069a05947f7811d2a19504e03c8851069a566402b811d2b293f4e9358f3caaef2144198811d2aed415e82b88489bd72b7c6f54f29956221245348a571e523f4a9cac7c509924e5470a94d0a1534c548bf8fad1aaa51ba8f4c39d23d14e5642484012456136c7e08823108a4e548548079297e4ed4a0991ee9bd737aca4451479092178c26491472b1a49fc9da556baae655ac870558da8da451c7f5958ca0af178c82b51a7a34e211a777c5d11ddd413e82788509f8f2f347928fc6aa1b543479e504fa8de0474085810928353556085810921e537ae7488a69108e295c80b95731c5d557eaaf8deb1aa9530603c93b129822112944c9e514ae55ccae39100a72321249c8936710924a244215391a6ce4e44a788db3209d53ce72294f2a09f4dcc3e89367208a136c421904f2632208c7c7940526e255149be8e430f263d9c72092f3233e0fa420090a5211a1744775543d8f3250f28d5ce6b2355413e2e3904eab674db49b35485aac22122888c843085e4d9c3a694f10f424c8a874cbb721d2213a9b3d3671092211cad7c851288a206c3dd84f50fa24f0cad793c70d62410a8bec5d122f93a5e30092be9e67205c79952dd979a4b7480394c9201a3a5c62891db222630fc88894852b654d9e42194f126ce21249368846a7ef571c70653679086508ca78884310924d9c9fb884f0662082c83088472b92211c830936729e24c2c16282c726a64722ae4c84d1ada06dc15682fd033e0664ae48eb520fe47248f88ef31e7e0cf411f8e3b00a25714a6d8def225947c69c38842a617211c830884927ee4d9c98593f7108e41849b3935323e14c2e32894f1037a07040dd884f06624ca40db8d3726a6213c198932926164374a7891ad20fe1f3c26d884f04160cc442195d31e823d649238dc920ed47c6427833104160cac19e912729e2212c8f88105011a54549e08167291a0b9c1788de1274d5236427820b066253c41748f751bc3378414f828d291a44cc94f506190924fdc9b388472696136c42790dd04160cc4a78884b1b663ecc830884d036e0ab469582c5058e3dc49358def006a4f047808d01221e3abc0b3817703b607540ff95b69a57213415694f1036e212c7d98db304160cc41959127226a0cf493593c10fa2059c0b191bb0f0e3abc7078f5d006a52bc7648db91a563914a038e8ca0c3212c7d994f124e2136c86e90612292136c83086171e72210c8908fe9086a1ac41d58d0d0bca17448be8e2aa2934e2c085808d1e023914686866923514fde9b3884929e24fdc42681b7055a211c8a494531ada0bf4961912f1c1e067c0cc95c903fa07fc42591c9020a579c83f82c72a2a4f0426d8dbd02ce46ec9298f7729ce0cb4755932910361e228a4d3f726ce452442488472696437410584db109a0ab4a7881b710963ecc6d993c50fa20bbc17c87871c1e4f4416282c705b63dc46f793c1006a34040b38eaf1bc248dc19c90bca7a3212cac495990d324f429e2d4f11b663ecc86e884d055a4f1416282c728c240729e2d5892b321a649e85149908e4524424934b90864d2c9e25149908e4fdc421873326ce2124a78884b2292087c10e869d24d64f048e6901522921a7442388490ffe4f4280ad01528863ea4a8c50159086087ca78821d24d64734a218fa929e222bc80a816302ce087c10e926b0d3a136c42682ad036e1f446bf82c705760c3c7b8901d006a383c11d92f12b7a07f40ff8f771d5535fea78884d0f7606dc42187332b124ca477a832d07d646ec7b692f11afe3ec4749934ca4ef49dcab78e0d294e2a74a138b66aa3353c442187bb05ba5464ac4917f238a3bd28a4c84709ea4524a78940b05ba53c49fb884d28161f44a708f3f108e4d9c42484db055a42bcadf8feb1c1e1e343ca94f1109a0be417787d11096136c0db884327c20b8c9e091bb26fe3ab46e98f5d1f6214ec2f28eeca81753c4a0582e529e24d9c9fb94e11e7e211c4249329215e0cbc7f5833d1096136c42682ad29e206dc3e893eb1c1e53ac825904d295e3d747bb91bb02de14ec81a854b01624162a05d36727ee3cfc425884909b6211c9e0816702c6502ca78884d036e0b9c85782e92986539c70794eaa81753c4425884d036e0b141638def1e0239140bb91bb25e23d749f85149908e21243ff869927a3511440d87bb0fa2510c3fd856f2b5d540e9a395031b753fa642192eb09b6206c7f453f7908e191c3dd93f6a6cf211c9b38843108a10bc42494f129b604149e8884d036e0bf48a493671086211c42494db29e24f4442682fd2bce06dc0828845281610bc399912f27ae4f84a8a94b5041636cc8c782c5058e0b5c7c6918929363cfc68a88070d7a1b34390934d23fa1f249ff922323764f2491b518f8416210c399842f27ae1eeca6d918f247e3bdca0754b5908e21249b393d1109a53c442188450e6610bc9eb8d11036e0bf4a6d8105296a0b1c15d8f8d231234548a18dbf1efa450410c869d1cde1c8401b953b2b7a1e8c38e5141a9e2) (ReplayFast.packedGroup 6 0x21228fcd4f10696401c42187191b36515ca4b91f89a8749c4422547da9e236cc8034e87a9e20d2c803811d26ce3a1ca3e51d7a2864d9c421878f1b0e475a9d1c84d0f9e36cc9d1547da9e21e84a78884328fa350c3d38e7ca8fb450c9b38dbf0c2a51f44245457a6ce04741a79457109e4c343288d9b04220a1412882809a7734ec8505495a6ce5254a2b9271109d52561a79495108e210c3858f091e5a1c6438587e90fde04749b3881910860d3c6a994df0ae215cca5c93b29aa746a4aba93e5258e211c8f08d530ffe19443e887a1218645948ee945f256e490c3008d851d153cb64279575235147763e8884709ea48648ee8f2c9f7f485c6a455dd8fa24e4c7ec552990a215a440d869920854a860848cc3198e0d349505331a75e4cc275fcebf254a567275fc5690bae142475f952900ae4d2c42355298a12206c2b48ccd0bae54a440d95dd0d6214242b48fbf027e04ac6ef905b2872211a75fd3af1d7e3e8c4215529aa52409267cccf919ee04aa81cd03929e1535ea6b959ca07340e49d488452262570442393f9256144c689893a9249d40e64219387108d4ac62b485d722d5493e4228039055a211c92792b1207144c62b4844f2262455442353a9a752210c2ec856929f2388427f8846a75315a4a6b80571036333442385690bb2111c848929310363dbc6b193a902360464a16901b0d5e1ac48af8fbb286613648554fbb9f763704a398db8a157377c8555091a75e05948484ebf82ca3afa68ecb67200a358487a54d5a9aa34749ce52e180f24b828f7ce4b14d2405c8f75331a662211a85fcd03217d3afe9d78ebf108d4d5e92c909923864d5c6de54039a62500aabfd57f2a6d571e54e95c71cc9480e54e8e5d220a3a447cc8a69108e295c80b95732405473e149884b0192473c83692e2a223395c8cc8e2f153a4384a6b8a689ebf39142eb8ea699fb33f47af54d7a6ca535c4255571909e4d9c34688430e6634fe69f8d412a1d47469b391d12bb2213c73f87d110862114216957122224c8c8a18d831f4d4c869b38849104621148c28843085a47443a695711bfe450c9909346a76753c46a5884ca7d74d9c41188430fa24fac9d993bb2a8d353e9b38d4f1d014a6e9b388450eaa210c216882325363bfca7b91c721ca196c6e850079092211ca6d8842a143428442153918876210a814d367108a1d54814559dab3a4e4442554bba976401aacec8432b3a2122ab8d367108621142ed9190a3a34d9c4218845085a47427bccd411a7e4d9c4218f792ae1428669e90a09ed33da49b35029a6ce210c69f9028a99729a4a655007a00e476c71b500da00e38de71b900ca6bf30bc7b1935ea54b4d9442492a5108d403680694c8a0472b7481192ed1ae2212cab792f9294e48b45be8de9203e2742881c34b22054d969b28f9f069e0d44428884910364c5ca3c54039a5a500a871d0e3200a4ab2895c28b037a44aa7cfcf9f26ca2124a97885126ca021ca349431109d4c8e3a6842f26453e7e4238f9f20f6211c42693651092553442295a51d3d3e7e42687d70c8e13d47cf4e9f909a41ecaa6884526ca21442ac92711d3e213aa9cc1c92a714d9642393650fa23f643278e9d109147968f28e169ecb042c0848f6524d54b869708fd2ab570e54ad55583869a51bca32926aa6cb4d94ac188470fa2111c74c91730aba44a2ac1c84926ca560c42385d70aa61eeca9e914aab07560c42295331c1221441a692fb273d382642686470fae4d9489e8846aa672114a9993652b0621247049205108d382683d88490aa64bec428834d041638247b89135227e4a2a97dc03525f554ce422884d26ca1424a99907b26ca21242eb850922d23d74ac192fb2825532e4238a5729953cb66df91e11e59560e42793651092154c2eb884709e216cc40784c92b06452c9b987bb089e550c81d8ded27c6180499a8da723c148162eb8553229611349028d0aa6bf476c8038e3726bd54f6226953ca6cb4d944234e09824e38229b2d36524e939462a38e50a9d31004852505d819241729b2c85126ca0b14163834d05ca04749fa505d8056080482e5365a6ca53a4428834d2456413c4225365908e2124a74884f101e13243dd8fd520f64dcc9b2904509ea1a3426d93150fa23bbc303876f0f2a1e4c7428fdf1d121c847b683ed1ad153a6a7488510416514489a907b108e0d344249427021635548689511108a35bc7f585e328da387aa13d07b284e5144a74884710a20d341058849226a1f443dd84f509b6132484a9377273e37eca8892f52b7e35bc7f58e451f4a4c54ad493f11b324ed41d9939aa9d3211c428945120f653a408581091092213c3dd880f09924f9c98a951b22fe2114a329592a9d3213c428884926ef13243dd93e720f60d34a8d946f1089425684a937725f55146428834d2b32211c42484c9109e2134428834d20f655343ed84db108a01e49b284f528a24dcc3dd94e923423bbc7cb83ed0f2a1e4c74290112a3e0ecc94b8e9aa84f19044239427109e3fe43e2884910a20d34a1e91df234e082c16282c705ca53448798845242e451a8d3c7c523be2124a1e84db069a44d410591a729a2467c82b88451aaa42a484a8dfb1add43ce84a90f29d930e9c7644ff9909a41ec4248c2f1ff22dec8018ab110a2509c4278bb9069a2b7c5fa954d287a3d8c85a89e71e4a)) (q (ReplayFast.packedGroup 6 0x178c1fe90a49e671f647994e41823a2144a5f8e41208549ee677927a9c83206c4244e2da7d20b1c7165079909e0cc410590789cfb44bc9265591a1ce0474ae095912499478e0b2816124be478a7b6cde509e23cf269fcd3f109e211c7b686eb0f7639f2946c84f10861ccc34688470a8e3ea470385c1097e55149468e411e1e36ec8b083e31aca3db46ea8fdea9e73ea49d78e8329e640ca8c8d1912a6951fea3f94892afe48f2993ccc119924c9a82bd3b1088e3cf27c5c6470fae44f2ad1c8492b463e2c76d552f9c8a176497a51879c8a176c97a525fa762111c926517ba2f649ea677d079213233bc92f4e058ad21fea6e8cdd10406381291dd23b230e54bc4264d819b02415a8c3d187108a39cc423954d109139ce91d884726a6489a73fce450bb63a6a851c46108ca428a829d487109141c68a191e11b7e13448384d93908a12441ff8d92a477211c3dd923b2785492ea788105023a492c42151878432461a9f7c8471ed21eec9f753bf9a2e211c9df90531cfe12fc7398ed11b75461e8c3923b26ce3f84ac2811d29e2210c048834f21a64f5442394fd2b8e545c83a88bf1c8a212426d90490a8e355c82a8ee91ced4126ae394fd230e53c442388432a2e22fc82493671fc21a3493895710e6604747014ee9a2c212fc7745517ab8e53f48c394f126ce3f8434692712ae2210c399811d2a2e4fbc701d1431c05571e27a8846a9fb1eec4234e039c061ffca7e50d3908e461c91d8d9f89e21eec6cf5271a4e253c27f0d4f124e2213a8c3d187054a3f848695137a26e571aa1bd4372345373e6e78d96a477086491d550faa1e3b04a234d399a724fca91dd4f10696401c08e9367247621148c595e927b20aec19d90af1fb63d149c953d9a31657a491d884529e24d9c3d387a327b2366c8c595e91a463494a78834b200e349c8ce87a30f421e9c6ed923b108a4f5ca95884f023a4d9c42187331d76211c6c3912f260250ac4268dd11b7e1d2434286591f424a0c9d29018a7b346a415382f910924f64a3a8f5d19a5462e8d494f105d248ec42293d72a56213c1a59007023a4d9c421865105de462c95082bb058a1e8c9bc873323a25084a78865105d20bbc3d187a10f4e462c15d81ff108a213c9b38843275e3f444238d87225e3c044248e451046541c91187872b7a13643cd879722c6354482f93df2a1d508679e9421109210b4abe51d1a4764f5ca9594f10696401c08e91d129e248ec421952b109e1e843d393af1fa2213c9b388430e3255c4a938848a3a3474479e5223a6ce210c30d9223236237daaf4d5e924762114a95884f29e20d2c803811d26ce21248c28cdb26ce2124411923b108a57a48c28d9b23524ecc9eb94f10696401c08e865105764c849ee8d010fa24472990c28126420a6c9bf8f3c99b71e8493387d119b6566c7a28edb0c0257544234cdbabd2366c8d493b324762114a78834b0ca23c1cae194f106964f5c8d487d126ce21244119185200e047466d93dd2432447468052198ca20b3416792190f4e468c0ec8df8abd34ecc9eb94f1200e047432895e91a364ecc91d93d72a56213ca78834b200e047432882bb058a0b1c9bc929b0ca253c41a59007058a0b1c9bc93b302c64dfc9ee9214a5373cf40b0884902da4a6c9ee931f1099346e9c4832f1b3653c41a59007023a346c0b1937f27ba485268dc16102da346c8ce55e9a7664f5ca95884f29e20d2c80386512bd20b1416393791092537c0b1937f27ba4852af4d52b109e1ffc9d993d729e20d2c803811d2bd2213469b8d4f29e20d2c803811d27ae4ecc328951527ba366c79e828105324dfaaf4c6511a9657a4a8a8f7527ba0a6c6cd8280a7674f5ca95884f29e20d2c803811d10924ecca78834b200e047479f923b10864d9ca95884f0d221ffc39992c71a754ece9d994df224d4ecea78834b200e047479f54dfa9e20d2c803811d058a0b1c9bc8f471e7934ee4228847275e34ec68a523ba9e2401ca95884f27ae48ec08e94df0c8e4eca91dd23b108e13d4a9594f1200e55c48a187151086213c39993d7023a4d9c70c884f0696024439987ff254e4f94a7e949726d639f270ccd111c0548eea78834b200e4f5c08e88430f4e3a0e42391cd1f514f5ea95957129e2401c08293d70e2a54ac4278de526ce210c74194f10696401c0488847023a210c7d490751c8a21243e891bc9d073a0c3ff93e524753a0ea789007023a04240858e830e2a54ac4278e19108e4d9c42191431a22380aab8cd392ae14dae3cf8e1a9c07213c1a594fd2a1e3df493386151c064daa9ebc8432a56213ca7890070e66211442381051bca4d9c38c93e127ae2124a93c845108e102426d85e3210e364c6ab952723c23e4c8e0909b22861f643e588dd1ead54ae423952b29e2401c6a191a9050a54e26a1d4f1200e49c4a78834b200e350c16282c726f24d9c38c949b109a1c4415d811d1086211442495092a8e198476e549ba9e20d2c8038d43058a0b1ca4d4d438e2253c41a590071a8655d408e918d26ce210c38c8d9b28ae525c8c8925d1d0d356642284931ab24a526a1d4f1200e350ca78834b200e4d9c4268749023a46349d194b70f3247e4a78834b26ce401c4268749023a46340489495292e515a8fcd1f926ce2134a78834b0f9e401c08e918d28fa38a469b884328c63e6c8148d4d1da6) (ReplayFast.packedGroup 6 0x1e475b884f0662015c949820b10924e1c14992d69d6f3adcac153f99092212c2b485d727f245aa773c7d11092210c773944526ce136c40d93071092210c9c3884b2b163eca983c78d260e17948be5307a60e57727d9cdb3109d3b9e9b390070d4a210c7738849288a5774adc884310924e1c425811d2352562c4278fb31eca47346d993670d4a136c40d856f260e10d48178d210a5a3a0c9f74ee7908a1d3421787209a4321249b384db260e179442184350d4a15bc8178dc3270e212c08e95b9235206dcac5884f103634843c68ee725e646ac1cd91cd21263d9c3e195669a43136c97f87bb24d6473427a8d2126c63feaac5c849288a562c421936727325772ac5d58b2682212c6ec816510924f0c26d811d0ffe1a6440d95b91fea01e4a32958328de40d47af8f6d26de46a47b28dc7058a067c7d6816f02ee35d415695a3224e45fca4c94af23f603347ee4ff5ab16212c9e187ff2506212426d9445103621142f18ff51cee57343d28ec8ab9b57349214ff5909221142f1816509b6564408e87ff0d32206c6ba8ff522c2481c2cb8d790c0255a48454ff5909221142f1816509b604743ff881b1fea45846ba83fd1af2165c6be9569205a3e541d694b0a683212c0b2811d2b720874105821f2b06489c93593411e794dbeadc958b109604740b28f6d10923d7c9e184db10361f449b74e778ffe4a0c8f08e77109251147a29325075a450c74b8dbaab17562c4245281908e44bc940884ca357042c084926b1ee246aa978ce6925e1524e95e9492a29f1d346ef914f0ede1e643c987952aa6479499d5591a54a56729e1d3c32b22191c4265591908e5644762936702ca4f0c328811d2b72394403c8f6d0c8e4b547ae94371091394642295912786193c3268e511dc6176c79b4e51a7861e9c3d188452b223b149b381651b6656e408e8e51278619343d387a30c9e2114ac88ec526ce05946d995b90f761ffc08e86992682489c7d6917f256e1df47998f2f0f261e543fd95871d0a4c72728ce7f1d363cf47288e1b0212042c79992bf108a3d5426d8848ab233b149b395c12b2221126decdc90a8e36f47038ddf26214cee422874d26753b169e18849278e3b129e1c8470f764f0aac8c7ff2476047415d86992b72535c08282f72a824d9c19f816524be3764ac8884d290606dc6a581a729aa47d497a94eb05d221248ce9211278e3cec196933d274248d47bb827500a633a4a0a5541a47650bc9b6954110913cbe26d8848a57f213c34c959322fe1ffc95f879522863cbc8e24e1bab72059408e884726823db44228e451ca2213c70d93591efa0c4ca2a8ee12b7239144238845109e059408e93411eda45bc9668f3d0216386c9ac8cc9062643246ee804d036e394417a9221248a212426d81a70a6a3c5c6fc82012899488642395b9108a213c9a0811d02ca1eec7228f6d1b8648847138535075a46dc76d88489dc34a0c6df88491dc2136ca248ee71db636646c054558a8613147aa87bb28a94d664238845109e4d0408e81652b724b3479e810b1c3645bc7b6821f02ca04749b2804d252633244228e4521920cac9ac88491cd2136c129824f27064cdc29a4e1b809a56e40b2811d1eda3914728936506221ffc9b08e1b250636fc8298849103645828b7c84722de21329a0d23b109e1a6442293b1268256e40a5811d259a3f649fa88471b8a5754aee5341a6822132aeacf4510893f6642288470fa23f64423808300fe1eec42787ff1996564c8bf8f452ba94b3642492cd109e0cc40a3814d1d7e44a49b2829300ae411c423938726ae4264a5651299092210c9c38846a59b1a6470288489e6f1f4428484470f764c9479b92cd2251489e75392f502123dca823c21d208d4a068b78846a7ab418c42393d5250248ec91385691edd4a06940884b20c64f54a9f93db1036390434c884f265e52fc6668e7aa503418c9ea881b2502211c2b485d92a523dbc8219091109e021c38a86af0d620a1c02b91b522be47aca229418a7ab418c42293d50ad2211c9409563039e0734a0885d722d5558e831884500f60a949ea95630696351c7a3884eaac721149ea8569108e4a0403d82a5103654a4821884f0d5e1ac46a3915f0bae558a831c851244e4d4c4235281a50252fc9d89063109a54e438c8d9f108d54e642593db051654e2831c84925021c5c38c906310a248ec425844f268e3874143821129fe45ea70ed06310a248ec4258849089e4a049a39139109d418e1459063250221242ac80570ad252fc9ed884b1c3a0d4491d816510361c5c8958845088a49bc7d795cf28ee40fc7be934919f641ca831c849250215a4425923b0e2e573c4274fab909e1bac7d55281a502418c428881b109149be9d88447085e212c0b2926ea4134ec4223842f24b2212a831d23b1096111cad28844a663059499851c3908e405c5348a572aca2b7c223843b108a279c4e8920b1c8d5596423901714ae396475e8a6923de38344f3956521c14a069408447108a1c5cad29042a503212c91d87172085401e91d90069c0b1ffc40d8e049cf7212408d8119109e015c0828165052639ec94091c31ee644948319259005221147ae9209085e02b424c9294a213279c88453eb908a178c9f54fdfa10a520e42682fd290535ee7be8331223235eca4e4dd5909e39ac75b4d65a02e211a8b0c84909b6)))) (q (q (ReplayFast.packedGroup 6 0x37f6331866b1bf9400e332866d1bf935167488d451c954fde6999438a813175c93a912f09b650227f6c4471fd94766ac88a9d10962b7cae091eeaabf557c8ec884ea0f3091483c4e5794ae395c42390e127ee400ca4490171c5d4fde54e93f6a00f401c93a528995622a749448e5a9c9339246178f632302444c8064f8f909210247c78edea00f2124803834b1f8a086491d884b20c6569470294bf21023fac9455063837a401c145834b043248ec4259063109a570c94080851d523812ad2d5a5069648ec4258cc3198a423c7c84edf8bb6212476f8d31268d47be8f788469cb727944228e5b2afe5572ac9d1391e693ace05e8eb2999333246628ccb2b260b140dd8ccb198a33246ec8d051a0e46a417e9389023a44d44255389908e44bc4258165069a57049de81052712212485d88452a2a4bd4196952f0812415c0f081e303a6077c68f92391ffa0a740fc4f49909204747548029109e015c14994bf1e92508c8344f49a75e3d244234ee586623b928f3d55921f53e1628485d70a79399e9e692571cce3e148f350c7a97e04748634f219e42475476b4fd782ee0d1c19d8fd6a6eb032406c8e62a13b015c14980aca57b4af48d44d959b2a212a844ca6921113c965dc884f1e4a3b5a9fbca571cae43849fb5275a4ea211a7f6c4ff1fda1d3484e856526e93fc62848ff09b3b29a46b28d9ca613175c98491bd2a0636faaabc5092aad4406aa58d6522014ba615684db1f624bda8bccd2d22f24ba48dc5023908a279c9058f4ca5e321340db92f09edf4d1c7b74d19a00e210c3998d18a0c7418c80355e5abca408aa69c84f29a64efa970c16525c1333e66a8cce9bab33146658dd49a6334c469692b2abcf0d1c18395e6a64f331c993884aa6cb05949b29012a3271ce48c9527ba4f6210aa79cd1729e54a969528cf0ab730aecadc8f229e6b13c479a4e2582ca3892913d2271095560eac1884aaa1b212cadc950caa0740eca81559dab3a56c2847d08f200d4cfe326913c9a7334f469c54c1810e5302af8d5b92be135ceadc8d72a77b04749de5577ab7255da8b8c7b722e13edeace8fb6ab4b56948035599ab7256627f7d5b91fdd4e2608e95b92711438e871933ea7d34d949f4516190964d9454e94e4a26f2a7489b5487a90e45828f7ca5723dd4d969b2959ca54b4a94ace4e05ab722144702834b22060b14163908ea20721447029103108e2114428923b10960d2c8578feb09b638048aa9438a0c756e483154bbab7252ea9afd5b926bd4036adc900ca5bb56e496e50fdab7243f2856d5b921593dfeadc8f7e9d4b56e475254ddab7253727e2d5b91f895386adc94e0a10356e48404f19ab723c626d7d5b91b5d3bceadc8ef2a99f56e4a674f3fab723cfaa0dd5b928354ef6adc93bca71756e49c55329ab724ca2942d5b925093c1eadc8f069ce356e473850b1ab7242c281bd5b9206d381642688512476212c9a98846a26b44bc4235401a55a3374424940116f956e6adc94f0a4f7213c02b927aab7356e489a884f10921a647025135a26a211442495b90ad24e44aa0958b06622124adc805729ae213481c820b1fbd4e464219367200e4e44aa893d30d4a1d34731872108ba3c4aa6bd58b29ae015caa08331226a211442495b90bb215a487890910526082c93e93d50d621abc4238d6322d646d4949949319dd4f56ac58849226a56e49ea9287108943c689a8845088e56e2aa0c7ff0d322124adc856910361feaadcd135108a562ca6b8849103656e4425923b023a0414aa09367249a020c03f8f7121e24fa46ef8d6b0d3250bc3a8884d05fa06dc17387ff05da1fec9a293c7217135aeaa0936721e20a4cac594d7226a2114425811d2a824d9cadc90f1020a212442387bb02ca404cab4805727d254bc40d907924fa35ac74a917f0fd237246d1914307fa165c85350f1909e1a64424881b108e1ffc87887fb0ade5772a17c6992b72562c425811d2a824d9c89a88452476497c424881b0e364f1c3ff87faaa8344d4422884b2a82213c6d9958b109644d4422923b285e1d34424811d2b72211c3dd90f12496497c7a2931aa49744d4422884b247650bc3a686a510921024ac5881b2b72210c925930f1b5a4c6c9e387a30f4e40bc75c91d708c6356289ac847226a562c8d488492b72472499995c128ca44942b4912f1b72213c83f83310416015c8e79084a39346a40db9135055a562c01c88492b72210c9b390072392210c4239387109147268e482c721ee4ce410591271df944d642395b92b1646a4162821d05fa071c1568039033e07e4893912f109e46a41629134a24f0bf4425811d020a579c89391bb278133fe67f82d0ab17211c424958b109e3b9c10593f9023a4d940b2833100ae4a4c75b88452a9a21349b092bd270e0a4c96b53619092562c42793f91b663adc422954d109a3b9c9b281650662015c08e929326c24fa410595b92946020c03f8f71224e0cac19e94451bb20a4c8238ceb25a2531c0db922704ca340c91c54a39092562c42793f91b663adc42285e31dce4d949f48ddf02ca0cc402b811d26c2206cadc8f6d264a528c6d984db0662015c9b2811d26c2165c3e892f2a947212440d9161294641c2a22cf451bbe2124a22881b0f8a485c7ad8eb11b7645342ff87691b461fa43ba95a09d6f562c42793f91dce4d9408e81650416) (q (ReplayFast.packedGroup 6 0xd3408e941b200e4d9c76c884f2b4e212ca78834d2ab6210c7e095450e72211c3e2919326b64f84a3383e30e961d0c2e08d3f1e1e52f442e4e459bea569c4258ff329e20d344238843073e1f1408e93671c8a12fc7618ecd276240ca722d5a710963fcca78834d26ce3f044238843073e1ce43e2811d2a8a391415d8f711b86466c7df8d491eb653cc422915b239a3c0c6bb8f3124a139167f993672b4e212ca4ed4f1069a556c4218fc12a8a0474acc949ca067211c1cf8ec31c2a4ebc8e69033108a39143a691909beb3fcc4238843073e150c2628df4a93b213c8039589293a446436e83e32bbd3fcead3884b1fe60d3493a4ff3a4ea3fcc42786090e5e4d9c34695a710960474922804d24663dc4ac452459fe64914ad3884b109e1cbc9b3868d0c825302922d5a71096047442387c502ca3fcc4278609248a212426d95a71d3639144258165108e04747b6924d1fe6213c6d29329109e1cbc9b3868d108e3df46bd8fab23c21f4429e5245ab2249140984da5a6ce212441184db1f821cbc34688470f8a569c425811d2b220aec7b88da51b8641c46ef84bf025a36ec7ad8f7d1af63bd46b395aaa0e34d9c424882309b6211c3e291e920e2414ca744ff3ab4e212c08e8ff324ea52a49269568a95349d403f8f712b313fcead3884b069a49d27c1c8450e9a3e0a820d0c710894b2e27894bf023a4b2c42485d720824ebc2db8ff2a89f201ca274cf3a4ea1e84679534fa2ce4d3a9a8cadd14ae279c7258847202e564454e8e0d10924d44a54556990960594ac88ef32ad23b94acc833d1c5a0b1407492e1244e38fc85f52f9953a47bc97c94012abd4d9e9b38d351096059408e9275069a211c73782bb1b665384a6e8daf2652213c997821f2b06489c9358f7d065e46a44228e451e7a4fd40d382f50f7606dc94782e709ea439ca7582e9233a212499291a31dea3d746e592f09cdf34d44259275069a04749b38e6f058e0b1417293f49cdf49d480393671bb2211c69a884b069a39bc08e81652b324ca4427832d235206dc94188452b06519415680792b8251bc97d88491996067c7178ea71eda3d7c26d833d02de400c91b82e320994a0e93a8d3510960d34acc884f235206dc802811d26520cb47be93671bb2211c27a87bb25063c748f982fd020a579ca8a923125e947ce4278bb7109230fc7b18d35185e401c5fa884723e64d9c8d487bb09ea3c745be8d1d16ce2b7cac88a9d14ae39648828ebd1f3235c4a53956f1e423fdc8838d11179a34e47dc8f61236638e4a5d8f1f17aa4ab466e948915624662737d27523524d9c69a884b02ca4ec408e834d1e7a379408581091cde3cfc4238ea71c8a06dc6ec900505ca3c1ca868feb067a2124156816f246e136c3e887bb1f623c74757550d9a6a212c80393b1023a4d9c0b2834d1e7a04240858ab110925644a868bb7109e2a7485b91c322c22b7c6f28a571cb236747268f991ae24ee473794e11ec630fc4238a69185e35945e68bf5108a2794aa6842f299655cc5be89d11cb649dc8718f2121d22f547fb8e39220e52eca0e92a49a6b211c69a9275257a212426d92bb2b72213c89792f71e1a0ab499e88450f46401cac7915509e2175c29e8ef12b3615246f68fe3100e1e5495b92830c024c2297bd0071092175c95e927509b613c495d8d352b72213c897900325ee3d7493a912f2aad400e8018dfd0a694aee8039275257a06dc80284f1202e34d40d3884909b6175c6179367179a564454e8bf5257610ec223844f1efe274442289e72212213c5db8fcb24160ab4897910514d2388c7088f992b02151c2a58543226e41747b090ed22ea4834a048b67276e43e47fb913919a250d491695e5211246cc7e78e3917aa4b6478f93531cc24b7289cd2bd088e211442485d71a6a4aec7bf884f089a113c89c936709e20ab493a85d7036e136c0d3912f1c46152c82e959128ca0bd419f82bb25d23e0491a87791e6a371c300901d25964adc0768f7d19f950262278447108a4d9c27892750bae06dc0d3920d28ca113417a940925d251047c081d726f6371481d8f5b0f0a4532a04c4f1200e5024a2d520da2aa37b267eccfd05a13dfe95e8447108a0ab421d8d3524ea0bd40d3833f057621249b395910662015c1058f7f241a52fcaed933119f239d4a408cdf20d533e667c8cfea57b211c9a9884c9a6b46a493a93671a6a047495e834d27d256547cb936727d2519493a8d35069a04749fb8849108e455427885d725f63f547b8958928721eec8df8d2d2a063bd2acac84f00ae566497d95949fab4d9ca32834d023a4bec7b887bb2b123f527cbd3f71092211c8aa84db0bae3e5c27885130fa214f27cbcf97089a50e27cbc8490bae211c8aa84f10b5a159ca1c53e99092211c69a884527ee175c278932527d2213c22384db0f763e5c3e88f85267e500c2898fe69f2f455427884db0bae1f4499f94031f2e1e5c98452459efa49143b453e9a4ea0d349b3811d02ca5644ab493e921ba377ca438dab0f2e1eec3b64d359092211c8aa84f11a6a50e29fbc84726a64fda69acd2d1a6a11349a753f7908e49d4424915526ce4fdc93a9591108e44bc427820b26ce015c198884909e2175c22392df1ac64a4c7ef53f7908a57049fb5487a90e41c289cd00724ea44bc8aa91391a1a40ec8014e2f9cde4ef28bbd17720b9) (ReplayFast.packedGroup 6 0x43eca5495a716ce2df466e884d200a401cac88bf5108e295c80b90d91cc2542caaf8e391bce442c4f3884714ae569c80b959121b2398486a89e7108e295cad390172b22436473094a916ce2df466e884d200a542c93a81b713a2482c97f92d4a4170a4c02b9017241630fc7b187d1220e367c803959106624d9c80092752b4e21340db900516fa2d9c54e8bf51e3e0ab466788491562136c4118e671f99367ea98935ea1ab2edc86a936726da367c3279554a1ab401c5fa94a92b4e2d9c5be8cdd109a4014a8590d513a2482c93a9591153a212c1a68079156251bca1a82d905c6572c7249429279a53d401792f0a2172ee4885884f00ae37549658e3aa217442c42555559092555479a510ba00e2fd4a5495a716ce2df466e884d200a542c86a8079265230fca98910b26bd4b5642692d5006a397aa32d46522e24bec42394db109143ee87d8f24a5f7213493a834d25f63dc4997807926514cbeacc9275069a213497d932f109e1ccc4239275069a047403c81651eda4d9c6888cf32a1e3a6c7478848a2e345c403c932926ce5584424517190964d4c4234cf3908e13c42db90070876213c39993670d1a4904679917126063c44a2794d2a95352a442355cb909a06dcae554a9a9524d4480b902323b252a49b38a572b3a56b45588fb6ab3b2124a5490172046476493a88452b3a4d2c810559da952405c81191d914ae29a4558959ca3b3213ca5489e7108a49d4ac88a9d02ca570490591d900f2015c9b2829314d23a444248ab12332295ca658e472a96274456491cb24ae345c6e78e24a04749d480b94a9108a564481194a913ce211493a8a571562505ca5489e714ae392cac88a9d1562466493a884925d621349b387330d1a405c4228d9109e244bc68b8a6929965674aa58165291e00ac9ba9177213a428c69f541795be47647db502390862744ae08a6914ae408a975d4a913ce211493a93671a324bac8ec94172b2552a693a94a92b222a74223842f10962b7c421811d069a497cab254a9a4ea52a49248e571aca04741a68165222239f488894a92492395c52b884710922ac472c4e7d9092401cac89275108e4d9c8cb884d1cfa29a43a684091e0a27943468f6d14ae39fc92090450e42274439487311e9a55ec97290c09cb3396493a95c11d7a401cac88a9d233229a40b2834d023a3db473f9367210e4c947dc956b22014ca608e9275069a46a497d94651ee24ca419681b726ce5384a6e8d2905ea39c411e926b254254b49485111a492395c08e8e3a9caf212c56e9275200e5644ad392491bb252a49b38a9d10922ac44238a57202e395c4249367200e34ca72bc9d11cae4444534948928fe2b1c5649257279a3ef44f292c329663652961c13b109a06dc8978e69109e4b0c02b8293056a02d415090651f86425aa59d007297e159c2b294b31c77213c02b820b1c754926a54884910862ac493a9249139e393c423934b1091393eac88adf1c9e395c4f2902114d134ce4258d331fe24d742b2938ca22b4d9c68c884f0662210c93a8849230a558488a820b297e0aec81b54a9a6ce1d34a5483b51092178c96288431ef252ac3ed861b1046136c8f654a9a4ea4d9ca5490c7270a4d9c37194c4a953213493a81b726ce401c3a694a91982331c6719273108634e4920834d0112213cabb8d7305ba4fac42452c5a6ce21248cb90070e9a01e403a8077258a212c9b38849232e0ed48e9868d0d461a9c42791672a424d3c02b8293108e4b7c2b2935522f1474e93a900726ce2124425874d23a64b243248f6f108d4b16962932fa4ea4d9c997868d109e3aa4198938aab5b2b7c6c88adc9c7749d471d9366a4e701fc9394e3b909e38ec19882451d4949ce9b390070e9a4b1442454a9909a4d9c803874d295249cc03c92c5109149ce42694a91a72273c42180b9109a49cc93a81b726ce401c3a69591153a35940468a572b5a212470690e114d2496c9208e0f109e57c4a3a4d39a6ce401c3a692c5109152a6939959113ca52a442189cf2492393a962d35d0e3552a6a54927526ce1d349628d3923a54b16a54884b0bb62794939927526ce564454e92c51a8a2124a0f90871f7252245589198a58b2124427829300ae212c9b384db10464b1483c8ef29a734d7442454a9a4ea0d3404194a91a72279493a80831ee20d349b3811d24e6401c3a69591153a211c8f787bb1092332439090450bc63dcc39891592b12453a69cd367200e1d3442388490fa234e4390947509b641142f194910e621ca48ae54a9a952213aad3d5a71096211c3e28ff329e2330c286810b19c9330e4258cc5198604749fa834d24e953c67f995a71096211c3e2811d26ce401c42194f10e720e7c1a6810b1e86556ca4e84bf1d864734a6c549d9e86569c425949d26cd3d0e7f995a7109653c4085834d10863d0cad3900726ce212c7f98cc310863f0466091a91d463704aa293051e4e55227a1c847073e1f14ad3884b023a4d9c25f8f431d8640cc9d88eccaa9353c408588430e72552439082dd108a3c349558f4f03ba4bba7f9cff329e2391476c8ff329e2569c4258e45021237946fa834d1086211c3e2811d26ce564425f931323d238546a0957106624a14a0d8feb058a3dc4028813120a6364c4258109069a0474a7d8def1bba382c81a4e159c2a36fa76cc2e52b4e212ca7881091bca))) (q (q (ReplayFast.packedGroup 5 0x37648929274a4db210c936882309b642b4ab08d6d1c1e1f443c35125a24a3aa67548e3aaa6354c49af4dd99bb249d48d481b71a66510cacc94cf1b9a3a0c1718d732ae23744a208e0f1092211c4219007109e4f84ad995710f761f449b38823208a4a347fd4e8390925664a678dcd26ce37644218d33023a401cac89275069a510c7418f511b5e30fca5495a716ce2df466e8a9d14d24874a7289cf24c63e6487791a9200a43d466289e7240643acaac90fb108e295c9e68cd51aca1f447b18bf5104639549a5934315be435c73094ef2abe38e46f39107185e52ec78f8ab11f99566693a8d3326ce376468c884f2b320aeca425599a4ea0d34acc4d73869a042408582e51ae5533e699811d288637648d4884326ce533caec8d1103f639a46e58dd106623da441188489ed33da48a988472b223ea49d78dbc9a2337649b394cf2bb234cc93a834d1a220b7417194750c2a42c46df95992ae151d69b394751091374680394431bb21f444219367109e56cc6e88d3d108e1eec8f093e1251a403c3a584bf2a8a4902858cd33023a49d41a694431bb23a0c4214d11a4ea4d9c8d481b72882383ca3a8848a99f34cc93a834d057636bc084810b299d36be6ec8daf2ae2213c8d492751a66211c17a82bb023a0d34a2181b710864d9c7418d111ba23454a208f7d059e42c26d7cdd9235249d46998847023a0d346d78fd705ea0aec0db8fef1e324bfc10a8849059e49ac9a5944123764f02699c84b1bb2211c9a58848998b37644219367200e10bc6628d33109133166ec91a9198a49d466582c71bde0b7417290fd069a52fc0db9367109244547c794751d76383c7594ccba4ea332c427834d2b3143f6665884f066249d41a690fc999737644219367200e37c2662d275069a210c9b39007198a332c1628d731be2213a6ecd2751bb2519489e884b023a0d3403c884928de3a6c0b78177017a02ecac191a924ca49d40dd82f51b5e06849695265a6ce558493a82e324c9560e89e958324e944f689e9465088e38ec6ea812125b63d2289ed13d1fda01e49944feda8ca211c80393670d1a3fb442452c19092461441193470c324b047509142a97f4d9ca5f9184a27b51947c79366a8cb519456e811d1c76211c9b3946515be1f4489e936d0c9e5552a32d2752b2251949b288471ac249d49b48d6126a6211a9b4c84b069a01e4424936925694d96427833105264d9442780571baa211c9658e3aa6cb212c08e834d02ca01e49b2925928de49ec0848e6aa56b4d9c30d87db1046136c95a91ec9ac329a4a3295a716ce52a4ac88a9d29ca279c7488f991ae243ac6b093b7109a2df48028cdd2ab2) (ReplayFast.packedGroup 4 0x574473190670812208c8438dff268e3d7485286012bd652847658ea5293e3df43b552c1a9c24d9c6ec88450e9a1a3422388451092419c6ff92c0a9c3401c6ec884526ce53846f88842a9c3212c0b28dd924ea46a40db9367108a1d3442484db0812178ca708823214a455c93a884b185e401c5fa95a723524014ac88a9d1bb2279472e91051c222d9ca128e911f3243bc56f8d71276e52a48758165109239c45be8cdd23ce3fdc0db94e1187e3d8c883834d023a29a4422842f20ae27446f2956925122edc7e78e6125f24fec71c9530a2af507c8ab91432809538693a834d023a3764422936729c25374124821f1bae49ac82b940c9ce349d41a6811d1bb221149b391972ac2415c15d8109021639c2a12c8471bb221149b39007284a49d4a25912f1a32212c082834d023a0bf40db93671bb221143a68cc927024bd492f9187264e36e442481151ee241fca0f95eb24ce57b468a54259be2210a68cd275109604141a6811d26ce3764422874d1a320ed497a925f2849512e9b3884d1a3221246ec8845076a4d9c3a69275232e512c9d8884b023a0d3408291e29bb349d49b38dd9108e49b46b68d192b823e2c4254d6da4da211c6ec927526ce21346b6912f04aa09344259021011a02249de526d908e376493a9367109e0cc4105884924da)) (q (ReplayFast.packedGroup 2 0x5034a0f8f5d1f06401c6ec90411c753e0e4218f83297e208c8a18ea5067e09449d65209a00e213c6ec8845085e48247548842a22b49d4803884f109237644229367222a465cab08dd52412397a803cdd9108a401ca708f4b25820cfc8d4927505ea376442294e1088e176c0db93670e9a52fc424918509b6) (ReplayFast.packedGroup 1 0x849108e56bc6ec884524ea4d9c803884f0662082c42485e3222a21340db84db2412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a408000000000080000000000000000010008020000060100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a408000000000080000000000000000010008020000060100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a408000000000080000000000000000010008020000060100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 54, 77, 87, 100, 175, 219, 226, 229, 231, 235, 250] 0x40008a408000000000080000000000000000010008020000060100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
