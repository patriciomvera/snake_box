import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc8589310)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xda1341680d)) (.fork (leaf 0x13225c43817) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10ea1b)) (.fork (leaf 0x13224444885) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdf5b724c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x119882)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615428)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1f23d45a875)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd45a1340)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1021e430859)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1005f925e)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1a625c4a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xea5cd252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbbd70238)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x106a0b) (leaf 0x11f637270)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e23bc688b1)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf21a41c829)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xc217428821) (leaf 0xfadee25c)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x19a23445885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x128820)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xb65652c8)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x116e2626c)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1021e430841) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1422744c895)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x108e0a264)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2744c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xf05d93b0)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11e80c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x126e46274)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x10117b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xcbd90240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc21741081d)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf75e73cc)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1922a44c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1358ba)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1021fc3e861) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1021fc3c877)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x131832)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x64048)) (.fork (leaf 0x1a62cc49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d88a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x122e3e272)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc216428849)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xfcdf225c)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x13a2344280d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe75c738c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a2d2)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11ae2e26e)) (leaf 0x1c23746c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x12e23c44887) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xdcdb224a)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1822fc5e8bb)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e41a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x5209404805)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12c8a8)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc458123c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x129e4c276)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 5 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x19e23c2780f)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d82a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1922a444885) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110e1a268)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c33863)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1025fd260)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x5d03a)) (.fork (leaf 0x1a625c49883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbcd722e2)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x139842)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xf21dc1c837)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1c220430821) (leaf 0xfbdf025c)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe5dc4386)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb7567236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x118e2a26c)) (leaf 0x1c237c6e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23d474879)) (.fork (leaf 0x3105209411821441004) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19214424809) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3745e89d)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x109e0c416)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1aa2644a885) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf15db3b4)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x128e4a276)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1021f43d86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xcd593242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x620b414825)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xf8dea25a)) (leaf 0x1e234464891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x13623c45883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xb45612c0)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x114e2226a)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc30841) (leaf 0x143856))) (.fork (.fork (leaf 0xca13422805) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19231444885)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x106605262)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf3)) (.fork (leaf 0x16a2644a893) (leaf 0x153876))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12b826)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbfd7823a)) (leaf 0x1171ab)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x124e42274)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 4 (by decide))⟩,(bitC h 20 1 5 (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18220420821) (leaf 0x123816)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xfa1b42e84d)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x10e18d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1298a2)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11c808)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1388c0)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x18e29c47887) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12681c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4688c9)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12266)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x9a11406805)) (.fork (leaf 0x13225c49817) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc6585308)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13c8c8)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 6 3 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x120890)) (leaf 0x1e230458891))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e2644b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf5de4258)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x19226444885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb0d5a2b2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10fe18268)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd4da2342)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1021fc3085f)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1308b0)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4c018)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeb5cf252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xbc571238)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11fe38270)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x720dc1a833)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xfb5ef25c)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x19a2744688b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10c151) (leaf 0xe55c3250)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11b806)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x117e2826c)) (leaf 0x1151df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1f23dc6c879)) (.fork (leaf 0x14624c42883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10960b414)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13a2644a815) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf0dda3b2)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xc1d7c23c)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x13b8c6)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3c47786f)) (.fork (leaf 0x10317b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x121892)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10218420821)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xf85e925a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19226444809) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb3d60234)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x10616d) (leaf 0x113e2026a)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3c861) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13225444885)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x105603262)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x78070)) (.fork (leaf 0x13a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xee5d5254)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbed7623a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13a844)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xd2d9e244)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x19a32c2684b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe7dc838e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c2d6)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x11be3026e)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x12e23c43883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdd5b324a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a2334648c5)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1338b6)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11221404805)) (.fork (leaf 0x13225c49887) (leaf 0x158900))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf3de0258)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12a64d498)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcad8e240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a2540e815)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf6de625a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x15226448889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe0dba24c)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb2d5e2ba)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x111e1c268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1181f5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd65a5246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf21d434865)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1035ff260)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x43)) (.fork (leaf 0x1a626c49883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xecdd2254)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbdd742e6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x121e3c272)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xa213424845)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xfc5f125c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3ec778df)) (.fork (leaf 0x15a27446885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe6dc6250)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1378be)) (leaf 0x1c237c6c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23a46c879)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x14585a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdc5b124a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4588ad)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10a60d418)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2a04c02803)) (.fork (leaf 0x16a2744a885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf1ddc3b6)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc3d8023c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12964b276)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1e23bc748d1)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xce595242)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x720dc14827)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf95eb3d4)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x19626c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc214424811) (leaf 0xe3dc024e)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb55632c4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x115623444)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1021f43c841) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd9dac248)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b23244c889)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x107607262)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x7f07e)) (.fork (leaf 0x16a2744a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xefdd8256)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc0d7a2f2)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x125e44274)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xd3da0246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ae34c2b853)) (leaf 0x10d19b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xff5f725e)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a22c44888f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe95cb252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbad6e238)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11e635270)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15226444887) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdedb624c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b46e8cd)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10de14266)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd212414809)) (.fork (leaf 0x16e2644b887) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc758730c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12c6514a0)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 10 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(bitC h 12 1 0 (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120810)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12223c0880f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf55e33c4)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15226444885) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdf5b736c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb0559232)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23643c859)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x130830)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x42004)) (.fork (leaf 0x1a626c4a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xeadce252)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbbd702de)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11f63746c)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 19 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 0 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x122814)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x15a2ac1682b)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1c220430859) (leaf 0xfadee3da)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2744688b) (leaf 0x14b866))) (.fork (.fork (leaf 0x104151) (leaf 0x1288a0)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb6d662ca)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x11762726c)) (leaf 0x3bc3806f8da1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23dc74879)) (.fork (leaf 0x11621441803) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdadae24a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c236450899)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10960b264)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1aa2744c895) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf0dda256)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11e88c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x13b846)) (leaf 0x1e23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 29 4 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fe3c4778af)) (.fork (leaf 0x102a03) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1422741081d)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf7de825a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x15226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12789e)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11a884)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x10216d) (leaf 0x11361f26a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021fc3e841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd75a7248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec3e87b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1318b2)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x6604c)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xeddd4254)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe57523a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x12363f272)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 11 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd259d338)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf21a42c849)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3dc778df)) (.fork (leaf 0x19a2b446885) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe7dc8250)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b2d4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11b62f26e)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x14e23c44887) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3ec5e8bb)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x133836)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x9211404805)) (.fork (leaf 0x1aa2d44a885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xf35df258)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x129e4c496)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xca58d240)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1a624c29813)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12d8aa)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x19222442809) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb255d2b8)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11161b268)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd5da4346)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d638c35863)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe260)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x60040)) (.fork (leaf 0x1a62cc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xec5d1254)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbd5732e4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12163b272)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10613f) (leaf 0xd159b244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xfe1dc1f837)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xfbdf03de)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x19a2744888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe65c5250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb7d68236)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13783e)) (leaf 0x1c237c6e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23d46c879)) (.fork (leaf 0x3105209411021441004) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdbdb035e)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4588a9)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x10a60d264)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1201c02803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc357f2fc)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a492)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1fa2043e87b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xcdd94242)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x720d414825)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf8dea3d2)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x15626c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe35bf24e)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xb4d622c2)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11562326a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021f43c861) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd95ab248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x19a31446885)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x106e06262)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x7e07c)) (.fork (leaf 0x13a25449885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12b8a6)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc057923a)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x125643274)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 4 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3e47a875)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x140850))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1aa34c2a853)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf625e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe8dca252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11c888)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x11de34270)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13222443885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xde5b524c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1e23b4688cd)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10d613266)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11e21c07807)) (.fork (leaf 0x16e27c4c897) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e13c0)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc6d8630a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12c651278)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 6 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc958b240)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ae2644b817) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf5de43c6)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x13222442809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb836e)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb155b2b4)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3344)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca38c32863)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xda19431845) (leaf 0x101dfc260)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5b036)) (.fork (leaf 0x1a626c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12a824)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xbc5712e0)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x11fe3846e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 31 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd0599244)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xf21d41c835)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1c218428821) (leaf 0xfb5ef3dc)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x13a24446885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe5dc4250)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x11b886)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11862926c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4748d9)) (.fork (leaf 0x3105209411822042804) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xdb5af35c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1822f45089d)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd219424829) (leaf 0x109e0c264)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2644a885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc257d23c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x128649276)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(prev h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1e23bc6786f)) (.fork (leaf 0x104a07) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xccd92242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c628c31823)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf85e93d0)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x13623c4688b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11462126a)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3c841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x15229444885)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x105e04262)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x73)) (.fork (leaf 0x13225449885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xeedd63aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbf57723a)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13a8c4)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 4 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18210418821) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xc21742884d)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12f8ae)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x129822)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d2d8)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x11c63126e)) (leaf 0x1c234450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x14e25c47887) (leaf 0x14685c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdd5b3364)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c2364688c9)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10c611266)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3a05406805)) (.fork (leaf 0x16e2644b893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xf3de03be)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc5d84306)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13c848)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1e23bc7386f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xcb58f240)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13a26c0e81b)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf75e725a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x19226448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe0dba372)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xb355f2bc)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13583a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1021fc3e879) (leaf 0x142854))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1021f43c875)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x103e00260)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc3)) (.fork (leaf 0x1a62cc4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd23a2)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d80a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x12263d272)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xd1d9c336)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19231c24847)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xfc5f13e0)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x19a27446885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe75c7250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb85692d0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11a62d26e)) (leaf 0x1c237c68861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1458da))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdc5b1360)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc5f8b7)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x10ae0e264)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x10a20c02803)) (.fork (leaf 0x1aa2744a885) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf25dd3b8)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc3d802fe)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12964b494)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x15229c14827)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x12e8ac)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13a23445885) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xe45c124e)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xb5d642c6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13683c)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1021f430841) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12581a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3344e88d)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1328b4)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a2644a885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xc157b2f4)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x126645274)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b634c2d853)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xffdf825e)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x340580a012223044010) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe9dcc252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xbb56f238)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x11ee36270)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x19226444887) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdedb636a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x119802)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ae2644b887) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf4de23c2)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc7d8830e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12ce52278)) (leaf 0x1fa3c47686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2e74f8e8b13d13a7e4f089e31d3712c403088c29d333a5474c8ac49d2b2adc7368ab89d333a6474b8e9315662a8c5288e9514b629245258a3b145a289428688c49d2b3a3474c8e8b1d1e34647498e891566294455a8a9d1d3a2a245388e9513d227ec74d8a0b143628ba74ecaa31542244c53c4e9b9d163a3c68c8e89154629c45398a6114b2291c74a89e913f6282c50d8a2b0a7e289274aca61154615044f14e999d1a3a6454f4e8d952239945494e999d323a4c74b8a8d151e29e47468a2d149634545388e9194be243c5304d1594a2296a746ca79144624345124e979d263a5c5194e939d263a2450e4e939d2634645064e939d1e3a4c4fe4e999d163a62747ce8b1d1e27aa745ce8b1cc2275a745ce8b1cbe3a1c4e089c3137226ec4d58997132223d44c94e999d323a3c7498e971d12346453b8a5114b629d453089eb13fa283450e8a33149628b45178a251436282c4fd89e90a8a278a74bce971d12287a74bce971a32283a74bce931d2e27fa749ce8f1d2627ba747ce8f1cc22762747ce8b1d1e271a745ce5f1d1626b272fc9a51cbe269a74cce9914a2297274cce991d263a5c7448d191cc23a2c5268a4f147228ec74689d913de27fc5078a1f146228cc5128a1d141a27f44f589d71a2a26b44e089bb0a1e231268ac9a51a2a269a746ce8f1d1627144e389bb135a36bc4d34e999d323a2468c8e971d2639847478e8b1d0e28d451b8a23143e283c4ff89ed13de27844ec89c5138e26e44d780191322265a749ce611d26276a730c9cf1cc2274274cce891d322882744ca131cd6285274ccd191d32284268cca031cc6281274cce971d32280274bce971d2627c44f989e113b6273c68c89d09d333a6474b89f49d333a6474489de9d333a6474689cc9d333a6474889b69d333a6474a89a29d333414681898e9d2f3a2474989dc9d133a3474489ca9d1b3a4474689b49d233a5474889a09d2b340c680898c9d273a2474789c89d133a3474489b29d1b3a44746899e9d23340467f898a9d1f3a2474589b09d133a34744899c9d1b33fc67e89889d173a24743899a9d1333f467d89869d0f33ec67c89849d0b334446b8cce9cf739ec5e94e839cf62f42740ce7b179d39fe73d8bcc9cfb2f2c73dc8cd179139e6004894b001539de0048949001539d60048947001539ce002893f000d39c6002893d000d39be002893b000d39b60048917001539ae002890b000d39a600089090005399e00089070005399600089050005398e00089030005398600088ff0005397e00088fb0005397646c88cf11d1396e46b88cd11cd396646788d911c9395e46688d711c539563f7800a9ca71fb40054e518fd6002a727c7e9001539363f3800a9c971f340054e498f96002a723c7c9001539163e2800a9c871f0c0054e418f82002a71fc7bf001538f600587bd001138ee00587bb001138e63ba80069c6f1dcc0034e358ee2001a719c76f000d38c63b680069c5f1dac0034e2d8ed2001a715c767000d38a63b280069c4f1d8c0034e258e8a001a711c743000d38863a080069c3f1cfc0034e1d8e7a001a70dc73b000d386639c80069c2f1cdc0034e158e66001a709c731000d384639780069c1f1cb40034e0d8e56001a705c729000d382600387270009381e00387250009381600387230009380e003872100093806003871f000937fe003871d000937f638380029bf71c140014df98e06000a6fbc5f1000537d62f780029be717b40014df18bd6000a6f7c583001537b62c0800a9bd715fc0054de98afa002a6f3c57b001537962bc800a9bc715dc0054de18aea002a6efc563000537762b080029bb7157c0014dd98aba000a6ebc55b0005375626880069ba7133c0034dd1899a001a6e7c4cb000d373626480069b97131c0034dc9898a001a6e3c4c3000d371626080069b8712f40014dc18976000a6dfc49d000536f624d80029b7712640014db9892e000a6dbc479000536d623b80029b6711d40014db188e6000a6d7c471000536b61be80089b570dec0044da986f200226d3c377001136961ba80089b470dcc0044da186e200226cfc36f001136761b680089b370d6c0044d9986b200226cbc357001136561aa80089b270d4c0044d9186a200226c7c34f001136361a680089b170d240044d89868e00226c3c345001136161a180089b070d040044d8180120cfc0054d7f80120cf40054d7d80120cec0054d7b80120ce40054d7980120cdc0054d7785ba00126bac2db000935ce16c80049ae30b5c0024d6f858200126b6c2bf000935ae15e80049ad30aec0024d67857200126b2c2b70009358e15a80049ac30acc0024d5f855e00126aec2ad0009356e00282ab000d356600282a9000d355e00282a7000d355614980009aa70a440004d51851e00026a7c28d000135360b980009a9705c40004d4982de00026a3c16d0001351607180089a8703840044d4181be002269fc0dd001134f606d80089a7703640044d3981ae002269bc0d5001134d606180009a6703040004d31817e0002697c0bd000134b603a80049a5701cc0024d2980e20012693c06f0009349603680049a4701ac0024d2180ce000268fc0650001347602780009a3701340004d198096000268bc0490001345601980009a2700c40004d11805e0002687c02d0001343601580009a1700a40004d09804e) (q (ReplayFast.packedGroup 6 0x46c46f50298cae409e33f86b0a04b230c237895908d1408e1df885d118d4086418896d1051407e14288d2a03b366c72d501b905e25e44155019918a12443af8516a0030e341c59001104d405e80b840911b9405e43b887f11b61004464501591b61fc445250138a422312808cfe31f963c5a806c307065a4034807c71511a5403614d832ca0170744463500987da25341f45007918e349469181d0a00b08144644f519ea2236a753c0f51d4d400e2ff860701ea057a800c71111a53ffe33685ff0d6d3ff646e88510d0e22f27fdc2f508553fe6069856704753fde46982991feb092c1424ff391ba08541da8f0c9fe3057c0b48d3b1b46396a7f7c8dd10ea19fc45e4fed84d623427f5c55312be155a7f4c45d04753f9e10782449fcb0e2c2174fe39016201c72e4fe1839e231a7efc5250a5e23827eec20f04813cf62ce8f3c9fb7128c25488e09fb3236c1d084309faf232c7eac5ff0d553f4e46d83a108653f4646184af1f9f1af42334fcd886624e42184fcb901e202472e4fc991b60b841fb845108613f1e0e688c69f87230c47c8fc29f8b10d446d4fc38042230a7b0c7911ec13ee67dc8c5c9f6f3edc6534fc19f72317a7dfcfb918c13ef67db8ca89f7714d42a84fb998b239c462d4fb7994639dc6524fb5918e08540e64fb391b60ffc2184fa7918e08547d34fb191b60b842188d7506613ebe18082e106613db67b68c709f5b3db46394fab9eda31d27d4cc810626320a7d3c3b503993e960be860302753e8e41c883b03593e860bc813a9f3f39d41a54f9d8cfe1aca7cdc8d50e1e1fec7ccc603104d3e5e32888c89f2b13742788e589f2707544634f918f2a1e4c46d82fd11a53e3e1d081ac9f1b09c44684f8b8782066a7c4c537014223227c3c3a111b53e1646585670d553e0e41c88411f0310ac46d4f7f84de23427bec6870d653dee21888da9ef310b446d4ec39192231c30c8ec29eef159c33886aa9eeb053c1c181609ee739d41c4834a9ee305a40fb81b69edf076c0c081b69edb31b47398c6e9e2b174c78a4f6b86c60d2a7b4c21504893d9e6ce8da702cd3d966cf8dab02cd36962218da5088d3d8e0c081b89ec3201444f4f5f8efa1e3472c4f5d81d6043c09d4dfd906e1e2c39a4df391ba22f445d8df31bfa23827adce250a06388446382151eb322ec46e4f5780b6230a7a8c39f08553d2e73a87f71e9538c646e88b71c6222f27a6c20f041608442308f4d1ea21f5446a4f559b2a396a7a8c8dd1072231c428886f1ea2033406988c509c219d47a088730efe22ec71985529ea323744638851107221bc4a188c50eb63d0433a8f509ea712bc37c4f5191ba21cc7a888bb0f3e0cb27a8c8dd10e622ec3cf8e27066222a449b880311a53d3e14f88d50fea209a7a5c6cd0f8d3d36108820b041e05e47a64f49905223527a6c8c711ba3d344398f491e96397441c88511e9e21bc3e788d49e9f237446388511e8223127a5c1e911ba20e446388511e16182c7a186410c7e37847a58f4f027204cc47888c30cea18c427388c49e9f0dac1b4886f11a238743a88e589e9b3d2446e8839118e214445e8f4d1cba3c2c3058f430c8237847a7836b06d221bc468875f11893d3e0f48139026623c4461867509da18c27a6c80b11a93d2e27b88c49e932374463885110e222f440388d49e8f388472c4f458f2e39627a1c8c70c16169c3204f41918e1d543a58f3f9cb2183427b863e9e7b168c72e4f3b91ba229c3d488ba9e7321cc45d4f378416088c75e4f358b92173c72e4f3388da230a798c8d50fc61c5c4134f2f85de12d44694f2d91b620e44524f2b87420ea4794c8a511b53c9e083815e9e4b0fec43f88dc9e47059c790c147029e396a78fc12306be04e278ec0a903e205a278dc06311a53c6646284f709b2147278bc44911b93c562ea814b1cba39dc72d4f13859a0b1c72b4f11918a00ec02188c31e1f139c28b4f0d888e2372785c8c70b3a182c3204f0991963afc3554f07819a033c782c6ab11953c0e13988d09e0333dc6834ea19d4230e277fcea1186d3bf67508c349df73a846194d159a2a2d0277ccd15167d3bde68a8b3c9deb345459d4ef39a2a2ce274cce9915ad3a5674a8ac29de33a545604eef9d2a2afa776ce9515793bae74a8aba9d1b3a3454e4ee99d1a2a6a773ce8d15313b967468a969dc73a3454a4e979d2e2a2a770ce9715113a4e7498a6e9dbf3a4c5364e8f9d1e291276ece8f14853a967528a289db73a945134e899d12286276cce89142d346668c8a089daf34645034e8b9d1627e274fce9f13cd3b5674f89e49cc339844ea4ed39cc2274a72fce5f13553b4672f89a89d0f3a1c4cc4ecf9d0e265a766ccf913053b2e46c884a9d93236430d4ec791ae103a762c8d708193b0e46b81989d83230c00e88eb003d3afe2b988c49d7b1acc4654ebb804a230a75cc1d3118d3ade462849109c2145a75ac70b102220c2759cea300fa145c24288c29ac30cac6b0832e9d632344125829904d53abe46a87111002209a756c6651d5721d44504ea98ffa1ffc0798ea782f2057a750cc2f1cd230c268acb351cce2cda74bce9314e63a5c68a4e939d1e3a4c7504e979d263a5c5254e8f9d4a3a3c5154e939d1e3a4c5174ea594462894751c4e511893a865238a5114b13a3e7478e8914353a3e7478d1914153a3e7458e8f13f5) (ReplayFast.packedGroup 6 0x166c2c68e5ca2c71d844624f998fbe3e628adc82711a9453e462914f22b6219c707889503c6458c16988d5083610943a5912f01a645947fc512f883e20e486d8897112a226446a841b0846109489780cd06560a7c413817d047617fc0798fa3016e057a86dcea309be44d40d6512f8846107c212854f0aa63a6c897913d119203cc0da81f902c1456e0f1916305a6453c46a841b0846254c212915b22ae234c14c832b21b6033446287550e9645bc464913d227205e407988c309be45ca8b7c4250836254c46a915711a60a6419580cd21b6108c20f83fd22de45c4463515f9d46457a8b8c8c511aa455c8b88043227203cc46184831d0e3e841b3904ca2e3455c469817901e63d8c751917111521dfc74e91738aae3a6c897815ea2e3226c8b8516f884a106c4a988d522ae234c14c88c50656436c21191391186137c8b7852120e61dfc4549171a2c23aa28b7c3691d0d45b63bf9072a2d7120c461515b83c6106c20f86750ce219948ad88c8a2d3123423e88e0a2cf214446e516582fa0cac14f8826a2af1e448ab5163a29e1d6c46251619d36018c2a7515f8c56042c0d6515d87720fca8adc17901e609040f781b49ba7374c72c515983ae082c12051578ff622a28aac20b04222374463915390a222ea6f3cde71cb945463fd88d2a29f106c20f82d52255453629a8f96a297209c8a4c7d91fc5451e46e83f9119145166e48f96a287372c6e78f96a28335040da513f80f2395a811c43911ba408c89688baa27b14ac29a8e58a277164c7a5513991a6017c7fb51378b2216147f15133831244ca89ac0ff118544ce07681b4a26311ac461512f9d3612b425a8ff7118544b610b8697118d44ae0f4836907cd44a61f3836b104d449e461801d11da008a743c483090e03cc7434ee181fe01ec7c74e979e622342767c4e320e53a7646285170a421d2c3aa8e9c9d0f05e40984e9d9b963962730cf3d0c813a7e82988dc9d1b294452b4e999d323a5674a8e8d1d1e3a947448d191d163a7c7308e5f137e26ec74e88c3007a26e274ece8d1d1e3a947448d191d163a7c7308e5f137e26ec462848713713a367468e9314a2295a746ce8d15623ba45578e9d1509397e72f8e871d9a26044bf8ecf132223bc4c94e8d9d1a3a5c76f8a6114be3b844878a78a24b2d0c0be8b44a247448c464912511962eb41088baaa247448c46e8bad0d262eaa892cbad208e2eaa891cbad207e2eaa890cc4f1cde314288fcc791f2231da88ecc9b1cea327288dccad06d632aa88cccb31cf232d288ad1151192446446d8ce51e4a338a88ccce319ca445488bc87d11914456672901719c5444e66983a919a9438e66c8cdb21c6444681188dca21f06cc48d81aea21b07640c081b2a2170bd417b9066a213135c72c50ed874643b2883c8d50fba20c2882cd771cad440e01188f7004144060ee8244a1ff048408b88dea1fb2f5435f8bd6a1f7413409950f987e224a41f350f78c7e231a87ad073118943ce46986bd09661bfa878ce571ad20fca877c4850a3543b644b842aa1d708f446550dd919219e486e50e99ce63962873ce231cb143963078195118d438e66c83b719b543866788cf2a1bf07841da83eea1bb18247cb50db81a615bc465507591b61e448334e4d918a394c726856b0ace41d486250d99c4e396286bc1e107760faa86ac2071191434e28d88c4a1a341cc46350c59196118486250cf8222043446f50bf88b6079c85f50cd81e60eb48268138a197044c0918e5aa01f0a6c807507582fa41d483450c9a0d225ac41850c7870e396a862c1e90475430e0d681b7075e061472b509188b64242860c0f302cd42fe1d083e6a17b23543ef9094a17713f4321509fa13e237285cc0ff00b605a285bca390a0a28ea85ace6b1cb142ce0b4890102cd42c604182b0a15f2b642d28adaa15b1684470508580c64212855c36b212942a646986fd12ea1bea853c2e305da395a852c30b20fd428e23388c2a1433a8c03e88c5118613f423d851aa13f2144849509d91ba408c849509b914e236a84cc26d11e63c0a84bce611d3d425641788d4a12722f446e509185a20caa6fec6cb1bf9423e0c081d9205d423607981d90369422e46f8037026d42265ea86cf17ad421e5f18be504be098446f508591a63a6c02d86ff0d7a230a80dd01b11a9420e0c081d9036d42066928e56a0ff0b14196507d865e0cac1659052a0f741d4834506da0da41926b2cd65201541e60c08208a0ef01e40409052a0eb0a7c46a901b11a141ce27b85031cb141c62038e56a0df3a6c0319064a0db234c4ad8700a0d7237445c896f117d41a641588d4a0cf228446d50658dfa234a831c8b911b9418628c88c4a07b1acc4b386aca08f411c81e505f87520e8482ec8a311b5416e469828711f20a2a82cc67f0d0e23240c088c6a0af020c03d9052a0ab18042ff8240a0a70c041838e56a0a319044634faf88a23eba827c0950132395a826c11d021e396a825c42f11b53afe4658ebf0d6141260c081b4a08f088c34088c8a08b234c7138e2f0e01410e28b8f11092a2342820c8cb0cd2159c358503f843a089c465903d8d12231a81dc6d10da63f7a81cc7490ea6396281bc7610ebe0fa281ac8cb019a08ea819c7fd113d40c616f830106693e2604e8f891cad40be07981b6a05b1a3c34388c7021e06447c9502b822a))) (q (q (ReplayFast.packedGroup 6 0x397c88950979cbe425a746ce5f1d193b5634c884c9a331e9c3d24ed9845a0a92744c3c1010d3b6e20b84149d4b220429e4e9388261042747ce8f1d2544967478a689dbb3b748925097a12e2992745ce8b14c944967458a6a9d1b3a2c7465115a22a33b2871ccc921c5463666390e2a30b46146605191a32233028c5d18b2319463e8c7918ca35b462c6444ea198363a828becc1b22f9468660c917ca33f2fd4603519397ea302273dce7b17c13efe7df8be0a33346648c94fada3323eb27d5cfab1f5945fe5ae8b6ea3032d745b84d15963a345288fcb1d223d3a6674c8b069dd33a645824edf9dbe3ba2749ce932301425e84b8a549d173a2c52a512399de33ca768c9931da13a164c98e84a23b447465f518da31a322a8d1d18d190d44868908c849d173a2c51f4e8f9d163a3a84bce8b212d44566709114a1c733348715185992a46128c8cc932309462e623918aa31f31148c54ea1985a3a828becc2b1d413bfe6148efe9f73309c77f4efd984a3bf27e0cc231df93bee6108efa9cf72f1c73d4fbf978a39ea741cbc31d053db65e08e829d032efc7404e7f977a39fa73ecbbb1cf9464e5ce91929f5b2e6c8c95195973246528cbcb97232d46965ca91a4a34f2e4c8d35199970246627d5cb7f2331466e5be919aa33b2dec8ce51a996f246a28d5cb77235534565988d14a23f2ccc68a4ef9965e3be28c4cb2d1df13bde5958ef6a30f2ca477b4ef5964e3bd2779cb251de93b5e76b8ef29f6f2c847794ed796463b5c5864fbd96223b5e76b8af2a2372bdc76bced715b9460e5708ed79dae2b2a776ced7159d3bc65568ef09ddf2aac7775119a2323bb2775caa71dd93b5e76b8eeaa2333b5c5544ee9950e3ba28c0ca851dd13b9e5418ee69dcb2a047735113a2263b92771ca7d1dc93b5e76b8ee2a22729fc76bced714c53a3676b8a669d1f3a3c7464edd9dba3a3276bca531dae28f284bced71481397e72f90969e0333d47804ed192fe3b42742c9811da1438e8718e85222546168c29180a23b447488c5185a30a460a88ed11d223546168c28fbca23b44747db51859932461288ecc972239462e8c59186a31b46348c45121a242447a8c5d18b1f5546368c68faca24344847b6518ba31631aa8c6d18d18d144868908c66a317462c7df518da31a3f02890d1211f71462e626918aa31b312c8c65121989244828c9d19322f946568ca918ea32f465c8c851a5a34a468a8d3d1a72245345668a917e9df33be48cf4ef79dee468277acef523593bce77991249dd72a947754ee394f63b8a745ce8b1d493b5e76b8eda9d173a2c7444ed79dae3b62745ce8b1a313b5e76b89f71daa26f47694ed19da23b344ca5117a02e445a919c2d32463458c4684f3b9e76236a756cead11b5410e82188c49d6f034c75b50b19cde42c286dc4e121b53dae27088c4a2ab083c8aa51718ffa45c27cccf9911a93fee7fd88daa05340a44654dfd9cde37f275fc0cd1d7d40ce33790329fd33fa44654fdd9fba232a73ace751ed53ad675a88d4a45f3a6c25b522d9d460212881d103118540f681e88ca9f873f0c75d4da59b4a2372915c209119148a610188c8a44f39b407252258396231a911c44311b9488632a88c8a43f1ac44654e679cce17ca90ec83111a9486e35a88caa4331abc46552178d5a232a90ac64d1191484e32788c8a42309b4468520f916e2372906c0231185482e00f88c2a41318ec46352078ca62322902c643118d480e32088c6a40318f446351ff913e236a8fece6b09a547ee37088d09ccb399406251f99ce20b0a8fbc44511b947d610088c8a3e7112c46e51f18dfe234a8f7c6e711a147b673a87c69cc7398c03451eb8486232a8f4c2411195479e11d88caa3cb08fc46551e38866236a8f0c46f1185477e28b88c4a3bb147c46251db850e234a8ecce6f0561475e14588d2a3ab0a2446951d38a3a23128e8c01d1185473e41688d4a39b398c25f51cb8dca23428e4c6df11a1471e37188d0a38b1b744684de79ca6379a8e1c8d505360a6441387d711a13c560aa8f14a383061c30c88c6a37f03fc0af4d8582c6057c0a781471b0a396a8dec487118946ee37c88d2a3731c5c4194f25a02e3c94464502191aa17f48a490210ff23f8a8a4c8d5104e452441551b79cde1cd28dac20b042a232443a88dc9d5b082c10a88c91d5a23728d9c811102623828d8c8d50e2e1f8441351af88ae0ed41f64de79c96379a888c3b72221374e2a785571c1638b46e94e5f9cbe26fa892d125168d46b68928b48a3572e0c5c251a997062e1a8d3cb9f174146965cf8ba2a247448c5d751a3a2462ec2890d12118a5447e88f8c7aa23b447464f511ba23632ba88cd119196d46868928b4aa33f44945a6519d97062e228cdcb83171546665c18b8ca32f2e7c5d25195973e2e9a8c9cb9f175146468918bb2a31f448c5da518da24231528c5d12118ad462688f8c7ca30f447c63f5185a23a32828c1d11b1961460688c8cb8a2ff44945a7517da2462eda88ad11519cd3a5674a8ad4a227444c66b50e3a1c6337274cce9915dd45ee1af811d027145e607480fb1cb545de1cc839b1cb545d674d806300b6234c46186bd0f0a1be278dc7ff0ff63c6c0b051718ffe1fec78d815ea2e7016c7f8513980c60e2c0af516fa09e08127fcc8d50ffa17fc413516591ba385c70d88baa25f) (ReplayFast.packedGroup 6 0x4e561b2835f1e454e4e0a380ed02d14e4607881b6a71f153c6e38550a37f017c8df538d9c1e387489e538ba2ee3c5a9c4c5930d9a47b294ac0ed25294bce464819125e54e1e9828d84a63b12bc98e538588c24dda98ed31d0a9d4cce1749332a6ef1e449bb88d2a6e70e249b9538397ca24bc5f1538197aa096c5eb537f841647929beca610a6e297a9bdc3b31cad4de60b08f75028e396a761c1eb1d854dde14c93759f221e24195537386c60e9408092dea6e336141c18e5b028e03bc0b450c9a19223529b7cc0d126a302a9b6c3631cb544ee3ec913aa6a339dc9a8536b91ba39747f1885921254da607c81ac9f17234c2598f8aa6cf201c84e536597aa1b1c5eb536391aa39747f187d124394d863eb86c523d94d7e908892d1efd4d7646d86611d554d6e6068c0b04f609d446f535986be396a9abc0f303594d561de900aa6a71f4c3ec8e5ca6a3182c72e534f8c4a18b48ff534d9b1a369c72d534b921e02ea9a4c5870b2639747f187d321294cde5b19336a68f413c8fa534590f221c497e5309a36a085c98453438e1e4cc29a0ce9b0a9d4cfe606827918154cf64289202a67739cc72b53399472142451d532f96c64cba99bd1a923494cb629c932ca66b236c8ff897321354cce16f8e569f17234c3868f8aa6630bc4469532fa352469473f532d9f1214b47388e58a6571f3c90e532980aa016446f532790ea3ca2992cf451eb14c8e7c49004a64306140db512da25a2372988c5ad26214c3698688daa63f303413b8c0aa63b136c2778e58a04b1194812531b9ad2402a98cc87310e23cf490192091b9e387472c531795b6432c56c4f479c663d1a98acc8119060c0c1858e56a6274a2409853118b4e39727c5c6bd23753b0e6a48d4104523b0c7c5822aa61f3a6c0af530d8cca21d482e530b830e060490a5309830e06047cb5307998a45dc66153058706396a980c77f0f1e4c02981c8c32603396489e84db0aad4bfe3c288d2a5fb237410788c8a5f744f44648e59030214b480252f98a7214b472c52f79d36155297ac8c903124bce0a390d4a5e31fc43fa8f3ca5df44b48f552eda31a4452764c8c9031a3b22975cbd5049a2f5a974cb0b02a22c22973c24b00be47426e4cdc925cd42b62cf90aca5cf371487b52e5918e41cc72c861724094b8e33f90591192088c75c52e19d46477a96fc2491f3d426684c88d0a5bb20fc3c086cb236d4b6e25692d989be153a96bc237046a059c0fc81b4a5ab12942aa85290a623962969c8d1095a12d446188d325a300ec75852cf91ba40fc91150fb91e203f487d4d23918e07641ff8181209206dc1d683af209a3e4c75c8d231ade395a966d1bd090604ca965c2371e094b263be8e330aa94b1e32d913d1fd54b164dc91bd13754b0e6628fcb1985451e33e868d228d36ce461847b202636cc89852c195b6047c56c52bf861a0a5c19a52bd8262247409b52bb9192051c0c8922aa4fb0eac93e52b989ce12148ef4f458f323d1295bd1d3256b02340448e56a567403c8ad52b18032006c7f652af8cda1ada7fac8d300be3fd2956cea300fa45ac8ef4ff59fea234a878c2d124f60da46ba90f09bc706b449281ae9bcb37946f19206a55737946f09202a5074a0c84a4f479b963d1a954d00f0532456c953c7dd11a137a66f492089f8f41347e35131918644c44ad91e0a54b214487b52a3a0e6215487b52a183b2412294fc1b7027234f47aa524f9d36493a94bc6bd252d4a7646884850d7a471294dc32b065e35d47895299830606da94bcea300fa428a94ac183036944262749108a1e3079c04090f0a527079c04083ed1ad2395a948c8d31f9f3f3c461528fa09a231a946c0f302bd3f3e2428fcea4eb1e8493a528b81e649ca944c36706c2396a943ccc5102a330a942c83d1e971f547a5528392f63d22940d09111a149fe72b8f1306160cc293ec24f23b149ee1988931065d49e638788d2a4ef237c01b9210a2273f8c8344d339a66023c889523b91a21d7c46886bd0fba121491d50ffa19e43fc72d524991923c9492c9248a4eb1e7c72c527383b206e2938c1e902f20912937c11d1cb549b6464926b9e2a481a934cd751cad35766ae8e56a4cf13d472c5265861e0c5446f51ad981a1bb460551a197e62fbc8d091aca4c7234c27e907311c238dc716870920c949860ee8f68a4bf413c915525d9e2a49228d6cc0317fe30546088fb91f82310c62091ad234632448c8525b9c26396292cc6790d0e451a92bcfe311b9495609f8e5aa4a70fd41fe925191ba19fc464524f8bce057a926c68b0cf6451a925c8c92493182490352479d46434a922d04d03c204e2921d1bb23e2382c7148e58a48344441f6523f826e248409d523d8076230a91dc70f238948e60be8fa511fa04e28dec03d237a230a91bcdd51cb148d603b807f1cad3b366ad8d5903c23c4c769c3bd07d93a2e82991139e260cc288cc8c509224182776c4ab11c1460e5ec8be69cfb2f645f551a7a34e39f28d5cb6123553b5e76b8b549f6f3edc5aa511b95ea2c3a7decacd15bd3bae5668ae49d1b3a347754ee39dc63baa76bced71f7a446c8c18eed22323a367469112a2b345644655033a066236a72fce5f1d153b7672f8edc9d1f397c74751259cbe449276bce5f1dad3ef672f8fbca237397c88d51839cbe460a776ce5f1dd9446672f9118a227)) (q (ReplayFast.packedGroup 6 0x3a8c1c580f321b6017c1c488db036e3cac7fd9059222e35fc46e917707623c5a9ddd3bb0a9d403630188d49f4738e481c53bba80e155aa0bd4172776236c462901909221d7c8308dc51d461f947d182351d6e138c33890db01e61adc1d481b710de389431b8e59118e1dfc0c0905d10f623227d1d4172776236c462901909221d7c8308dc51d461f949f284e109c619c446186b701fe078c0db8fa3035a416423083a710de0f7446e8e250c6e396446388d51ce6061438b900d1cad50668968244a82f180c46a53bba82a180c46a5415a82a231c0eb88c50742436c80c5415918a4064a0a81e32775505646287e50ebe0e8480c849120c217140f186391d3221ba9ddc3a122be040c9dd88c29b4f34ec6d350a991a61c3c85491bb1c6e1ae472c4ef191ba236c1fa8f171b3a478a775d03f042a487a72fc71b0e2e0caa68ac43111b53f1646d83f507023f127b5c8db24b23dea8d0c5ff11a93e86465865b243d502e46e884f0f4221d47ac4ffb82d23fec0af541386020cc295cd2b9118950361ec83e507c20334a0688c32826502c9ec88391f42468403e81b923823dac31851a1a81a03fc46153d981fe4ee2708ce1127b24682774cee91a29447e774911ea58b4b1472f4edda58a3b7284bd2c5212d4d969b28eea9d1b4b147464e8f9d1e3bc2892d2c52249463e9ec918ea3174f648c551859c2246127ded3651f7946467089190a23b384488e51a3a7b2468a890d3d922413b5e96293651dad45069b28ad0a3634d945694e959d2a2bb2a05d413281a230c06683d907ca0f8408193b928163e86330866b11923d348f2540b87ca03341f0940b02f2479a793c2f122a2503aa05d41307ca0f64a0688c32816040c9dc88d5019a0f8c1f0836b1e4e0d941b4835f02f223448b9917126623e848ad91bd0d5223143af84e123bd3c9ea0983e507b250344618103277220e446a80cd079e0f8c1f0836b0c063c9c11891b122824a0c7a488d3201e4cc41788ff511a145062c885850462180c0669011222e4eac8ad88a9201e4dd28d8c585276242f49d885912022445c2118f2c9e4f2354301940d1186502c02d8103282603341ec83e507c60f841b582451e4e45c40b4912d1b064acc8ad8da30d6e46c43db88d106560d74a078e5b107245027fdcda31a82396aa05d413019a0f941f183e106d60da446a88d10ffa502c8f38ff926631c5c99851b191aa46c4998541387c20f9406688db282609148f383d91ff60bd47bd8d9f071a360ca0688c307c60dac46a941506560cc480792b31a9e34d47cc85ff06be4d649ee805b22e605a47d09255029200d401c88dea82b0f841f280cd11b60bd41ec8f7b11aa504c8f38ffb1b3e0e346c1940d11860daca0a8f9922b61aa42ff836906be4d6446880ef0716016c3ab917311a605a47d08d43237a4f7c75191dea82b235438b836911a1504e46d83d907c23fec1c6940b91aa03341f183e106d60da40bf88d12816456aa06d40d118950467f193f6a81f0bdc17a91fea81341dc46e540d87c20334a0683d907ca0f8c1b2836906be05e407988d511a248ec81a875f11a60bc4031815f02d20e0ca048e5b0d52350475981b8a81b0f641f283e307c20da446a88d12476234ca0688db07163feaa06c8d5019a0dac3fe8179206a17fc7fc940b9e624cc2a04c8d506d60e3c9598f3106554cc638d870f26620caaa03cdcb1c5a3962a02c2d52461500e8e0818120b2231c428907321ed50063fe93b102bd4ffe81f88dd0d0e19fc4638f3711914ff600788dea7f70e8c4448f251ef53ec646d845f1f614fe646388511e15345e0af81671a2e352446f53f7871a42529fad13d0aa54fce02f8ea6a3f744b48da8f5a9fef3fdc46888d30fc247ec8e4825b201e407a9e9d3d311b54c063329300a7e31c4446a53ef8b96171c47053eda0da4fae37586e911c13d5646e8851241d369e6d38f54a7d30e840f281b4a7cf15544b2854ea7cb231426f848323bd4f8e74d84b502bd4f8612a86bf11a149560a192549a3730343778c0a9d83482c7608d1b11bd3c3e46284831e1d4f7e4688ebb241646f435f91c4a7bb039c07b8e5aa7b71ae48db4d379a6e396a76fc77f1d2321ec8334e999d4618bc9ab51c1831a47044644ee99d2a3ba45788e9915b2247c56d4e8fa58a3a3c53c8e911dbd4dbe60e936f183d4f66631923318c9384646a8cbd276232ea74ace9526cb2b1c0818ac89d332bac74c4edfa24a3b7a975d2eb26ca234270ace151c22428a9ebc49123bd4f568a191dca7a70e847c053d1827223f409d53cf8cfe1ada9d5c17927554f3649983eea79725548e953c991b63c948f153c797aa09545eb53c582123e7a8b7d16f11914f0e46d82fb1f014f068279228a77f19e435b53bd8d2a238296fc0fb06ce4b7a9ddcea309ce3e3a9dcc07d03594ede2498483276b230c12591d0a53303b494c53aba75623549d893a511b60e849d9c8db05ea3e029d8c38d0ffe236a9d7c29905e20caa9d6cd0d11bd37b66f69130a75723549d2845d11b537566e88dd51f2d4bbe34f92eea7532344386929ca74f44c42328e589db739b472e4ec59d8a3b6c15153a581e645c29d1d31124054e866a888dea73f03cc89c539d81da06da896d03f22594e6e32b88c8a7330eec75c535986ca4d629cbc383029e058a9c3c35f270d4c161b2835f260a) (ReplayFast.packedGroup 6 0x48e63019238a227444c46a4ff788ae3fda7eacfd511955136a2688c49dbf3b7c46d52dd8e9a4b72959d3b125653c6e3fe8f1a9eb744b47ad524f8206493a941d28311a94a162cd9284a937230c26f949aa1cb439486a54a58d9247b2a51c849107e0f9aa50c83f0eaa1f7ca4fc85110dd52760f991e2a937120ca4b54998776396aa4bc8c3095e428a9a9c65f1191452638891490fee1fcc7f19353250552567f19282a9271fec8ff549190ea3e5a8c1cbfb17fa460c5fc548f8cfe519aa46c7fb29171c3c7a9548991b61fec8334e19a38e38648e2548790720ea41f65485918a138481c93d6a907230c27684891fa152068fb892b23e551fe1b482d107cd51f646586031e0951ee2769479895e153aa3bc0f5118543f69c090fd11a551d62b384e10a9d361e7f88d8702bd518e1d4841f222e3ca2a34d46928c60ea41d0878923fd518e46a80f302fa48cc3fd940111a6017c16888c328c62342a39c8cb0ae251c64658679243d51be46585711e0951a64629469119615c4782546d82f203cc098546b8ae2477aa34d469225a23141ed8325064615a435b817923cd518e462848528c551a61ed8325064651a40bc8244a8d3231446585711e09519e46e903f1e1951964658687243d518e46284df0ad2477a7c5c8d30f0a3e2aa30c2d111a145165a891c116a53f1e7e388c69e5b3cb471591fe9f87121424a8fc2a52f01f494b518397ee4e0c8c150e7859a414c7865459861a237a6c6cd8d214e516419783011e2539961888e649b9b37348735201918e41cc90052979186121403e88c309664a5a6f4c8c710a237a4952533da67a231a6e3cdc72289517e826813c9dff3bfc8c58c411dfb3f0477e936f181d51760c281d90361516e46d877b1d21516619989450655515e49185e8a8ab0c2ca2a52a5a54a231aa2ac30324ea39ac72b5453919221d49034e3ba82a3d6271ece3d1c76231c428931120a1514646180f900ba00ec125807d23a14c6e6b5931aa89f20d47f1544d8ace137c8ef52d1a5a22342a02c1e7280a0f9aa25c1e71ac551262b392da9ea7234c35e8f529bc323548ad9343a686397a74cc3a91d31349e6938e569c8b39146f08e5ca88f480c7129204a88b236c3c49066a887078c0bc91e69b2b36646ca8f16a88322349e44d6387ce358c1f7543f875220e41f750b1874e0b3417482572161450606980cd25b53bbe7779140a78b09649e2543d84b6230aa17cb0b0b9a2c228c5cc432316468ca17543b89c63962a1cc7fd11a950de3fe88d4a86b1d7c46253b981f24ee2a19d1bd02614bae82681831d714e069c092eb118550c603d8e56a85f32448c8542d95b64c4456c542b91ba21d49924dc5a3be37148305429a0b6476c8eb8e9b21461b1c4615355a56a4d52a13c3bb07dd509603c808124d1508e462906112c2434aa10c38b1f01507e46284fb1bae404aa0ecbe50daa2f8a7f9c2d1225549e61c5927911a94b5e462856725ad43a627c90e89a53077c7dac20b04893ec62748fb09b1b0b1c183832c9fef077c7b44fa389fa13ec4704f9b858e0ecc1f4505f85de0e2c9e952af8a5614d481c50819fce23727d8d07320c14b5e96b860311a9505e1d483a123fd50564399072a5af4b5c35b94150ce2236aa0ad2d70d6e19c4a0a88c525ae1adca0b849108ba0e840f2900d118a19a486d91df280a25dc195832d07da3ec40798d6905d63e3c84081b4a06719e433f9032a1d3141c87492b4a5af118496b500da01e235296bd41703ca44b40bc8244a8371ecc1955417918a124411a82330472505ca0d9405019a1d4c3a492d7201a17ec957905f07ce23543858f9b118e46bc46e868b20b21a347d1901327763f6c280812b1f253e8e75184e103653e6e46286830d0a3e6c75184e109be4e3e9b488c29f37231480993bb09fa3f6a819c8dd235e231a82fd41b12ee40342fd88c5255e505ca0280cd25ae1d243a9823909220e841d483a720be234c46a829b11b62314385903305e61dfc19a8e591cd61354829901311ba4eec6ef84f50d163f6a806c8c5282e506ca0286d9019a4b5c3a48753047208dc1198235092240347cd905f11a646fc46184df01e6404c0af8e9b2775417e1d088db07521e448ff905f0dee15449c78fa29f373e6c30188d49f370e8446d8f9b074a0e9c3a487530d6e3fdc4648d8d1cb606249c9814724563a6c480932d0aae154446984d51ebd36366c683b10776237434388c69b1b0e8446d90371b1a23549d8901b1e56445c4578f169f370e0c7cd88d29fef0e941d386790cfe231c46e83b5206e3fdc7da8e5b1b3a367c78b4fb591ba36446c68fb51d72488c69490529fef231c6c08183209a3ae2806c8c50e921d4ca02849121b60f9c1f69013201a363c9dd86b701e63a6c0af81691b06368c72d939311923e1e33c867f118e0ed446e52d7847208d433486710cda196c46d88c9074203cc89983e707da363c96b90c78702431a96bc8db074208e496b8fd2a837231424891df283608d43388f8721b5506ea0d88d30e1e2352a0dc8c50922477c75190611b8a08e411b8233046a235430186b71d6e4f9427188c3283646fc9b483a10752236c81982f30efe396402f8e230e1e3fdaa0dc6032762406ca0d93b109c63a8c1c580f321b6236c0db83a9074e3cac82c9033222e23743bf9073118e06148298ff2a837)))) (q (q (q (ReplayFast.packedGroup 6 0x4352a59c19f024e45e475c86871de14a3e07981309c27537c7ab91631c1e079ca65862f0c520ea40be80f3118a4ae482191d3118604c409d83df06ca0d7c8d091731fe23a6ca3d85570a9e34547098e2d1eca41cc9474f57a9be0b444684e0fa9be532c317862d0c5203cc7074df1a1d2402a707cddd1c1d4dee0c581b89c1f079c16888d122c6383c9bd83df06ca0d7c46a88c52086474c95c91df027636bc461848f1be23fc47ab805f11a537c646a836b23421ff47fc8fff1e0a17a438593ff1bbe37c412288e1019a392e6de8556a6f7079c16888d122c6410c0984e0f9d36383c09888d528024dea707d16320854dee8b18e9b06d60d941af88d5118a410c8e991df08fe04ec6e08ff123423fe42518fff21561c2c6ef8df711c1534688883cd1f0e0ed409c93a3a746231aa6fc1e72996188c31483a929be0f9c1f6836b06ca0da41af911111aa2344a6880f326f621146ee8e0f1d36057c0b494011e42368c46493591f0e3c5473692210d6e514c90385250a5e18142fc88dd10f20ed472e88c7240616ac72588e10e164872707c6292996377442280f303ce18bc3118e0f296605a47f88f21027623247c3926b299618bc31488850ab238e429588c52072410aa59cf571202234a707c15f1c1e3d5c442916111a537760be81791e09383e791816711923e1c9354f578ff61c3c3c891610a9e3d4c7ab537ba9a203cc1d481e729be0fb41f394cb0c5e188c31488db26f605e47078e9b1bb9383e1b488d106be0d940af81691fe20e04790813b26b223240a58f87118a410c9108e0f0e9244f26eed4d129be0ea40f383e707da4dec0bc88db01e60da446894cb0c5e18b4314947b1a2a3e047b2838b11a6377405b805b2966230c2458fd09bbb5344a6f83a90c5218bca65947b03ce0f9c07983ed26f605e468a8f6526b20da41b2836b0c5e18a4a65854f1c26236c1d4947b1f020e2c4698feb1cda056c4689279276203cc0bc8d151eca4fec46a91110c46456c90e86a30c0a17e46ee88c9240e4b1c2978e530bae40ec2ec8ed51d96390c8f791651c3a0ed487b4ddd91aa456c2fc86050d46487431788d30c52532c2a78e131fd639b407981e70c5a188c1d483f9031223747ac81b91d6a3f8c7a38ddd1c8643dc8f8904d1b7e3e9447080191b6551ee7c880b90a9d4dee46d80f306be0d940f394cb0c5e18a41d494cf11a64dec7c882f505d60b842a7947b1d36230c8a088dd0766395c03d81b91ff634b40978ebaa2833c14814817d11923cd67908168a6f723541b488d111a61c3c46d80f306ca0dac0f394cb0c5e18b431483a91a2a3e049d8838126b239b49bd88dd1e0a487c90e902902fa181492c914720b23f8c4649393118e06e47218e9b016e41348f885571f4a36fc00c8db323654dee68a88db076a0fe44639471119150e67c88f2f9e5e0bd42a754d18752079ca6f83e723420da446888d506d60fb4a65862f0c5a18a4a688f912872236c7578f8124f2456aa1ccf911c26468478288d51ffe0da4468836b108a50e47fc877f21561c643858e5f1bee23140668f311bbe41cc46383b511ba202c9bd91df08fe3f6c4708f350bd14dee3a49039277613d47ed4f31a3a61b6c80954d18752532ca6f81e707ce0da446891a111aa3ffc3148f05206623249ff836b07da18bca68884728723fe4855870f11a63cc417782e905be0bc48338553222e22bc996900511ba062c9bd4f3183ce0f9c46a836911a21c3c4698fff234242ac6fb870b201e1c640798f052066232479883ed1cbe0cd446280cd1ad24504a3a85531186128c6ed90b111c211fc8ef90130e9213f46e588c71cb206049398e73286153461b488d111aa0dac757915b0e1e533c4694eafa7622004a6688d29e6323541b58f311d5e4ec43fe94cd11a54e1e9158dab2009537e0f394cb0c5e18b431483a908b6118422a88db11ba235442390291e0a487c464817d0bfe1a1c82c94df118e4a2c111938711a61e44a449117200a02b47f5947b265a020c461538781e6079c9c394d11e46057c9e293731ee609fc140827d118623441419429090a2312a65d4cb0ace2312a6fc687118e0eec1f58d9125c54e1e0798389070624049c993871cb60fac6cc8138a9bb2fe49c18bf6a9b73fbca6cce1f20c5535e3f088d0a997532c23088caa9ab445c83354c9a9922322a69c3bd05920faa946c17d0bfe018c94650bb8ae223129e1d3b10ffa4f0a6f3c8c72366379c85d54d181e64e52a67d4cf11b55336a6688daa99f0e2ca66c2ef1f01532e46285671a654536464887b2299532643a867f1f2d3b4e1638ed2a98f232c0f291e6a98b180c46a4f4391ba231c87b8f4320e6530e7f18e30a983121424388d1297f0da409854bd9e424352a5dc083286152e62b588c49a67232c6999442a96f0fe484f54b591ba231c95288511e8e3d62928c3f707fe4942a59c38701e606e4098813b1b2234f472d533d8246047499e54b191aa1c447cc54afa4f22342a56c7dd22b552ae93c915aa9530e2c46953b1a7622352a53c2f51ef5438e462874b0a06474a931c4fb24c543c603c90f0a52701e4949511da23a438a74ace95160546c674a8b009d1f3a3c8d84d338ad623129b8c05f26e14e1e1b29386a6934d2446a4d2387fa348a8a5d14b11a945268a488d4a5c71a1c9714db39b662312697cd2f1a65) (ReplayFast.packedGroup 6 0x5536aa688c2a547231c9518e589dff3a8477f5183a306231aabdc1db118d3a06740957aa66f1d6438687b89cff15c47824ef3ab0a3bcc73f9587266d50fe1da81e1287d51661889458ab1f236c3c291fe9a1f343c461558d9de6561a87dc1e121f54976464867924b9562e46d88752a2d562651c8507147545fe1da81e107d134be0498d2e9d7739fcac251cd891e4732687c035247e343c75d4ed7807646f4468903920c13ede88d8fb6a417482c461518f918e21cc8c1511d86d6456a890c2d11da9560ea9c88d09df71c3c4684efd9cfa300487e8c111dfa303cabb8efb2346560c6489121191e332c88e51839cb241cc8c14eef82fa03d40b4518390b643da87ed0fd23054f1e9e38eee9d1b4f1c7464ee3a78e3b8a73dd0fd1cf535766ae918e9cfb43f473e4fbfa1fa3efa8a2d3c7228a3b5a7dbd1451f6d447e88f914522fd46068a2911f2301561e8a28b56ab0b43f45ed55839aba30fa74ace9516313a3e7478ae8ab033a5458d557fa28a2d62abed14516b555ee87e8bdcaaf343f45ef55779aba3102abacd5d188555ce7478ae6a247332c89155719196195ca3953cda79a0fb2ab7c3f921b955b61ce836304a60e1c0828f9eaad70c4c3dc55698ace3f52ab3c45b11b555960be86032472544c098554791ba0254aa355639f0e3c84464550f8cce3f5a86ec8c90cae4372a6ec7590eba44ac4684e118b32162c72e4f6191b619dc7b0518b9aba2fcc5f78c05182a3ee4750918b1c223104a6e950eaac30ed475c5089a08e485a77fcd5d1dfd3ba6168923323913abe3fe8eaea83740347c8941aa363232c0f1817923d53bfe6098efea0fb23240c588c9012a401276fc6651dbd41fe83f90a720f941fe183907e9cc33984463535fa6be234288fce95223e46c44648ee9285e2c7a8d8ce9525d2447a74ace8f1d2a2b9c8d892c1118d46c67478e9515ce46c49c0d0af15e143f687e88d127024224469511f9632447aaafc45120a649ea6f5cdeb1bde4142aaec8c3090a1b14851555ba57a3d749ac555990d6458c1f650279196197481355578b7e46f495e54d78532535c95955558c063c1a747ce8f278f2a8ca5c8aa0a11342249e388c2a5cf4b9c4615553887649eaa48c8c90d22524286cce551ca2424a70fce1f21b15546a5c9012a907230c2c79482aa9f2324304913d0cbe3e5aaa6ced1002a3a12aa5c3b111b94e0e5f98c03180a2fdc9c18becaa0740e4a818e58aa9341cca1155478132414c72b954587663c32a53d4a711b55086a1088daa5fb21ec43992fcaa870e24790554182c636ac9ee553f89ee40e2a91cea32a4554f62b887591d654d86422859b26c144fe040913eaa5f54bc46d553b890a5132a9cc8d50e1e1fec8ad55378cba23229c5d38b11b954d68ed8dad02c950f6363943caa67414c8f9553183024232a97cf650702478aa96c7911c85357661e900d1875401e8038d5ca5d70d9446392eb26b154ae4658f87243554a689691b51eb1549e888885107d1546e1b4951aaa4b0ea41d09334a77f19649df4e9782fa0da474b552389c206b2a90d3b1111e4f229cec1892739546ea8d88d4aa3f180c35b551d895e52a2a8dc71711a15466888836b10c60fba954d2a911a953fe2a794ff1fd5545e46d905d12fa3ca2a8ac97124b22324a768d22aa2736440af8d831fe1544624a88c4aa1f2fa47e08c01182154361b5886907cd4dfe9bf88caaa1717fc33386b6aa131e1c72155078e96231291ed23d276954161c083fd209543d64658fdd23d2456446e912d118e43d4952532d91924cb48fa55039ebe4f6aa80c8c71f2624ac7f053fd91863aec68793fca9ff1e3489e54fd918e413475c520b9d7623cc90554fba50a230a6bbd0d5200a369c6bb844c9a4f4ec43fd904aa8eb3e4417a94749ad746fc4694d779aee35ac69352cba97205f496554f9a09a4f42a7bc6b7243e05f412254f582fa05e490b54f3852e0c1419954f188a20c1c19854ef814a47d2a76c223207e231c34b88dca9d7231c95b900aa9d300eca5f500fa01e1c443879280a9cf1d7c8214e799cf2432a9ffc23102fa4ffc75e54e591b60fdc1708f7aa9c708c40be8f04a9c3138446254299bc223427b9d4b90466487aa35c8c50eb651aa9e2c45511b950c674d806309be153a939c3890706413472d8fc71b1e04e28a0c78520cd36fe27593daa3e306148294e658122031c7324e43896a153a765c6710ace1ada76ac36907d14bb63ee94aaa50f236c33787fd1e51448e46e9123250e4bb281dc2d111a212444624eed894a3bb2a55d3b12955510ea2188caa0bf417c46d52699ad249a2729c77f27e94b1e462907323a552ce27e84fb1fb5384e71c90729cf339e4988526b81d24d62947d04d2196480aa3dc0f30c52532ca6f883911b651ec22d886103ce18bc31183a9251e468435b93ff1bba04c409d83cf06ca49aca1c8e12a51f532ca6f886b0c5e410a7c1c5ff11a951eea6f883911b6079ca65862f0c4618a41d480f308b621ac8218ddd1072236c430813102760d941af8ff11d3651ec7c183811c27413486588c71ed6480a707cf5f0a9d3d5e74d947aa9bf537c7ab91631c1e532c31786290752384c78286b727fe377446d845d03ce410c947836506be0f34a59813b24d6413472d88c71a7634f433c925921a949ae46d92531de2478c33f90591b46)) (q (ReplayFast.packedGroup 6 0x2312af6d5ed11b5574e33595d2a6c31fd49b04edf9dbe236aaabc17d2aad5206a4088dc9ccb0894732550d875254327b9d0471ee54b7627992dca1db3e448765441a7625102b23c8db0ce2524ab22c7d50fee456a8f7c0f323dd524e46d879129255886b1088c4a87b50f48db563d9616055458455d98cf2197475e5621ac42116c46d4f7991b60eb41c38f78ac4358842b396212bb2231cb1e84610ce25192b21c6030bfe05f48de94c102623e94461805b2a2559063ac874f11a241cc1b494332c1958fe0f380f301020e9c0d6563d88aa2372b1dd0730a454d5632e9470ac5f19e4b17563791b621ccb1555d983b65762b19c25d11bd559eb0691df0e9e43a2aecd6212bb2559c30188d4aacf1154b1080f308c2559c46492a1129e236c46e83a5030223543389632aacf559c22a88dcaacf559cacd908d129e236aaecc4552bb149be07988c925ea060495090d51d720e940a7926eabb303ccb1088dd2bb258dc0be845b11b623542ff93550cba23240c092a107aa58e61d29634ac6f118446e9567211a253c46d83a52c4223543389632ac6b23248bd8139248a3d9479096351fe14d56079817d22f6236caec962126aa17fc9d28f292bd221d4464818125420f541d281391e42361cb1ac0a923e958ceb1084612c62232407993551d7a411cafb8f211e3657a486a56318cfe58be32e8ebcabb303ccb109357211e3e3c0db88c911b6470482c865d2bb158b66409455190558ae3bd909aac531fec7cc5627ab8a4a32b12c7551bf9588e2b38fa0a64f236c84795d3264e2322b10c4611195587e462960d23be1d3c839561d918a5304b0690730d961d3c8db53c59c4a3d629c1cc0327062fe2ac3c5df02aa059a77acef52b0d5316a628f84a6ab4d5446293c52c3a180c46a561da6aa159c22d88db0ce21184782535588c2232a755ceab11b935666ac90470d0e41649aa88c6ac37396c1c1816aac33470482c92a4ac2f4a8446450fb81fe01f46f14f3991ba13dc8398f451e7155d68e081c11cc14f169e2845511b93ee67dc95749edb3db4abc55f986be57e29e2d3c508c2232c87d88c50ace232c3389464a78b116c46d53eb91a613ec27e907327d6389c836528f836a4f448e0928ea1f7118446583a901e6231c95088c908b6236c32e90fb02fa4f1287dd0fb08aa237287dc3a901e643ec23088c7254242340ec845b11b645ecb0988d31192232c32e887511aa4e9483a4ded9bca37b2b0ad4f512e23772b09c06302be0e247fd56118162057aaf3c15f070e3fea87dd0fb08c2579c22a88dcabcf232c343845b11aa236c2ff95e69dff2fec77f52df87124b7a87dd0fb08c2232c2ff88d4a1f743ec22a88dca95b235438b94aca1f703cc1d488c72542232423088cb0cb219fc75e555b9eba556c9ac90faac1f03e4a74560da1a6258c8095399918e41349cc8e5aac17445c8b75589947228ecac4960989f23962b03c8db10e6419c7139154ac0b1a1c35b560381464012b00c07d01f2420a84bca51212d4dbe2b284fb23a53a861d292dea2fb45f4750936f18294c7e4698c1f263d57fe87491dcabfb1d7c7595025a04a230a99cd3391cb228e42858a3aabf723547f1901aabef1a1cafb88c6aa1f232c2b8950e9efb3df446555f987720faaafbc3bb023a4b8aafad0471cae49448b7526789fe499a961c7770f023962983d3071cda4b0a8dcd1b911a157ce1d3916eaacf060446495672b37232c32e959aabe3079c9ab5389906a4e22af7c8710fe2426aaf6c65d2b1557ae1e1900aabd3445c20d8f28abcf19bc75e55e59e42579472d53898fb6200c9c455e5880a4352af1d1a7228a46aaad8cee32b613c2646594b91e1225c490b55cbab96118446555e1814a48a2ae5c5492b95577e3a39108ab97115446e95cb03ce3a8c07981b720b223142308961243d57764698c1f26b6462a80ec06326be3dd480e55db95b639e456c533f981a302c99f827b04ea43faaecc0f311b6235446483a528a621d479587f51e2a3c6aaebc1e726ae1e24a0b51c9881641328f7c17d2b324a32772cee5278d46e638b91b91c9247bc4ac91c8a63f4c7c8c555abab562352aead1c120b2514aae9c65d211e2322a9cc8d50fba54e2ae8d05911b9573e0b481f701753e2e46988051f154c9646e8dc7264957364aa9060ab971384462500380b6400aae4cedb22ed3bbe02d8eeeab8f04cc48c8134ab8b0e241c1904cab8704cc09880f7209957061af83652b7f4f7479a4e9191b61de474855bd903e3fbaaddc8cb0d0e487aadcc8750f563d62a09c2e3282556de790922aab6b43fc09c55b39e42411c91555b19f7a3edc8d55577a78e3b9c9be92c49f833f04abb55af9dc63ef2ad6d4b90ae2479a872d0e5119156ae3ee87171ff14f16acd93c4aad355a446555a983d205e48f4554591ba0fe4aa255a7859e4762ad2c87320b9568ea8d911cab43232c2b89464ab3b56744655123a2462352acfc571279d56762b88fd6ab23307c4698d81267e4c1cac84e7f9cfe232aacdcf9d119556661c1838924895616585814b1611407e469838904b2407aa9ac8d3070654d2997d32f2b09565e1de82c907d15656919875b07d1564e74d90649f6b07747da53c187620ecc79093c0ab23462c8c650fd918e18249524ed191863a14768800d0022237a73ece7d180243f477fcc171dfd) (ReplayFast.packedGroup 6 0x4b478d817d1e9205e4a25865d2c420f14b17963127aa411c75e53d586ca4bac6c08dab271551a683088db28d24e9446a546983ce236ca25942b0cba58840be817928d20fbc7c38ebca8d3231446d944b285605f40bc81e70cba58842b8952b28d20fa2830c8c520c24f5446d944b285619742b88e9128e2231cb138eab06d20d941af91a12a36234407991751ff64232755d3d503ce512ca1596211d560fbab13d44b2856236c32e857128e2231c0f383a9074e5494795958f0f0621d446988dd22820da41af91a111aa2344b13875901e6575cb0996431d4657fca805141a89650ac46d865d0ae251c446388d50c0647ba830c17d1d2146e646887d123713a46ad193d503ce236ca25942b0cba588475e8f8707de1e24a9253d5819a4f540bc80f311b6512ca15865d1d22079cb1082452bae3a8c03e88c3118a15c4a609061118e34a48da91411e56419c96688d3211a0d7cb095061918a15c4b0f53d5918a0334b10942b03ce05e4a258245208e15c446d865d0d6e17fc46a55298ae21adaa15c8cb019a50aa966c8c507de44440e492cd2a514c968de91dea8575884a2155b9890a477a755c8db0cba0ed4755865d22223e1c1da921f2b722372a94c783042a44b4a94942b264a1ea49ea55dfac1a577c8305241a48243da69bd0f7108641ca9bfcf211e35512e46a88c911b6512c463818126fe1fec9d287fd2b22234c0be88cb00c603cca988f1b1eea051c4628571211256a646381d9074a4e629bfc8c526fe2324a2588c703b2060446a95a91d46020403c953d11a20da469b96010c0617fc07996392a615806751808100f254f44688d370ae2232446396011186076484480f3254253041d2946b2b2d34de2b888c9118e07640c0817d211234dc95083a52b2e1d6c1e4926f1d724724a75559786d2231c0ec88c903025884acb957d209e395c20592bba5764e62ad4c8c7211e23229bfd44b2c422324463915902fa232c0ec937f2972082cb0088c30302568cad48ea30102028c9c38d3725420e948268f932ace46f424181349a6f231c0ec88c9030203ec69b55a9918e2324465820b2c4245640ec8181221a420c1d283a71a6d512e46288d51192236cb10944b24621d6c3ac896311a2079c1b48ed507ce0e94ad493df27621fec9d287fd2b22234c0be921700c603cc343954b26f14f7ead4944b0eb658840f392310eb223441b483e7074a0ea476a874711aa236c9ef817d0c0617fcb0788c301e648e46cc8ff100c6234c388878520de426c71a91092c394f7e9ef944b0f6a456aad4c8db11922354465959128961d6cb1081e724621d64468836907ce0ea476a911112c61d1c3a780f32b5205e4a76820b041e3ce479d90f725fa470472c902f1b9201f4809916b2c81512e46a944b2b2a5934b2881e7203955ae38887852ad540760798e992c86477ab28d64d02fa588446581e320695936aca88d511b65934ac888931cfd59360f3959528964f7c46a88db2c9a0ea446493572a7a234474c91df237a3be403c8081226603cc9dc88c32b465304ae38ddd29ea456c33794ed0d0e1c4446e88d32ca24dcc80e883705924cec963563b91a61c443c28e2f0f71420627e847b20c15936a2588cb2b2a0ea49dc88c32b465932acad44b11aa236c0f39595210205f49d280f32c8658ec33891feac771de43c1854b2c754206aca88db210219c473f5081ab2a4f7c0f3944b11aa232446d96212b2205e4ad1908111a6456c38b88d128a23a1ca26508191b61c443c288330f72426c06688ad210156564659621019a510aa25d621297215c4a2153df918a079c9ef55cd8d9638ba9efd3df0b8205f41b596212b5a03cc09891bd2b9a0ea474c964f23bd57361b593df02fa170446a95cd0bfe03cc09891bd02725884ad688251046236ca2587590e8e5654b2788d11b3253a46c388c300c6234c3c2909b20de38d48c4544b86d64f7c0be85c111aa57340798131237a5884ad6882311b6477c2a5867123fd57369ef817d2c4240d2717c8c520da38bcae6565191924d5c03c80812c425944a25965307dd593e3ad9404a7bf079c46293df0ae2236cb2786711e09594e83893c0aca30e9416883e6ac9f4f7c464964f2c4205e40668fe6ac9f236c46e86871d95593674c8e8723bd573696390732b994f7e4659621019a510a8f2d06922ee47daac8c17927494f1e1b587df07cd42261059088aaff4e2c84a53c1a78223229b3c20f29da4d149b388dc9acb231c1de8d6507d134de09288c71d7223241de83bb209e4e1c69b922aaafb2324b1081812b2e45baabcc3e9124e0fc28c4d1092c3d48c616a92309df34ab44625185a7b2230a6aecd5d230946466ae9190ab03560477c4e959d2a46227ded58123113a3e7478afea6cb3a3c57e5573aae62bf2771cee326c93a367468fbc9d073a0cabc4ef99df255f28c4d1892af93bde77b957ea30f461cabf4ee79dce4f1aa68c3d129a135ee6bd9590a9ef53dc8f2520ba4164f7aaf2d5e5119155962ff95649ab3355c6ac555b83c2556a975c92125d55916b2288d4abb357644655623ac46232aac3c17d2b0d4dbe9b788c4abdf57bc46d4eef8bfe3bbaafbc1e72bed56a6ad488caaab30ea4aac5529842a54a26dfc7531b7d45068a088daaa0b541446d54c189065302b25d3b10721592680682a0ac4b13a4b12560dac1a))) (q (q (ReplayFast.packedGroup 6 0x3dc646d83dd118a235492883a928d258847b8832b0ce2503a7b8c8db118a235492883a91ee2591c469552ba382236c8dc9059267a58948b988c2a1b33d9c94f4f71836e0f741788063255202ec0be8f711a5638444645251a75645c40be8f769c230e9c1d494692c421974a078f2b066221d474f50f38ce2518a94bc1b703d607e46ca867128c954a632e9528a75b1d543a593ad252e23227c5d11723e558ae46d92fd2c55506676594191eed4eb646d94692c421974af6951711ba21ec85a907e9a9b04e40988d4d27594a5ea349621031646e483f88dca37357b4b1b942ba806232285dd31b22dd577e58a9580a7532b8c74755cd918603e4098546983ce51a2a37c38107fa10daa34d469074258849dc88c3118a51bc0be95cd06d60da446887592752234c9cf91a120695736ae6946f02fa2314a3495df07424ee446190bb2c4250149e180f303695736a3483a126ad51bea3788d4a7873a8c0ce94c123bd51bea3496212bbe0e84a3793c32b460f9c19295df2c7e5884a3483a128de4f0cad18d6326ae01e472b8ea307de444485d940505ea0f9c46293b91186510cae6942b11a60b4438888d123724a5c7c590f31c2253947bd925121b151bea3495df07425884a37952b2b460c941f3542b8716508421b83f707fe4ab646e9631119154aea3483a126ae01e4b1f90bb2c424ec4b088179119654ac9568e56a8df51a4aef83a126ae01e4b1f88c521765884a2192ad1cae51bcad1940507ce3acca1555cd9d0e477aa15c2d111a151beb1093ab2a554ab6a3495df07424d5c46290bb2c42358c1b488d10eb23acaa95d3b105ce10dc7c09251113a48629e1d3c31002234a85dd621217634ca8aec2c922b9577e46a96212bbe54ac0669442abbf51a4aef92ad28de50ac92c8ffea8df5884a9581e328de40d40bc952aa8df4ab4a3482f52c4250aca378f7b2a56078c2ff866f0d6e44b4ae680cd048957360bc952aa79758840da81891cb64a246ca8134a55b15a446255ad8faa21baa15d46928de54ac0f193b911862314aef875b2c4250ac0798179035a234cad68ea3255a57f49d593f12796477c46895cd1d0e4f4474d9512aa572314aef952b2c4251a4a3788cb0ae2235446582f51fae17fc337921724b23deaa95d46f01e6231446585712a562324aef875b28d2235417a944b23ca214434392171a4e3c941fc909f103e21bc0f396431d3251aa693c8d3118a51a417a946f2bbe58847bd8d272c76230c0f393b8a3cb5884a3488c50eb6577ca95946f0ae2235417a944b11a6479446488dd07f23dec21b8d272ad60e1cb1d88c300fa42e488781eb1e423c346c991f6ac77234c3ad96252c75479646a87110ae205f4a7a868724b2411c7b588dd086e349c97a956b070e4792a25d621273e0e2ca7a9259086d51be1d09468a8e74bd49c5552b918a577ca959473019a51baa39c8cb0cb251caa37c8d52a56577cb10946f2896510aa37c569118954aea9588d528de2314aef94692c424184a5882f52102230c9dc81e31196196ca3950818eb6033484088caa96354ac46295df2c42510c33c94b111864ee40f19622a9632354462875b28d25884a21857105ea54acaef906128de1c4491d93cb0f7242040f193ab296238bc98996251ef54206388857127961ee4840867928e6485c32e85f90c0a3e049d8906d2b9a38bc6fd84a109d24dbc47053cb8eee1e0483993caa62723142b8961501e64d5c0da93d11d4634f4a3591bd262554ae1d09468a0c350ac83055cd8f7257348dd546f918a577ca3488d320c20334aef88c511aa51a44699061285651bca259621288551be46296210ae234caa25c5ff277d418646594730ae219e432c921702fa4e7aacec2d107e550ae0bc939eabbf577c4659621019a510aaefc8c50eb651a42b895df285623240798d23918e076484190491a463a8c1ec90892aae477aa15c0f32bbe23142b888c703b21d6ca34942b277206b40da88c31d463be4759818323be23448de931311aa19642b888c703b217fcace86b724a64a247435313ac2a3d94989542b874251a2aefc0f3118e0764a3495df11920e8482455df918a15c43ad946905ea231c0ec96212bbe06b421b8ef91d662344ac7d615070e0e04a7c55df874251a2985c0f3274a1fd478d81571e2a4d2c98553cb918a4f2caef546981e651a4ac7942b118a15c4830875b11b6512c32e81e32772230c0d68ea323be3774a60558f91b6512ca15865d2b1e51a483088db289650ac32e88c50ae251bc3ad94732a4a409c463904727aa17fc46a53d582fa2314b1080f326ae4a548468ea31df23acc8ef88d12aae4f4494481c522833d947b38f16ab1f0764463947311895846079961126ad51a683083d928d154a60799471118e0764ae281390c063c12a92c571243d51a646d94692a4a4e9446a5525aa4a54a41d488db289650ac32e958f11a645044625525a756236ca2587892a4954a6a3488db289650ac32e952928de2312a94c1e711b6512ca15865d2c42033412290472a522312a34c8db289650ac32e817d02f251bc462506191b6512ca15865d2c42079c83093b128d20dac1b2835f2a3623547fc87fb0fea4e94469817d02f204b40318f1b26f23c549ea9357036a23146a095d50ae23af49ac88dd2a56411c83b8da4a7ab51a41b588db2856546c46a9061274a) (ReplayFast.packedGroup 6 0x345c213908ca30b4cd49cf88d3230a2352a15c65d118a50ac469900d2c5203cc32e93352c423954a5c831d1e0e4b2c7b99471204e231c0ec93d5083e0f648668f6723ed39564628e5511a224c47d7856720fd3c06040907711ba21447804fafac4251a499a82f524f603cc46381d91f5e237433f96229f5f51a417a90771f5e53c48614e5583ce03cc32e88c52856234c7bb817d11aa4614852c26704d204c28c2d33524764612a15d3350716235494685671e0946161d091849e0351549f65123a2463c02870d0e11e0138ee34388511c75422e46a87130c0a456a87fc141029a4a2487f908aa0ff1974a384fb785323edc46956359e4247d28bbd00d1ff13be6a34962105da0b2c19553ed90ea19fc7ac4fb7a01a58a2912c4f924493a3633c9622ac5358a446a51aba3563a347db556985e2018c05d525191a61e447a9533583ce4cd2b17d62f119143be462875f21dd4cd699a88cb2c420334a214f4b906a3d2a99ad335118a236c3379251019a55a446a5251918a4cd42b388db0cde2354ab496210cde23542ff86b7225a05e41225335ac424cd446581792069585e0588ea3019a52e41629233227e474c8ef8e73090e41ccab288c71e12585a99ad3350166494283dd00d11a60334a5c91d323be121c23d84812aca3c2483d9217119237dc6ef9049118e4b1c3bd93eca79754dc19a52dfa97257f4468829901e606d405880cd27b2230c96f93cb1df235f47ba96132c2a23229e5d1c120b2485ca7a9239267a584a77cc0b11d4651a448880cd2972588446e9077066a0b14919913f1df2477c24395651e12485c4649047080e4f2a928d25126ad4cd692888c511aa03cc0da81ad00f2020499a88db27b2230ca34962122ee234cb12923b2c6a41fc46e942b214a232432e9074a14b06d446e90592092500c4638e7310a2395c8528f58a85721cc43a942aac6b49449ec88c3118a235446d933501e606b40da917711a648ecb1291c1201a0a7414b89312c6a18142fc92391caa197434d88c92092231c6b791b92c3238f4428888727d6513c4604d6fa47205f403c808128d2588446e9077282649ec72b80b502d255940fc8d47029a07ac01b88df1e1a35bc7324e55918a2354079925127b2230c46d9335035a06d48bb88d3247658d491c900d2c4a470403c808128d2588472a927b20ee23748dc945520b220d46f68fe3265621c48314ded836a416446a8605238206b475188c31c7a37b495081bb08f6555c46495d5299253dc1b585d11bae46cc90e532b91aa39747f1932a9bdb41648e08e3d25422324aea88751bd93956469923b247224c480696251f223c9c8858317214e02d483688351caa38d4ab291bd04c643440e281c323f14346463931120e6480442f9246ac6b236c46296212832236c46281791eed45de46a80f328d25884178806322ee0cac91986710ace51347598ddd090e2344ab29418a2ef0a64468875f090a513299ac8c511b6506e9d588d501e645c40be8f76a4a349444659621019a510a7b8d047241d3f563af88d0a4a3236c46a9251297203347ea80f31ee13f563378fd49ee351a49288911019a52e446a88c511b60f741d383a52c423dc4a0d86031f323c2490b900d066a54dc0db80a320ee56dc46e541b91b60f241d283dd118a49447b89469122252e446a83d907525884a0d88d3266a3a8c03e81a10162028cafe88c311a258948bb833520ee2374af696372b6e53d4a60963521a2404a8bbc0cb018e52e41d288db052e45dc0be96432472057c0b490131b0e368c8bd90ff118e053483988c90cba516a8bbc31d019a52e4b108f09242e41ec46490472b6e48ac46e92cf028e45da99ac8db118a235492883a5074e0f747b8941b11a651a448880cd29720f641d49621036e4cd419a953702fa04e4a9588dd20a606140c588c726aa2322a9bc0cd29723c2490b88c920b2062c74f5335836e236c46288d524a20f241d28f712836234c1ec83a92c420c7499a817d02724364a9591f32446518c0f79536a66b0c7480680cd29725884784921720d2232482c939d11ba45dc967541ba8d2032c48880cd29720f641ee83a52c42018ca0d8335266a3a8c03e81a1014641dc46188dd204e2324adb94f5027258d4a6081691b0e048446392e12026351c0a6926510a21d54a0a8f58ab6f232482395f72b6d4cd603180cd297258840db933502fa4a348f7813902d2584ca949297118d4cd60668f76a837018c1ec962125520a640be928d23de234409c81692a52231cafe8d87252f4a5c4644f71819a23548b8817d1eed494607988c511b6494446a8f710fbe180c46283dd074e0ea4a3496211f3242f46f0900d28362344195832d266a426c9d782e31192393c4699389036e3dbc9d6818b118e21bc8299166a713235446d8ea300fa41dc89f88c311ba39c424193892c4a58dc9a493a71fc5494692888d49ee3235446288db2c423dc433785670bfe3f5435b912d02f209127b8c8d5118a236c1ec83dd074a0ea4a34962124a23dc403c807d0342384446188c9293e0cac1968f9105e202ac853909b11a6359c1848305222e48ec80291f51a92053c0a69539027204c402090feaa7305f40bd953924ed527e46d83dd118a23549288f7107b20ea4a4f88d32c8e2352a4fd4692c420bc49d792a9066223448f790770ebe1f74463949f11b9)) (q (ReplayFast.packedGroup 6 0x584c1c18d2b06be0ec494f95329acb232487d8927074e0e94b1088c703024d1c8b790d51d7235946c88f209d3f3a7c06694b9074e0e94b1080f3264252f490b904721221a1c78695b7a7822372a5ece9f01e64c8446480cd074e231ca5e81812b6e423a990c0cd29720e8446d8927074e588432e907f2c623af446388dd1f0e4c84a474e9f8742236c4939621118a3a7c0bc94189d3f23141d08f7711b54dfe88e835f26fd52f646481812c422374110954720094d1e46483bb077a3c849a34f379192060475e8f372bee52f2adbc3a111b60e9405686712b6e3af2990d0772642414a7fbc1791fed424684886871d3d43ee87d886d1ac205f4a3490fb24664cd417a962111aa443ca3994ef1e4a557c46e939f119640d406681d7066243ac4638f01225a454a9cfc8dd266a3c9487d88c50ebe23443a5875500fa230c751817d0bfe180c2fc86050ace03cc9cf8f6511a64a3c058815f02d24ec41c39167118e49647fe885110423d649f592a5241237a480990cb1fc646f43668137208a0d8472c8f210c2e2322947c8dd266a3c9487d88c50ebe2344a34923305ea588419583311e024a3c463925922a54a3e07981d9252a459c94483871f3e0994ae1555fa1f6443c462875f11a20204a348079266a0bd4059955ea9df35840be962129de232c0f19034a9df53bc46e94732c424cd417a843711aa43ec462875f11a235840be860301e60e1c1c09167118e214434381e7251d53bea39962128d24cd417a843727623dec87d910f118a1d7c4688079010235840be923320ee4afcaaf83352972033406380cb016240344658ff91f3203cc1c3838102d2459c463907f119253bc87f547387424cd2887c0f3221e079c0d6510f87424cd2a77c8c90312051ca7793929ac3358406688cb29724cd490b8f091192443ca399259118e06048465473a8d2358406688cb21f652e490b90471e123c1ca3980a3010248cc99a82f52c423f9c9e59004a8e7358406688cb29724cd490b8f09119251cc92c88c707424432a39cd61019a232ca5c9217208e3c24783933505ea58848878f7b086e227484a80f3070e06b40d7905907a651ca887c3a1266935866b0946921f648cc99a82f52c420cac80693ab22b535866b088cb266a03cc88795152079443e6b0946921f648cc99a82f52c420cac7f3d00d11aa4acc8ad889d2095358646588c50ace3c128e7cf1307e5452e8a591cea1f703cc87d962111960334a2150fba1f60334a5c93351ac23f9c17a9621221e17fc46a510f9e0a485c33795151ef543ee7f390fb0bfe235287dcd61266a231487d910f11ba3f9c17a962124763e740f181b520b23c046f185671ef61adc79286591eb223244288d229bc743ec6b088c5221e23747f38f9d03c606d482c8eca9e030c0c185913e9f3b3e7446492a1118e1a1c2b39216a47751a499a82f52c4249ec46885672bf9443e03c808128d24cd417a955f11a2159cafe50fb9ac2079c0d64d6187424cd2848d04721213e7632c8f9ca12319e483e55039cb2138ca814fe79fce0334465933505ea58848488d6111aa03cc7bd94b921f6180c7829515242d43ee87d910f11b943eeb108d61266a0bd48488fe7019a232c7c094b91ef6508446990fb1ed62314079923b07020e1c42881e7251e3c02887cfe7019a232c99a82f52c4242446b08f81297223147bd942111a643ec1fc8e8d119134b68298d2d241548eea7a95151bb935861d093349fcf5884a34933505ea3f9c6b0832f212248ec7bd8d75227e2354a1088d3288603cc9ab910f1bc623140f188c70ace3daca7a8e551df2395c7d0818b1191459e0ec94f8a4770e8499a5553aaa648ea7f3d6211fce232c06694429fcf079cb108fe7266a0bd48488f811ef6508446993b1201a3e6407988c50ace43ec7b59167019a485ca7a88d5035a461475180b123be46f4ab2516783ce459a72ace551d1a23228b3d469266a0bd4b1090911fce3e049d8900d1f3203cc46285671ef6508446990fb1ed653d41c08387035a461404080792abe459c94750fb81e64cd446288d5118e348c0ec90fb1192230cac7923a9fcf0e8499a5091a122588446580cd288550aeacd88dca123079c848541b83f2059a848d469212252e4a0d88c5266a2354079942b05ea58847f393d9036a4d5c4618ea3010202c496f91df11a646f4b1295652c2e4f2a7f3c3a126694246a0d942b28d24cd417a9090a83703cc46281e71e034cd44688f8f0ace57f2a15d42b11924cd417a962101e63c0406681e302f22314a0d82451fce3ed4b14904711ba231c1d0885128de06d494781ef070e10daa0dd00d28363e62780cf012006079c46a829911a61fec46280f327aa4d5c9ec8ea30162230cb12907aa7ab0e8499a500383ce3c0414c88d312620a7414b942b1192231480193d5118e5884a34933505ea49ec46a80f307423e3c9ec81b51d46020483b88c31ade58646fe94551c754f5607988c9266a0e8482450039eee2312780c1e72c513956079933505ea48ec46183a100fa016cae7910eac532344462900d230a05f446a87dd2836456aa15d42b201a05e499a939f11a658a4a159469019a05e4b10933503c60914823939f11a603cc46282f5230a235414b829d24f64f4472a88c71d963c044619003084e4f62780c0f3266a58947808f8e9cab03cc109811b0376) (ReplayFast.packedGroup 6 0x560c46982f12542231c9bf94b9019a02c47838f092a6e3ec433788c9066a4acc9bc537fa542231ca34907f2b06234c17888d506ca420c03c92992c424a6c806911d27564dfcb1752a1a8d243ec83f958311a60bc446a915103ce06d484180792532588476692a1030644fc46493591b56100c78d88dd223a58c480680cd2535454683f83d707420e941d49299222e420ca34962111aa4a1c8a88e5f02fa3d948b88f2b0cba23249ca95c10162018c198964b20ee35d41c98e931d8d397e83f835f210606841d28e5f297203340518f09242e56cc4644e5fa532445c1d083a920fe2354a34915106d223441eb83a506d6420cb1083311cbe378483b937f27564ab2a8bc1292a2541fe84188c521f6588483f81a9034e0f9c91982d111a2159c75955d3a4b2485a83fd62121f641fc46d9083118a159c1d081e728fe501475988d0a0ff420cb10907f21f601f446188c503ce51fc46894052a7541fe83f88d50ce24a6430188c528c64eac7bb507f91aa420c03e88c321f62314493907f02fa530409c83a1074a0ea494c911700f20204b1085ff2ba64e9483890cb1e52545c35288d32772018c923cd991b0d41fe1d083a92532445c83f928711a941fe83f88d4aa2f231c88b88c51d46545c84d877b0f16197483988c9248e404c7cd92330d3a2374985d527241141fea349299222e0ea487d83a122a2249c841807d1186231403c962120fe4c2c06693ab1d0e3a7ca31913f0d4e35d47d88330a6173ddc46251519f220bc48a8909aaba743ec4939083253251a4b108dab1b3e3c6c0b09463016a02c432e8e9f1192102c89f507fa5320e94463907102f23ddc46250719eca4912841d08311b60e84af85083abe219c48414f9b9f3641c2841c8d52532445c8418f2b25964e92ac8c2f111a61fec88550f387ce363c1f65083abe20e8494c88db11aa249c84188c701e606dc87995911e3607e446488c50ace41fa879d0f311b5420eaf888d50742236c1d49299222e0e940ed80f32106574c0db88c91e4e4c2ca3155e19e4257829dcc8c521f6079cb10912107d223449198eb29f6323149198f1323be39cc7d84e9f858e0fa46b48330a5334a6446294b91d3e235487d962103ce4ee446194a702fa17fcb0880f326ae06d405881691a82368c9ac94052785529e74f929921f6079c9dc88c3118a5884a3f88d1090a0334a5c94a72c7e03cc9ab81b51d46591c4649531118e477ca9b9217280a411c343946706ca56da94cce9f294e235487d9621253205f42ff860303ce4ee407988c5118606d4b2191c128fe2344b0988c92a62231c74588dd0d0e379ca649331246651326f3c8dd118e05f41b59519103e1f5c09c9051212621c498854c9aa62231cb1090fb28fe23449ab80791d464ee446188c5299248cc78990d3238a39cc3619072a99354c446391332c4251a487d947f11a2358c07981b523824ee446188c526ae0f9c1f68331260a444494988d321ee39cca9f929c9d1723142ff90fb03ce5884a34947f11a205f46b1935700f24ee4461963f1d16504c919953aac273a7c46a929903ce05f42ff8d6301e606d4462964326ae4ee446194a72c2636340fd80b702d1363646386790cba588487d88d503ce180ca3f88d101e606d48e080791d4658fc0be93a50c0a17e46c688dd2b7a514ca648eb5283e36f44708de7214248cc9984d8dac4251a487d947f11a236347459413201a48cc85291deab7b5464ade4de7918e235490e8de723661b1427e91c71b6e4812852c6790cba06d48e090fb28d258846c68e8b28264294739923321a641cc36191c506d61f5c1f794d110f2393490356139d3e529c94c817d11aa17fc87d81e70c0603cc0da93b911864e94b10917b2c2657e446893cd038a4f42afcc8d311aa1c3c9284d6381e606d49ab807921f6588417190a7016a3c4c6b195f906ca3feaa30c7e128c24f1a94cce9f294e19c494c558386d60da4ac152999d3e2314a5381e72c4250640bc8f84a94f5884a5356478cba588475e96311f0e5024a474e9f91aa43eca349621074a0e9c1d0892711b63a7c0be85ff0c0603cc9d296472972033448880c701962314b2192991d4601e40d080b102d2057c6d18fe111923c84ae091df027248cc6cc83e89fc3180c0be88db0752197483f8f29118e21d48bd9245209a237472d925507ae0f147d28fe120a605248f98d0b27420cd294cc8d51d3e180c2ff89272c8e0334a5c83a111b605f49d283a7074a0ea4b1092991192423c46386712781424646284f709ae404a9e0c0cd29725884a328f73243e23749e0909128cd4a6607981b711b6197483f8f29118e21d48bd9299030a237472d90531ece5202b23c8d51d3e180c2ff80f302fa0e8446d89272c8e384446296430ce223146b28ea30742236c9d283a91e52505c71585670f1e41cc8094d65834223240798927074a231c6b2917b1e3a58d2708c3a111b619c446a8e9f0bfe591c464817d124e03cc0db83a111b60ea479395cf00c6524c469564791aa0e8446d8e9f0c0605f42ff93a501e6249c1d283a928d2588432e88c51e4e3ca4b21887511ba591c03c807d20ee38446c6927b07ae0f1c09c813123e634346908d511b4e01140b4804700c63b64b2456478742236c1d4860302fa17fc9d2865d1e5221d446e80f3124e0e9c1d29621036e591c469928d2ad2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48cc9a14e2ba53219ac46280f309c2232422a845b08c223748ff8f291c5639dcaf494b91e0e3dcc75f95bb118e0784b2191df2026382c70e8e5909f24164af58f62abd339dc94c866b08b63ca422a88dd2bd211844a09429118a03cc79388c91efa05f47cf81e701764e4c0b495cf0ace053c0f881b92b7656a27cfd2990cd6116c031949311a53df67be90591d7939de94c866b2bd239dc7b980a30346401273bd2990cd6116c8ff8f291c56115446e88712bd211844a08f37285223140798f271192079c03e81ab034602044618f7d0b1e166c2c6912f02fa39dc7cf816902be50240a78141029a3c84802916f2b820e2404881310272234c68694f3284a2342a79c04129e6237a7cfce7711ba3f8c46480630152015c02988d3200a47d43c590471a92053c0a3815b1e424d647cf81310272343485a8333201a09949b188d0a8134a648239040aa87018c0b4954302bd42d646e92651a6a483c46f885705fe0c1485a54258e1e4d8a79bd2990cd6231407984e1119218c40f391c11e6e50940dc9463282e0e9c1d294091ee63afc80290e52a8e57dc7905409a852458c1689376a84b3cdc94c88c509c219ac31891c1285203cc793807d284a4b2c7b990f1814602c4802815f222e108c7945425918650946d1833121e250226d1c2d1246654ec46850f1a85223240f3964302fa4a640d584e10656403487888d12522057c0b48da32b824d841f38807220d43c6195900d066241dc94c81ab2382079c1b490f1275e51fc1f988d31ee2201c7a5542583ce3ddc0bc9418a177020485d931b28493cde94c88c509c219ac31891c103ce03cc793894108aa116c23095e911ba47fc7948e2b1efa05f430196431e6e06e41ea81392852079c8e081b9074a0e9c94c84e10a9a580c73891e122e657dc82051e1a3c2385491b5603a53245bc82390409e6f4a643358f27118a138431891c112821184af4845511ba116c7948f7d10e203cc464807d26c2234479b8f732c054d86461942903ce590c301817d25321384948936102be05a46d195c1027237bc46991ef0712231c9a88ff09bdf1c3c8988def26c53cde94c88c509c219ac0d5807d285203cc0f38f270c6247044a084612bd2115446e845b1e523df4b21860302fa21c48ff8e2b06d248e479b8f5507d6428c7a588d326e647bc7f888c71cee57dc30588511cba3d04ad64f4b918644c47a5932aa147230c74d80632146478446986cd265737bc9954f55a5321384335863123823c9c7aa83330532524c4694f5591ba4a647b888af20813cde0f3817d0c060da409880412472343494c81ab11ba2324806882106663dc41f58f3711a6018c9b991ef02d23fc44638141029a57dc9328f549e6f1bc437a90a29ee302048888d69227e45bc1818f709efb079c7838ebd1efa411c45788c720d23cdc80683a506664a2c04090baa9ab1e24802841b29a950a62ff942908c23ddc4625591a53219acac882ed2c1550a62ff92990cd63c1ca1450d3a982230aa14d429118951a63228f2b07e550a62ff81e7285205e4a0c54298bfe3dda948d29909c23a6c031805b252154361d481e922565434a144f3f9e7e231a8b1c8c522c651a2842c8d12532138474d806300b6234c46187fb0e1e121435e908521a646ec79991cb1c521e2c6e6516391a2458c0f39343a532138433585671bba477c0799643283151a6a34836b11a24d0c94c88c509c2429c74d806300b6234c46187fb1f9e121435e921d210a39248e350a7a8d20d941af892106d623449a19299118a13848539083223a39447a9934b0ace03ccb21816923be404c790875320e6232443d90dc9ea723449a1929909c219ac7c88f2705e20bd442388d30ace3d4c46180f51dde590c79090131192516c83950a7918a4a64468946912420d9446390a70cd6159c6ee94190c0602ec1af836b2686138407994432a2e3fecb21915102be05a490e91df2026368c92a8d1d0eb24d64697832b066239b46908d4f11be343c04593612a02495a853d2990cd63e44793959105ea0bb41d48839290e445c4418ecd076a429c46e935d1192064c9a3546991a24d0ca34924700c6016c92888c2a48f079c9234e19a3a625748095247918a234494c84e10cd603cc2b38ddd2832180cb21813923be1d7c81b924707cd51a6a3488c4a1074a6433585671bba4e9287dc0630ace37749238138a8d34a64335856728d149ae1d4926aa8d337740799170a4d720e41f35151aa2e04ea9f6d41305c62374198830327d939460be915aa91f3e1ca474e499c923942727ce4f20d142d685a8e56a0db38d4836544381e645c2b10cf91085247fa728ce51225d49a61f6926906614a6694c88cb019a5884a21507f8742236c43a86651e554a66b10929920fe454446d82f527a6367c93594692532588487d915111b60bd49e98d9f2762420c4628567074241fc1b5807d118605f48d0913911a623540f39643036a51fc1af935911a2579c94a870f0d7a3a6c463929d1c3242449215469ac4243ec8a888db05ea4f4c9d883a120fe079ca3f911d24f223428a8c0f322a241fc841807d1186231494c90fb2c42079ca3f835f06ca06d4468848528d205f48d08d631eca3fec72d80b1252a06246c688c8a8d3420c03e88c3118a5884a3490fb22a2079ca3f88d1090a41fc46a81b506ca0d7c1b580790102) (ReplayFast.packedGroup 6 0x4ec49d5928d2bb150aea8687fb11a60bc4a1593af06624fb4a0983071fed4fb69f688c72a1a1fec46982f128564ebc1988f37253219ac46e867f10ea566c831830b06063fdaacdc8750fea206c7f1959b1bca05e47da53edaa1a1fec46982f128564ebc19893ed28260c1c7fbd429227e458a9f6d50d0ff6234ca1593af11a21fd43f88f3725324fb47fb86111cba1f44178832b201a23747f18f4902fa4e929f6d50d0ff6234c178942b06624ebc79b929920fa44449f69292a8573cdca15817d2749543679b9429253219aca86817d0c06387c7658f27066251a408195bd0cf218240f388c5257a43f446e907722c64ebcb0793d111a6230c2cd915710f24e8c897911110a6448287ed2990c1221d479488a91e5644e4469878b0ef641cc87e9240a57b54343019469253219ac7658f372852040c70f8f2706560cc46a7817d257a040c46e88751e5244e48ab88d2ab7b231ca3481031c3e4a643358ecb1e4e0cac1988d4f2a1a180c0be94292b7a4af61da90770622458c1b492bcab7b50a494c866b1d965434a34810302fa3cdc46e88751e5244e48ab88d2a57b07848bd83f3257a04e46908fef9b0e014c81554699d963cdc94c8ff70c1251a27fbd2990cd618c427088c4a8d33cdc94c86152a1a231c0f08e1f0cd63b2c793833102fa50a407994691fee237443a8f291e563fbc89c81b92b7a47b4469807d0d9a230a7fbc8c5118e4a647fb90409fdf3cdc94c8615285219ac79488a91e5644e40dc88d320ee1e2c7f754699e6e50a494c866b0cfe51a446e836920ee458a765d2991e6e3b2c46386090cf2387c83e911121ee362442388450cd6231495588dd20e621ec8858331087e49c4746507d90720ea483e94869b134a6479b8ecb118e182433c8839108e21141d48e1f2a1a05f4a14866b2996079c07988c51b1249aca43947f06ca444446890f7252241cc0b4887b24b93b2e94c88390752387c79b866b03c2521ca3f9111076a4fb446e887522160cc4949d29910720ea4a14929322c5387e79b846108aa2374a6590269fdf237443a867f0c22184c7f18fef1c3e418aa86cf37118a543446386791d95543694c94291e6e50ac335950d1e4e0cac806911d22fe234c9d792a922c606ac87c517f83c24a643358f3728562314a868f270656403488e917f2832447433593ff02f241a4b22959b1d7a23747c383f328c63c5c8088399073639b41d28e5aa8d33e1ca34517f8cd643e48bf88dd0742562aa86d2990cd620e4a8695d91d7a231c7c381e1290d50ae230845528553cde79b87fb11a64ec494688c51e6e4eac7bb4f37a53219ac79b94b91e0e23142709075246603cc8ef81e72c8541d683a92991e6e231433592cb1c563dcc468862d253250a4464929103ce03cc9c9926b23b205a270cce191189361646490f903020d7c1b295c11b0a3c846cf90d49ee741d494c8e2b10720ea40f3947ea0eb4a6479b80cd0cd652e471588390752250422a845b11ba56ec463907511a218b446381e1253223143358f73285223240c09291270e0f2ca8b8eb8a70f4a643358f73285223240c092cb21ae4e1a83ad429253220e43358f7325960ea41b490d720e953a607a94e8a0eb23240c093879192029c8029387222e4f7483a954311a54aae4639111253219ac34392ab21ee13dc839918f209e442c198507d92420fc279bd2991c5618b479b55f39902499464150f18b7a44dc84a4f37a53238ac41c83a91192532c79b8d89a852231494c866b03ce03cc6ee947f11a2458c9488eb3272605a4a0291d9829e4d6279bd299299620e4335846128fa537a827d11108821a1ca615591a53220e40f083a92852232486b83eb077a564405d904f1e6e476486a814f1e424f746c4815eaa2f049ca8b4f3783fa05a40b18d9f27b938ae94c88c509c219ac7939429119203cc7158f3729723c1c9658f731d7e079cb2191df202648cc87895f311ba57a497a907d2a8e06040d288c71b2a23443af83e706be0d94af08ffa9b2b23749198369247251fc1f98d950eaa0ecc8398e731e5a395ca37927d1cb5551e46481b9200a0e9caa355f3a53219ac82c8d590372518caf950f1a532068c8784f379c563cdca1492990cd623140798f27119218840f38da322c639dc1688369275e49ec19588d3201a50246a5907d1efa23748298e6f074e3d8cad3947f07e6231c128824f04ca3e6488888c32b8e166c8368e7924013df6464927105a20cac14e927b1a9e0da473b81e725323df40be8603247204c401b8d491a5e401482c90409a9340ac46f88c702321a1ca9392029efb079c75e8f7d20b23cac0dc4d4b85a20da40f3866b27fe5064195829d0c0648e409880371a95368e0f38e2b1e6e4a6433588c501e63c9c03e81a31186166c2c68da3066241dc46e8fe31a9249c485d85672b75352603e88c31b460cc483b808100f24a64335904727fe352488b8d7524fe418a6a4d2990346079c6a49418a813445c8ab4d4b9a9634d273bc053012e02ea836c8d30ef641b44544d49a8522324b21860302fa352473b8169029e051c9ac8131027234846869409015a4012a04c17d02d205340a0929909c2502469a86a92466477a6a4c8c90152015c029900523ea35240a7814726b204c409c8d0d1a6a42161689233210934d6198832b1a9e34d446f55e9a22e0fe47944e778656)) (q (ReplayFast.packedGroup 6 0x38fc94c8e7f0cd2377273fd17111b639fc17a8f79243638fc8b881031f6a39fca0888c911b60bd422d81e122f63454a828e5b1e423cd4826924525e6064491391f500a6015c09d83d7043e34240528d34a82345c446d82f5253240a422f83a11a293ed673f917111b60bd446e84511f6a345295ac14d02d13ed68b883a111b539fe8b888db05ea39fc1c3925f91b6116c1ce8f80a2033c1478391009cff45c446d8e7f11920fe446e921b07fa41341ff8e3f05ea4a6446284e108b60784773817d02f253d4ae990892932497c7da88d106d2571c8de90430076404c43688c3256a166c2c694111ea13ed646d8e1925da3d4495a525f83c245c446d845b11920bd494c88c509c244a4468912128fe558c1de81c7073e497a894ce1922524ad2a4cc1e11f8e40b4a4c512983c2236c22d8f51059a0e7c9d8927922513b9e0f0917111b60fe446e83fd020644e483894f911a64e549ac88d10e1e4ec47368ee69cff38fc081929922e2236cb0a8e7f03fe0fe40b388dd083240a40668fb49cff486c0819299118a38fcb0a8f65209a45c446d91391e4a0bd42708e7f2052117c06681dd24c24f4409d904324660cac1988d4f1a4235d476296489cff45c446d81032532231490d8e3f2c2a138446e8e5188a23d9482688c520e207841da923f06d2410c46892330ebe0e841f64e3f8ace2312930c17924c13b9e0f0810325323b9c71f859b1ca2230c8bd8e7e9dcf444c7f1817d243a0dac92254d783c2437c1f6836524660b3495b8fc6a437235494c866924353ac624184911186234401f8eb0a43745c446d845b0c06486c17a9299118a138478383a11f02159ca6b90150655558e1dd9562a437486c46a5199830606e290dc8d3243646643349298a33345c446d83a122e2236c22d860305ea3e04a3093b12331486e94c86692435574e2b395d2a437076c46388d50c0645c446d82f5118a116c0f483a11ed6159c90d50978ace496435b519985ea3c1c807915aa9571f84a555171a2e223529ebc8c50eb24f5a7dec8c5208600ec7ea543d8f1e50f2ab9d5731f7a2dac8cd91951eda447c8cc8fbf162a461c5b3919d232e3a045f99193224a425c7738ae315f22c4cac68b632352469475d8bef2316301473e91ad234e4ce48d54e839d2a2dac8cd919526ca2c548c38b67233a465c741911f1f5639ec7408bf323263b8c57c8b132b1a2d8c8d491a51d762fbc8c58c051cfa346c8d3942d2b61499693287a2a02b48cc81d91de9c9f1fc47279014aa1b56640af5171a2e2543419488c52a1a50a48b894b9253219ac96581e701e64e94aaa95a30eb223441b4875b24621384b278ed5282e43ec97f55a3a532231427091df2086590cad15555a53219acaaa9170ab7756ec46e55a1a37a45428b8d2990cd654348b88ddd274a568407981e71d66231427095cb2ba254f403e808100f2068c46888c306d25304a3591df2c1a48c41f5895111ba50fc8ff88a908ba21d490f8d592be9574694c866b2a1a45c46ee93a52b4203cc0f38eb30f1206e48ff845d089e574490f55cba5322314270866b285254348b88ddd274a568407981e72b96593c1b488d12a7a458ab27c8c50262593c821543f8f125432ad0c789282d45468a88130ab97180ca3e8f370d6d45c62b6950c9d673acca868329118a543475983252532079c935836922e2234273fc05b1e693ace46292990cd654347598e7f11ba572c23095a0ab974a6441c81e722e223441b494290cd654342b88ddd1d66572ca1f88c90752231caa194d300c64e5cae190432462435aa69ceb308c24a6441c88c703ce45c446883690752543446982d107d619ac75987fb0ae23774aa1943f243e411c07993d129a6071405794d4a9a7079c8b8943f1192231caa1950d0ae24a64335921f208e20e475988d311a20da41d482d107d61fec6ee94d327a20714a6a8099227e5642aa1d2990cd654342b88eb308c251f286bd0d727ba550a73fd2991072079c8b888d106d219aca8685711bba3accae583a91cfe254430183eb29d248c446191df01e65302759d29903ce3acc1b482d124d53acea14950d118a15c446891630eb23aca8b8d50d0eb24a6433585711bba1384079904323be4f3c8b884912b47568c09853cfa5321384079907dac86477aa1fd43f2a1a0ca4a8692990cd650fc83e8f871d7d41f6192907ca87f231494c88390752543433585711bba50fc46e8875204e03cc8b893cf29ba1174a2253cfaa1a15c4a1f88dd204e4a6433593cf03d21384079964323bd50fe22a943ea42b3c5490a543fa53220e473f950d0ae213841d4943f03d25374079964323bd50fea868571253219acab8921f204e3e1c94c88390752231c0f093cd11a241f4a1f83651cfe211c84280f31d9a0b347314e7faa1a15c494c866b1cfe1adc22b8f37a08e49c2a86d429253219aca8695551e6e3afc96580f31e0e19e4463867f11ba411c06580c7122252e47c381e722f648d49198455118e4a6446284e12c86404c6f8875f11a20da495f92391fde0fca6f8d233118e44841f688d1034a0e9c3a98df0a46b4a6446284e103ce03cc78394b92c86477a731c8c7208e4a6446284e1246605f435091d32572410c87488c31f4a3f1c08a8da506320c34188830120a6398c91a93fcaa1b543446292331282079c9a1550d9e6e5434a1587fb11a6) (ReplayFast.packedGroup 6 0x494e94c917111b62314a809253118e40040f09299118a5404270950f28d646f42b8917111b62354a9293b322520e1c468904d06d2571aa92c1e107b20e7482695c6a4a70ff492988c90cae5492800c8d522e2236c17a93d32a1e1f7c301950122e2400446d550fa2e2236ca8783a11c7d543e46a950f22e2236ca8088c520820e84a6e5041a08245c446d83a1118a54042b8950f02f207a488093b101e6568a820c8d52082567c3439501118a15c494c86692a3d567e8b888db07422354463950125322314270857127ae2344a8781df279a41048b888db0c06567c46483fd07fe51f491893c7200148c646388c904160eec0ef950125322314270857127ae23448b888db24623c4c167809503264adc9158f931a760e1c72d559f8cae567a820c8d522e2236c82083a11c7d4106a8781e92a02410446e88c50ae24a64270917111b64e6c1d080f329ba41f29cdc3f92736425a820c8dd118e543c10a88c52a0215c494c84e122e2236c82094d7074238fe46d82f51ef5535e1fa83f7083a535a820d17111b60e84880550fa2e2236c1d0950f22e2236c17a8f7aaa1f2314a87917111b649648209298aa1f235494c86692a1d51f68b893b2aa1f540446292992a1e231c2b884e122e2236ca3e8f05243e05f4823925303c238fc8808421070e413481488c91dce060495d939903fa039c0b493d125222342814c8c520523f1446e4e3fa2e20e8446d5101a2e24ecaa80d2990cd25402addd3dd1e455406462950122e2236c2b395bb220136162ff88d4a20345c494c88db118a0e84a8082f51ef6496488085672a162352880d50122e2236c46291011b0a38fc68a95bb88be1144add4d15a2e2236c17a8ddd074234547b58f2507f20ffc90f8ebf11ba214407981e31eb209140f781b92bfa44fc468830b24f538fe6c29101253245c446d88c509c238fc1d0950105ea116c68a94cf1ed60fe446a88d311ba5814a328ddd1d7e3fcc0f4824511a207cc9e78eef12ba3f426c2d101253245c446d88c509c238fc1d09501119218243188d8524363b3494c883f107a232433c860922e2236c17a8d15299e3e049fd88d511a60e1c86e925d296a51c484b8ddd1d7e078c77782452aa6230a90dce3f25322314270950111921824318921b29bd3616a8080f3220245c446d81d91b0a4bb4766c45f28e14bb6880929922e2236c46284e10742486c17a8f8111aa37749764d8583b203cc8b888db07420bd46c2845b27a6237476683811f92437c89f919926b144062b388c4aa0345c446d845b118a5404463856722022352a73c8d105960a641238feca5db0e041c394f91f4a4bb44684fa5a09a2314a7c8fa529ce2342a80d17111b60e84a8090f92436231c0f0917111b6116c71f82f5253223142708f81299e159c9d8838707022354469904d20e2195c464912911a20b441b4940d07e6571c0be94f5123205641dd91bd0076410c844868d2932396c89888c31b6621b40e3922708c6425484591b2a25345c446d88c50ebe4f3c976540d83c20b441b494f907e60eec9ee5071918e45c446d82f508b63e041c3921b070223147bd85672a0243e494c8ddd20e250340799244a0e33774463904d03c240a490f88c9208e06049cc8eb901ce0f3c83850f9a2e2236c1d090f8a577231c0f092baa1f3540446381e122e2236c22d82f5253223142708f7b1f023f14a3f8567070e0e0446a88d11b0a195c46483ff21f2422489480cd24e143e694c8d850cae23248b888db05ea116c46a81e128fe23447c08381118a3dec2b38f251c7e13840be869b279e48cc87c83ed26b2570484e8e6d1d36016caae8fe2a253231c90b9129211252626c2d299118a13848b888db08b60bd47bd856703c251fc4688e1911aa3c946ee8d85019a49c4694904722861adc9e7923320720cc41f6879f204536168b888db08b60784a3f88d111aa38fc46292912532159c6ee90291e0a487c9e7904724663612a80d21b118e45c446d845b05ea4a6446284e111ba54047bd8f810ace0fe41c388c92c2a03cc7285501a2e20e8446d4fc5918e0ed40f088db08b63e047e290df1f920fb42b3838726b248cc1668f13209a4adc0cb95009c7f38fc46a5113a22657ec8069280a9af231c1da94d69c7f38fc46285ff2532199c783917111b6116c2b3950b1e6e3c12880c5ff2532199ca858ddd208e440271fce3f11a952de79294b69c7f45c446d82f508b638fc1d08d149c7f45c446d81032532231471f88c71cfe1a1c92494f52272234c22d8f7911920bd42708f2507f2574c90280cd03d249c4807964303e6477c809816702d23bbc919916509ee4ec474d88c30662490c2cd858d0d963f8c93a906aa40b231471f88c71cfe4a6434390409b63231c46284fd202636c490255d3a2e2236c081913911a6116c17a92992ba60334938900f03e6059c0b493b100b641a48ad88c31c8e201c89752498ace23127bcc8c7253245c446d88c509c20e8434386571d7e040c17a845b299e3dec7c088d31e4a159c84b93b1201e40a43028f7903d249c4b2181f52026492486e84fb09fa36f46f991b32a32487273fd17111b60bd446e84511cfe23241fc83a11a2939fe71f88c711ba39fc94c865728e219e475f86b71ef345c446d845102060bd494c88c509c207a4938964323be48cc198843b1fb139fe2b388c49c7f))) (q (q (ReplayFast.packedGroup 6 0x53dcb108233046e118479591030752400446983a7074a249c46386b71ffe180c079917b21663c84464887511ba414c1da8185242e3ae2a7bd2870742236c338941708c21dfc3c78f2b22060ea480088d3124e53dc76bc8c50ce208c48da88c72a3f547c8398fff1c32137c26a80f31186017c76b9150ac434a1c1d088db0ce2505c3c484610efe1e3c1d496211e56440c49388c51b8a08cc11891b50662231c1eb83dd078e48ccaa4951f2a7646f446180f90261371694383a111b619c4a0b878908c20ea4b108f2b28c6440c80088d31b8a0cc419a82370192034414a86b707520e8480088d311b60e9449386030bfe03cc85992f510ea3c348fb83c51b4e04e297ac0f32166232497a814f029a4c14ada4dc5918a4a1c1d088db0ce2505c230877f0f1e440c1d4900111a6249c1eb83dd078e48cc6e2817d0c0617fca9d80f3118604c48df91bd2b3255244634dc58742236c33886b6a2070e8494388db0ce21a8c823910328c63cac2308dc5078e0b4446892711e1a22bc80d5271a50e1184823831b24e137166e292870742236c3389103282e1e24230877f0f1e0ea4b108f2b28c6411c351900111a60e9c1d28927118a3ba446890e927164c6c19a900d238641a48ad8e4f115e1f4446e95c923ed4c6e823905311ba1a1c82c867f26364414802538b918a39ac81c953b23be508c4618ea309c241cc07c81b7030a231a874d2870742236c33884611e56518c82386a3074e0e9449391bd090a230c07c901b115e237487483c52716519c829905700263f0a874c8c301f205e40984ee9918a0e8446d91710efe1e3c3388927270a0da411b960f11863a1c711c8c509be513480990731c3a231c9dd8e9b095a03cca864dc5a50e0e8446d91710ce2440ca0b877f0f1e0ea4b1090472002234c1d383a5124e23146e28e2305324e141b482371d623ba496888c327ca137c079901320e6387446393bb21d23a6c256953502d2558c7e34ee9a50e1a8c3f092d722b5388e35188d10fc24b5c8ad4dc5a4660b4481d94231b8a234472c87e125ae388c7745103a50e0e8446d87fd27620ea480088d322e219c449393f31d52377407988c31d362314a8784df29821e3c80991df1c3a4eea943d28701e6440c46e8dbf0742236c8b88671075221d4986907f2bda19fc3c7877f11a648640be88d52802206c74d805f29b64c0a943c8c907420ea446a900111a64a1c6df83a111b619c46ee5287a50e03cc88188dd1b7e0e8446d8671074a42cc79095f7243d4a1e46a83a90742236c88188dd1b7e19c41d285ff250e486488b8875208e57dc82c90d51e422322881c4551b7e0e8446d8671220651946a183a111b619c46df91031e0a05f41d28927075235dc46a90010bfe234c07990b31a8e0d7c79094711191351e3388f050bfe05f485981390262369c6a38d0d243e411c9678f172ade5004a31554987d248ccaa488c49aef0e8446d86711b7e3c146bb85ff11a935de1d088db076219c46df91031e0a05f41d283a901e6235480088d321663c84a3888c89a870e8446d86711b7e3c1430188d4a20736fc1d088db074e0e9449388c7076a440c6a18d7702fa4364079917b25c64c9c80582212c462322993c0f311b619c41d481a1034a47040c08183264e514c72d93b12b0d402e46383b50752402cab08d13209a043c08a8d871eca3d9caf2844d2bda0c44186932911a54b8e82390590cfe4b8c08795e4a1b3249c1d283a70742236c6df88c7076a440c6bb860311a935de46386712432411c82c867f25c6402c4648d77080a41326a1c3a90742236c8818dbf0ce2350c86c92189a8722c494388d4a1b317fc46a51039b7e0e8446d867111aa440c2ff8f04aadf0c44ab75103a2060e8446d86711b7e3772881c0f32206411c1d483a111aa400446988c7076a36fc46d8671074e0e9449390b3242e55840d081a5030606148299223269a43643018f04a42f41346d38dab1e2d440e6df83a111b619c490f4dbf8ace2312860c5dd02fa4ec43fa8f1521814b6625792d8a5bb380c70384d527e9540e27b85032a0550b6a1692c1118d45b63c7916caadf0c349945069a01a41a2b11d6231189484e464913d1cb221ec90952c38a56151c81c91dca003236c3389492a7072fcc9c15561aac2231a973c8c31d4603fc973546ba7621ff43fd88d31e42017c0b04d6ba7621ff43fd8d6aa4b30b847d9552591b60e041fe8fd2a2bb0d748ae550f80be230c2b39430a917522c4694e218efe4bf48334f45a766232a93ad2751e8a0cc270bce171c424772a80ce171c42474a7a3d13d1e8e385c8e951fd8c2647f2a7dd4fb1fc54ece9d9917108b6236aab8c483007e230a9d9d3b322e2236c17a83a11ef54ece46a93b31b3e45c446d957125322314a8085712a1e1d6ca928f1909c2438c92c946b200246f48e9950b02f20e2c469871125861ee4ab7883f25ba46dc6df88c311a2016c07a825502d2440c90b8d432511485e0f48130aadf3c947a28f472ade23729d9d17111b60e849d95571a5322314a8085712a1e1d6ca928f1922e2236c92c8f252ae2485c46483f9296e23744288f591e8a20fc437881f11a95496a9293b12002231c92981dd25322314a8084e12a1e51ac8de8d8b1d2e367c4638d83209a03cc09d4d8ba37a367c0ee8179026204cc6c5904caa4b45c446d83a12765) (ReplayFast.packedGroup 6 0x14bc77890191d3a23448b4835d06c61c246b392831cb659143f9880d1db54ede32393b6a26f07943019103226e4a0a9dbc8db11ba4edc1fc88c31de63f6289bd059226e06d29dbc8db11ba0fe49918fd89c4723543019449298a03cc46293b30ace440c71181e51d4e1adc80a9047276e23246dc922f2026477c70e93bb1d36179c7db909911a63faca3c87910ff6455c6e59225118618b44358e731c7206b40da83ed2976419c82c8d692a894266462856722063a9c80a81e528c2180c84c83ed1b1e0d947ba93792b0a396c9d892b3071608dc8999375269d426680c836911a13edea2493b3118a159c6dc910301e623547118ea7245e404c8ef8e1d2776179c74d93b711924054a6281e50c061adc90b83f3203221ac4688fb722ae234c9b98f752132230c2c79133036a396c82c954aa133234484c8d9726f25614a35838b046e4ddc8ff5157a0263fac8ab8dcb1c724892917c5bb289137668ea8f8c9b734edc46488c52766159c88180f311aa388c75390150c061adca248e031c0239bc3c794170aa63a6c2f38db91bb648942488957091a376446888c3245e234cab884b926e60a641258eb11d4a3e34906835d26e214ec688817b02ea3e2404d809f2c65489646291df1d3a40e490b836911a14ede462856711aa180c35b9047220603cc7118ea7202a0794a2494c51f0e19e4819951f203223447db835d06c64edc8ef875524494ede46293b30ace235471181e5220603cc75390150c061adc819901911a23edca62951f0cf651244ab848d08fa230c9db93e70aae3e443c88fdf1fea4ec46b353b7a892255c46188c5220603cc2b388d51c463a9c0f290150c061adc819901911a255c4a62951f06c60d7433c88c70cfe23747c390471d36376446993b70496415c9068da51cb6060c69f9560a44b23149d985672026477c3a593f527761dfc9ba8e9b0bce396496595131ff64892753c1e52a454b969fa877f25c953de8058556a89323142b394491c462352991c8c91f220bac6b98d5b00f6062c0d7932309c2154a6b9c2eb05c2237482995451cad5126462944908fa531407993b30ace440c0f295231ae6236ca7b8ea728723e047bd93b111aa51847ff909522b649348a38df91fb645a4725ce4b0bd13a9e4629449092223446b988db29ee03cc88181e52766548c24188c308fa1234a628567299e2354ab688d328c23fac75390791fa6057c9e981611b56538c7c882eb0a9e129435b9283212e376c92688c71dda46ccab1881711ba53f48f89222a0f34ecc462856701e6531488181e52a4635cca6788d31fd6236ca2488d528c253dc23e90791f22153c9d888c50ace1adc96b93f6a0f335cc46d8381276251249d988c50ace03cca62910303ca548ca6788d31fd6124446888d528c2120c461956d29ee11f42468f7b0d6e456c84b9079208e493438488c71fbe558c464818129f93a9e9d988c50ace03cca62910303ca548ca6788d31fd6236c46a946129ee3d5c7c08f7b2762056c83cc8c508fa12342b386b722b6425c8238ddb249a1c244638fdf22d223242999078a9ef180c46a4d73a89235cc6ec860311a9376646280f3220607949d995230ace1e442a78feb08fa5314462856711aa51843fd92830d6e4b5e8ad8df71bb61c247764d73918a512424888d12076234c1b48eb09acf0dac8558df922b547567c88789066a47546b38d73297551269d994c52892234c46280f322064b5c0f295230ace3fac805854f096a3a6c8098dd929ee235430194610b8a3a9c6da93b10d6e4a0c8ad8df51bf23bb296bd2d711a958860ed83b529b5547e462856722063e1c33c88c703b6548c80a83f2a5af23142b386031e09531623094c4a8932354a24836911a2079c30180f3118a4ecc2b391032a46404c8ef8e1d0ea64eec74d8f0525ae44749d88ea92999512646a860301e623142b3910303ce51842e294491186548c80a83e720324b42a24c1e70c0603cc46285672206137c9f29449202a404ca0283f32032377446886b726e618d48599563118d388e3018f04a98b53144624e15918a230c26f854f1c2a155aa7bc8c51186137c25792d91c2a3faa90bc1e508c20f9a805c5472026402c8ef5449918a4ecc2b39449095a137c24193e50aae404c805ce0b2015385680991df1c2a402e70e94069de73e4496c55859e4242caa3cc79128f158f6b1e958526b14c7e3fd87fd263e2c7c7795489a912236aa46c8d30f22523275cc6710cb6549446454db87de25041f554898f2252228e6c71909524732996c6b9265945ee74d928791a61e442a754178f1e138c2a74fbb8efe3eea881c8d52206159c4625323a6462322881c8c50742236c3389103282e1ff4079928702f20ea480088d3276246fc4618ea9124e543c26f94c10f1e1dfc8399012a2070e8446d91030ce21adc46383a111b6505c3fe83a92002234c943817901e642cc9d891bf11863aa474d87f5220619c44938603103645eca6d950f1189536e1d28f211192231c07992870742236c0bc91710ce2249c445930124da536c23091c1076a085475c900b242d505e88183a907424004469928711b645c43388927282e1e3c3bf94f711a20da416892d1270a231446182370d6e180c7438e22a9ef0e8446d8671282e1dfc3c79103075240044699287124e53dc11b88c52a3e4a1c1d088db0ce2)) (q (ReplayFast.packedGroup 6 0x159c8818ddd2c1e230c26f836901e604e41688e9b095e234c9b98f8307e61154230845b11ba487c46d95f72a5d3e0e6cc8ff0a283450446293b30ace3e0c70c8f05298a079c07991031bba04c48de91df246638743af875307d6485ca0290bf2776254490f8e9b11ba1a1c82c88d5118e4234a3d950d2002234a8a0cf831e0a03cc46293b30ace0d7c1b2914108aa118422d8ddd11ba487c46d952f8cfe45ec4645141918a4ecc2b38f831c323c14a6281e701e6440c6ee914111b6417ca9788d326b23fac6e58f5d1192570474d8f570a9e3dec7af83f9202e54042838e2511ba40b47ac4f5d918a4ecc2b38e191fd6372c29a903923be54ec8de88c322a23d7474d88c70a0653fa8a0cf05118a4ecc2b394c51bba0d941af8f831c32079c079917b1192450499188d30716057c74d805f0aae3eec4618dcb207254ea991ce19118a3fac3c885351b96153c81c8e9b2b42477a8bdcf212b0a45ec0b451419e0a23142b38ddd11aa0d941af8f831c3203cc8a088dd204e19fc99188752912234cac29143218254049e251419e0a23142b38ddd11aa0d941af8f831c32079c0799141204e19fc99188752912234cac2914321821d2428385032a763e9c46388c32b8a46fa860d0c11dbd450678288c52766159ca628ddd1f0638640f380f3228213dc28194171ca738047295417918a40e472c91df282e46f474d9150a18323149d985671d52430474d941724253b7e76f8f2924b6419a8a0cddd118e0ed4775914125d53e0e88180f303ce3a8c46284e103593c160f380f3118a440ca918f05118a159c7c194c503ce03cc88193bf118e402c70c9439237a477c919875f1b0a485c8d788d50d6e0dac46e8eaf1d6a1a2c8195439918a4ecc2b3910301e653140f38f8328723c148058e19277e231c8d086b711aa377c75791cd203637dc7ff8d672066477c23f8fdb1c962382819cddf118a4ecc2b392331c3a1d7c3a990331da64eec46484ad1fb606044619267037239cca5d4fff918a159c07994c503ce3774098500b918a4ecc2b388d105a20da4969854f0aae402c8de8ddd02614efe46293b30ace3e0ca1c94c503ce440c9df947b0c623ffcabd88d105a251fc96990e31ba6474c31991a10d6d55ee46285671c3218cc8d086b69fff23142b383692342234435b86331c314efe78288c52766159c7c181e701e6440c0da93bf11923ffc35190590d062374abd943729ca0da488e8d6711a23cc4a5985031c2b505c9dd54e5a206079c07981ad036a4efc4648d25118a4ecc2b38f831ffe4164a7288d31e0a237446a957b286e1a0c35190471c2a386480d850325520b3478990531ce6101c8fb9073102e52cca0b52a9a86e23149d985671f06079c88183e707e64aa4ad590ef076640c472b4e159e0a23149d985671f0650e40f388d105a24b4496988c31d0e38529dfc8c50ace46849df4f05918a159c8d08f049f0711847c15439a87223240f388c52766159c881915f1186137c25692db2342155c805848511a20b441b483f31f0e1ada8afc1e72206457ca1c88c9298a079c07988c50ace440c8d086b71e0a4efc8238f870cfe237485896211b4a0fcc163923305a2477c46891bd0262235496587dd035a3abc03d9057200e456ca56948f1ae2403494d4da591ba079c9758da520ae06b2b10c8dd118e079c8d79621059a4bac6d2905728ba414a858d439119223142b381e723421adc33f88dd277e231c78291030b12165c85891af2466410c77850b1918a159c7de8ef1a20623142b380f311aa1adc33f88dd277e231c7c3904703ce3abc77888d321623c347e5922320ae414c0c281b89de34ecca6288c50ace4efc35b867f1f0e411c78281e7220654b477892eb28d950e6a1c862b0b1216542cb91a1118623149d985671e0a118435b9047298a51ec0f380f322062354757937b11ba3f8cafd8f0d11a2234cb0784b52a123d84965947522254dee46a8eaf03ce55eca9695e911a642c49bd8f0d116a3f2c8fb4f0da03642ac46882d125a14dee82b937b20a550e60f380f3220606b4a1c81b4a9ef53dc2a74f839f063c12a1cd4391fff23142b38fff11a950e60c088c70312349475181e7118a159c881904720b21a0c46e845529ca234cabd94391e1a101420393591e260fcc1d993329e1b416446e8683208e34940f391031e1a0ecc6d79333a6663fe26d7d05911ba11543418685208e349475188c52766159c166923305a23c4c82991df23a6234473991f71b5e41cc6c294170bca3f6c46a881720353fe622a8ea303ce23149d9856722063fe41f390e321de414c72b8e7322ee4b1c3c79417106e17948ff517790da1d6c8bb8334a1df3a8c4628e6f0106230c25692db0aae4eec3bf8e9d21de121ca734ff988aa23149d9856706d60da47fc917711aa2344385951b066a38648298503296639bc9dd4f0d91ba11547869053059a46841f9836b06ca50dcabf543991ba11541fc9439086e0dfc1c293591cb60ec487383f2aaf7236c1fc94391ef5539646e8455118a4ecc2b3952d29c94c8e33f86b6a9cb411c88188dd29ca236c07988c52766159c1fc8f7b1f2235cc96c8d5b0316230ca5d9323037219e4abd54c5a206531471194cf11a62354301944901e623149d985671f0a1adc0f28ea7208e518480a8feb1bb644dc9db88c91f0e19ec819951f0a6a) (ReplayFast.packedGroup 6 0x36ec384871311c246cc2d4920f20a2470476491f50c3a027c68c9264ac57235446987fb1ae6445cb1b89692bde33a407986750ce2199446491eb118e232c835846103ca47a4106909f01920344a5c86771fba337c5dc962b11a2448c1b494b917222c7c46492e91d2a2d7c5b58b73233646547b691811f5a3efc5fc919f14f2231c46290b714a23b7477290af27522c548c38b67233a465c740938322fa234480a8c1d11a60f9c1f483a7074a4e74aba908702d23e2497b5087972223249748e9516d6466c8ca8f6d23023eb47df919f118a42dc5288edd1dca4ea458a918716ce46748cb8e8115c605340f88f21210e297c6cc8bed258a2ffcad78afb162656345b191a9234a3aec09e91bd006e587caf98c8d1dfd3e265fc88d11192059c8fa809f1f12421c1dc8bed1cb62ffc6d08c1718163ee46ae5575918e23148e0957520a243dc3ec90730b6252926aecbf911a252e446491f5013e02747c49087262a35b45f68bff18223f048d18d5d19223234b0f8327237a48429cec8c91b0235fc9ce9393028e06247918e9b23ea592c2aa809d072a3e247448d6d245a006c00c8f7eac57231470c95031c6658dc2aa93b127c54ef67198e310aaa127c25391b311a941ae33886650cee232433a91eb12d2232c83593bd118a58ac48a9319106e221c89a52b580a24ad289ac3a91196079443591e91fba436c9f2913529694c6633888cb2c56245433b93bd0cca23248f588c7118a41ac4b481e523d23f7446a87df10de1d5498c957121364bc46b59209118603cc2889465217955c633a86710cca23248f589690cee436c07994b5836a47040f594b525ee05a298cc6750ce2199446491eb118e21bc3af88d10e961d5491988cb03ca47a4835888d25fa4c6483990f52876404c90491c1090616cc2d79571118603cc7a791ed036a09541ec8fecac5719c484f53bd918a19d433888cb03c603cc8358665119247ac46393bd122a53d47ee962b036e3a8c97090131c3246f4468836902614b8675186711196078c33b80f312d242f474d946522a2230c8de803b1faa4b82b15c8c70ce2232c0f1867701e625a433288c9238207ac95290b302ce05a446993b11d3642f474c90db1d9e109cb1550bd8aaa38cc8398e9d0eaa20dc845886ea77b19c484fc8cb08c2531a835d4b90ce24312977c8cb225a4bbc48a91e8a8cb19944648671119623744628e9b093e129c46a946502f2078c8a891bd23be1d548f588c720e613f427d8873236641ac84f879b2779519646a8665119219c446588dd118a4f943ef875528ca05e475491eb217a456c4638df910263e8aa32c8dd02fa17dc8f588c720e613f427d8873236623843cd906aa3d7232c0eb820b22b224548f54f859f0a519446281d929823e14751947911a63ddc859946503b253dc46e88c523be404c3aa874b1c2638547b596191c724ec41c4921504160604afb8f930efe58228d8d1e9122a46c290ac8c9227a21d476f8d731b9e20d490a4f77a8ca07647c28ea328f2234ca7b88dd118a232c7bb953b204e234446490b3028e053c944955723be404c3a58e151c7248e446a4f85918a05f40bc8f84a8cb53dc46e88c728ca05e446294f711ba231ca328ea321c6384c80981e3298153dea7b8eb9119538e646995c51ed554eea9d88c4a9ef53dc463817908b23ae46ee55f7918e3a8ca3c88d3118a154c2a796191ed64ec4afb906723fe445c71c83a910724bec94a874b0a0e4f9493954f783c63a8ca7b947911a6231487180f302f2384c8098e190906121c74388d122a20d841b38e9b22c245ec98088c89c2745b470a85532c323dac9d895f71c26419aa7bc671119605e4a7b509b87520e8484d54f78ce2199446488cb08b2078c7ee4ddd919608540eb91e8a4c738046ff88c52876477a845d1bd06d6170c09852d5a54a2372707c4b51c1d51362ff88d49f33159c4624e339c6638e47ac5619aa3a3dae74d84ad02bd35ce46d8f2912d2426a8e7ca6125f2297aafbc8370f1e47faad2c77f2b494096461858b20493bfe5f88be918063bfa825d4a9209558b67d4962d11b9509e9ac94271cb552ae1728436a67b3e4479288911ef547f64648dd527ea1dfc72c4dd5919237548a1913d23f9506e9f19477895e51daa7ac8cb02f247a26cdc2f91cad53fe8e081b4a723395ca5d818f2721371e4648e071b8e53fa98cd319118d411e4698299208d4d7e0a78147118a41cc80992c71c3246f491988d105324a2409b935f1fda366c1248f20a8771354a1d553b8ebe54ea7f2c2ef1fc9411e46982ef1fe954c6a5d88c29d73450488186710cda236c22d94cf1d72196c4648669118a159c0f380f326ae54c4a919133036a231c9ac91c11a4a411ca7a941b070e235472d8fc911ba4cf48888d9920a204e42da94ab202a2344afb90bea67b0fcca6d9015267a04e27e4c8db08b60ec47e491cea08f236c22d90470d0e35cc7b555f7a22247049ac88c7118a03cc88181e72a46234c46d856728364ec41c38e5b0762366446e9239027204f4afb96191f3242f401d8db109f61c2440988c31dda23149d9856721c6234ca60944d202642443aa886d1cb23d7c96a92c90aaa38e484592630d063d62a0dd41b23c5450646293b30ace03cca6281e7228223441b48ddd0262583c8de88c309be53dc9d988c522822344a6281e71e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x3bac464940b22873964a1d914323a5541ea8388c4a6ef2314a5c878f0efe1f74437937711ba0854463950790aa50ec9635377a25a2314a5c878f0efe4bbc42788511cb250ec4638e1904164ddaae6c1e51d72479aa88c4852a2257328e8d1d111a21d7c46251d181e647429bbd1b5228547463c888d303ca4bbc8e893771d36057c1c58f292a0e46d4aa888c6aa0f3ae48f453778efe48cc9bb9507118a50eca5c81e50f1e4ed49778dd30aae44f44648eb921e947468e8877f24664ddca8388c5287650d4a5c81e50f1e4ed497791d51ba638542ab913d25f22324a26945721ea08cc9159229280657a446e544da89a41548ac912d041e4b528eac79111a60a6474d84ad1186092c01d91d51f19474691993772a0e2314a1a94b923a245b4a0388c31f221e444698299118e07949778ff51e5246d475c91e8a80f4bbc3c888d3118a1dfca1d93b51c2a3a6c8b688c70f1e501c081829925ce07947c884ad2a6a3e1492781b707124c24a7c94c523d14746081877f118a50ec9bb94b903ca404ca6081030f22234c14c88c3049600fc7c6805f23ab230c3c891d523a14b9e9738f69118a1384a5c81e50f1e1dfc9da922123a64b1c4638eb909c21e3c97791e923d646d47ad91fca4434b9c7b488c509c2034406494b903ca1e3c3bf93b525de48cca8394351cb2234491086311b9e18343098dd32026231c4648e9b22b2542c35b860301e65682910c7891f221e444698299066a231427081e50f1e1dfc9da92ef020648847a691e92a161adc85986032472053c0a6935f118e40ac7d295c51aa609248eb52218c42040c3c48f910f22234c14c83350f1e1dfc72c8e6b25de23248fe913d10ea155c91088dd1d36178495f90532166057c12394f7028a0e24760859b1e294b9e0f2912d1d7247a27b4c1e51ed223247a682449ed30794122878f0efe44b47b488c70c124b9c70392a311894b9e9738f69118e3d3489681e50f22234c3c7877f2a9e2244aa888d11f323b5a7b4cf4d225a07943c7877f0f123e4497791b51ed249ec7ca8dd51cb149ee46e9165109e502c437927b254d4b9e0f291e6a76b45c423081e5019a05e48f35551a5de524c46980f308c22314a87916d053250c4aa888c32c6e00ec12593b525ce38648e992331bb1554623088c52862543c8b680f303ca137ca609012a863159c699550fa5de524c46991ff1d5235ac461950f1a6650c28a7c38b05de453c21b5385918a4e148b695509ddb13f427d8eecac6f017ca4988d2a5df41ac33a9298a9ef020ca7b88c2a0d719c433288c9119641ac46e820f08b20794a7a4ff591a60e2c7fa506b8ce2232c0bc8671119641ac0f192eea0d703cc33a86711196199446491eb118e41ac23088c503ca47a442d86772c6e3a8c86d943b1f1e06dc1d4887303d6059c9d88d72ac6f19c433288c923d6231c465906b10a219dc84f94b9222258dc23081e5119242cc0a39121202a4c141f45121a166051c9829121206e2342b1bc6750ce2232c33288c923d6231c835885108c22944462909f297219dc0f28fdd19be216c8888b7316be25a49748b91163e2ee44698c1d2c6e2bc489088d120122354a46870f206e0dac1b2835f272a3c8490e8169100e22ac4598e9b19064cdc2aa91bb191a42a435c86bb1ba2473ca16936b1d0a39b4ab990c719d2448a81bc8c5026240dc99250098ff62352b1bd6370ff62352b1bc6770ce2199446491eb118e2144465846103ca47a4888909f297240541f483ed07520e84b1b900912d235cc88b88ab11aa23248fa8f2106ba3bec86451f5918a05a48fa8e9b215643242aa85f71b861c24299852722d2238427e9012ac6f07ac0b393b111aa35cc45590c90e1e0da4468506b8cea19c433288c923d6231c4b486771772232c83581e508c2427c8f48fdd2972034410688c501e62354b1b83a91132221c44990db036a33a48498f59238207ac403880b20a242cc0b48e4511a63a6c9648ed51a6e398276ac8c903d605a474d90b311a607bc4628cdf16be29e45c88ed511a24ad47e7563791aa03cc33a86710cca23248f588cb118a0794b1b8ea309be138c26a8f8f036e230c8e08d6b231e35cab1bc0f30cea19c4465906b08c2199446481e523d2083484f80c901a252e433b8fdd23d62dcc4638b5f12d22ee4b1b95ef2166051c0a781eb036a06dc1d295852c564d640988139237a36648ef923307d158ae58f88c914f22314859958519d2337c85790152c563ac41f491df20260ee427e84fb09ee4ef481c88d117f2421c89153bd9ce64ef4a98562b919242cc0a39304ac6f11840f283a127d244cc8e081eb20a2059c8638f1f202a43caaf7c8d511a61fec07986750ce2232c8358461118a199446481e523d2083484f80d1297219dc7ee8cdf23d62d7c4b48a7917222ee467495ef1ae658dc88b962b1daa2344a45870f11864ad40da83a7074a4cb40a3814f1e424d6409881392a22366481b91dea65b234c0b48e9b0aaa4cb48dd52b5a56a234c3878af1183a231c46290b714a23b747728b7325d22c7c8e081eb03da41440b48a5f1d364b148dd86bb262204eca88803523be57cc8918759191a3a0a76ac8c911a60b44a7493d128fe0da476a88c31b320e9409884af1e4234342aa88c7118a230ca6091df11a62324b2090912026507c28184fd20e61b2c79991bb1bd6) (ReplayFast.packedGroup 6 0x1d2427b9217272a57049d88e9b21513c6646988c523a63c6482185031ebe04c48a894bf272a3a6c46893b1215342a42aa50b39f9a07cc8595393a5de236c1d093931d72232c0bc8eb9118a232c9f2820b118e4bbc46d845d03ca39cc7c78625041e2374a308f0f118619cca76861f0c4e4f3482f88d30c52549407994c729723adc80a88d12ada3f6473a8f231cda4ec48a553cd91960794463817d298e436c75b85b311a24144888885127994e4e75c88cb27ca082c463820f11ba231497788db08ba07947398f8f0c52518482f88d30e1e23441688fd90c4a549407986731cea06240dc8f0f2726230a787cd331e1d4e4e38788d105a2403446588d102f24e4c1b492b09ceb396c863956d1cea230c367949a9fb30d74879952710dd3e3e7398eb91196079497788db27ca117407993e922663e3c0f794c71fa605f49d890c728c23f648ad915d295d39ce75c88cb03ca4bbc46d93e508ba03cc73993c727d244cc0f790c71fa54f1e3138eb91196079497788db118a4f94105845d24664f1ca92820f11ba53b482f88d324b244ec7388d5b0f6a1eb43ad89630e9e4f5c3d883ed07ce2344888936d1e163d6479f91492042510471a817d2b264e4a6add2ef1d72232c46d88c527ca082c463845d24b244ec6ad8d571ce2417c46986270c3e39cc91981e529da03cc64692e927a63dec9d890c703e607bc0dc92a507da49a4888822f240643dc2d284f70ce6489c7af93932916005c46152a59e4a48cc10788dd0416231ca7688c50eaa21947a092a5296e455470485131022204c93a80cd1dda4b22974d2ef11b63ae446588c527ca082c463845d20be234c313861f041e2374a768f9105ea4ba44328f41254a38c471985131022204c7768554a5d33ae45dc92ef11b60bd432f8b9111964f941058b7325d219cc58f8e95118e294446290b71dba29e47729365162a461c5b6919b232a3db48c08fab1f7e42bc571845d24b244ec6ad8d57262a39c482f8c1d11a6187c0f29233041e53b46758cdf07da44446b690f717c6144c28a8bf1232644ac4688bf70ea6577c60191cf235a45f460a92c51f72508c589958d16d246748cb8e8117da2ffc6088fc1234632448c89122a917522c89588d0a4b3496446d513b81e63ae446581e525de4f9446d88c5041611747ec81b920be234c3149233041e53b4a5d88c32276520c468912b11ba21949fc94c31e8139ce9198eb91196079497788db118a4f94105845d041e2374a7680f321e61d7c43288d122ba417c4698fd9036a06e49fc8f411ce638c4a5d94fa9fb3236c0c581ef1fb20bac1708e56a7cb3ae446592ef11b61174a7a4f8fa9724bbca928eb91196079446d83a1118a4fa47c7913303163a8c9f291df1186124404188d12ada396c8ae8e5705c23eca824d049036a47049014d918262364409d542395f22bec57890af2b5d4e3e2708ea309be4e3a81dd2332076508a8ffc8db2b9a47fa9adc177043247a29c1d38311a6230c01a803926b630547dc91bd177242dc07c8af11f52427c09c94b92bbe2d7c5b191a9234a3aec5f78d7b2bba4d6477e954d2bc5577e270953fa3be54fc809540b84360324a0555779d722ee45b988cb041e2e3c46390b714a22324abb9365285e577c8c08fab1f7e2c54578937714f24df49628ee315f22c4c77b8b6d233646547b6919f02f2235475c8bb91196083c5c78b73118e42dc52888c92aee4d94a178b1515e24ddc53c937d258a3b8c57c8b131dee2b6cad7911b1dea2da48ce91971d0240fc9728cdf2bbe2db48cd91951eda54b460f88d30436086446180f907523ea422a8ccb12420d941b592ef0276427c068933f29fe4144961911121c20fb418d8325191a359c67491151cd23f7c7cb88850aa53f7e46492ef0a4a3f7c9f785f51cce481c40c8f8a9cd339a4768914516ca46a48d28ebb2316463466288171985359e46488d50ffa4bbc44488971f2e481c2a785250bb6359c9f754ff8c1253faadcc4df2b714b9646392ef21c620dc97252c391aa1ff446492c329223ad429293eea81705e41225143919605e48f4538183de3f626afc38126b2431c22d92ef1ef60b840f3935725de3dec6af80f3036a349472b83b91e260fca86dd4b923bd3cbe7c88f2ea92b20f4a4a5369a9764da27e6cfcd11b54e369c691dea207440c86d536da2ba4db29bbd377019a4e02775ce9b2bcd4dde9bb88db27663fa44655377a2e2232c230937722e205e44655377a2e2232c0f29034aa0f13844624fe982f207a47f454bf83d252fa961c8c90d22514a716c5431c5943c687888d4ab4b569446d4f2991b64bbc794505d91b64bbc82e51ff91b64bbc8ff506791b64bbc83351fda5de47f2716ce2d258543c62dc90f09fcb3f9446d55a5a5de5692984d2ef261153d60f394f4aa5b4bbca965491a5de52428a6d2ef2299514e97794529d33079c74c51d1a5de22a2a31d2ef28c54e069d988caaaef3b74abb506ba0d6236a9b2d36527024ea2ae6d5cd23a20794a8388d126ee3ae48f45507ab9a52e48e881e52a0e3ae48f45507918a07943c7877f2a0e1f7c77588c722da4b1ca1189552c1e230a775d12d0f22234c3c482990f1e1dfc7c892ef041646d477588c92286502c1688334a287450c4625507a25a1e444698789053223143c7877f1f224bbc43782d1066a541c463820b236a)) (q (ReplayFast.packedGroup 6 0x433a79fd171118a231c46e84e108ba0f9c7bd90e31f2215547198f3f1e825284a8355bbab76059c1ce949ca4bf0e2c177925f2a0a56eaa8dc8dd03d23ae422e9143225a3fa419293f12a361ebca9388d31eb23c947f2530ba2e20e841af81e91d7211748a1912d1fd252e40bc88c5271e4c2c9198fd507ce44441d883bb286a1d5446e88c711aa35f44688e331c6220444098e270aa615549778e9b299e44ac4698f59283612ac2528eed0f3a547485692089c4f4cf47138f58a61707a41d088c5271e3ae47f494b908ba05e498580f306be40546cc94a2a02b0d7c1f99043202a3642985c1e9074223149c7835f1d7211748a1912d1fd252e40bc80f327d2470482883ef07e60b444689019206d414688881bf1b32414409c85b723bd35e674d84b502d152a61d080f32be206d475181eb1f923a6c0b4816b096a52a26bec8c7118a41cc1af8d7d1af24b1c80991bd261616dc86595c6a70307a475c845d228603cc22e938127d144ae8b88d7f22563c9475c8fe9297207a422e914302f2548470393e311ba03cc797838b070e0e044698fcd1ef60c7cae081690ce6390aae0d4b902ba3c84ae090f307e636646cb813d027246f47de948321e2525c46186cf06423c0a7e6d1710416231c22e81e910e654b47a695c107ce48cc9634f2f81e63ae40bc8d7f1e4a3fa4a5c845d02be10dc3398f2e9c0f45c44648eb91fd252e46bf865f0aa61924325912b27ea39c47028e0727ce3c940f4845d228644b40bc80f32c32230c7e688d3283612d41c38381288e06e4a5d88c528a60da4468903905c23dec8da92c7118d514e07981791afe3ae47f494b908ba07a4a298ff11abe528aa29c0f308ba3c94a2982e11ef5511e07981691a82579c9ac9447118e4134a138fbd0279511e32f81c1288e3c7c2db85b1271a18c2a29cd7f1192197c0f48eb908ba450c8968fe9297205e444491b528a623741d894470c6216c4a704fcd9e4a0e2c17784369aff44ac7928eb91fd252e40f4845d228605e41d080f3267a57c40da8d251f923a6c6bf84b511a623141c58fcd02d652ac0f58e7125313f268b893e70a9e4e4c4644d5f8e9650126bfd171074257c40bc80f308ba4cf475c8fe9297207a40da914302d207ac46493e72c32230c8958f252bce35fc0af835f1abe4fd4692912d1a623f248da88c71d86438c1d894daa25745c479281e91d7211748a1912d1fd234c4a5c81792256412c1d095211bfe4bbc44491b50a9e46dc74d80f32c32230c9e493f302d2380c46993e91dc24f6caf38ec311a20d7c1d8959ca793117425a88d307160bbc21b4e0382f258644618e9b29724fcc46986f32086436c8a8908b0b7e456a6ffd17108ba3c9482583a1225637fc7018eb91fd252e49e48fcd1ef60e1c46980f311aa3804461931d1eae383c7e488c502f23ae47f494b903d239bc7f894a306d60da4468870f0d7247148de849122a1528e821813c9cdf230c22e904b1cde3ae47f481e906be528c8db93db27c2234401d912722b9528e22e831f29453f260bc816908ba3dec0f48eb9228644b47f48d3127d23b84af3835f05c20c7c7e4936907e60ef4761515d88ba07a48ae82e11cad4c768b8845d1e4a412c1d093c91d7203cc7f494b902f24e4c46486630cbe4f9c9f48e9b2bce35fc6af4e01a2e2234c7008dff1d723fa4a5c84af263a4f9c9c988c8a09737fc7018f910f1e3d7c82553f387164fca895ce011c06117491988c520721d5446883a1225534e669e8d3902755636ac68ef5163e50bc88d4f6ba2e2231446d888b1eb61ff49d8878903ca41ac6b588c31ed6120c8094f6ba2e223147ad8f91225a03cc7b594c10aae4774716923322ca234495f94bf006e345aa74d01523be46f407981309c1745c446493f5110a47f2943d1711d36017c9434fd5a4660fcc1f683691fa94eeea6091bd2ab6230aa8ed51d28ee12d4461803b22a138768b890131c3a4eec705854ea68345c40d6815f1d464d026cdd2330752444442f83eca95710dca558d9aa8bf3ef407a81dd28bd538609891bd29c253a44688fbd23be40dc9198f44ab8f48fcae3835f27b93c668398e18aa0f45c4a838f189def116c82f4fe99fd2232a7a2c94f07d54ece53c9171a2e2236c9d98f44a61748cc28a930aa2f3364409d8d3d218d49b601d813ca76703349d95523a22221441f753b3a7663fa279ec4832025411e469838b208d52564349494a71b4e348095171a2e2232c0bc9171119603348b888cb08c207948f35311a6223cf491f529991924a64977952327e93ab6462938f23d23d6c8e953e39196083c22991e8a283231446a883925321e4497792d9118603e40f38835106e0ea43fd9141119605e40da938f238254b42a9854f1d364f8c0b491b1225a07ac464913d21c6231c75691b5070e49b28d8c8cb02f2079c8d85141a5de45026c0c17d1afe36048bc81e7027a34f40da5187a30e3bdc58f942f16254b4e46882d106d24b4a7e9c89b2b9955b6ab688c2a727235475c88cb01e6079c97788db07421174a7a939327d244cc0f78d5f1fa54e4e75c939303ce03cc97788db0742232c22e952529ea34cc30f8627118a18a40bc8fdd22b2231ca7686732166234c81a8f192c1e234470c95030efa485ab07d23311ba231c0f393d12c1e44ac4618851250a1d547a15217a46623141d08e190ebe) (ReplayFast.packedGroup 6 0xf9c91994e8a0bf07a4462905f1fd2235282fc3a1271d3fa61d091711d723fa4a5c905f25ce3faca8d88c5261607a422e9143225a05e499e854f25b23a6ca3b941b096a35e4461912b070e0e048638ff12b7e052c6c088c9240e182446394a306d2517ca3f54a3918a52e40f488d1255e528c1b590430d72471424893baa0872314957853520854cf6973905f2a3623149858eb91fd252e40f4845d228605e47c88791267a257c3c6877d1ef63e046cf93b1070e431c9ee93811d3a23446e3820b1e32231a6e3d17111a252e4462912d1b8e40e4809836b253a230c821d4b9258e410c75b955b118d404ea5c90131d6e491274ed17127024c2c22e8f9125ce1e447c08f7b1b3e4f74863838727621df43c68eb91fd252e482f8feb2a3623140f49143225a05e41b4947f20263a74a2f90d2a70345c4985845d1f224b9c3c88f811ef6367c9ee90c727621df43c6895f267a3ae47f494b920be3faca8d88c503d2450c896817927024a549f488c91b8e231c809907306d2234481c91191c5a46f48bc52e7a0be23140f48eb908ba450c8968fe9297205e4469838b25ce35fc1d080f327d24704a548f9121da3e0421b878f113607bcae688c91f2e3fcc89e88d10e923ab2a54d17101e60e842a794a92682178c90352e791a60e2c82f930b1d723fa4a5c81e908ba05e41d092e722c244ac70b88c7299e0bbc21b954123a2211c8b255418ffa5504a004e17a2c2385ca6788471d52474270bd4cf1d72450c89681791c2e23448a79171225a4b1c70291fd1e9a51fa70bd171118a0e2c70c82ef0a0610dc8fe83fd03e64f740b552e7918a3ae47f494b908ba05e47c8933d21da3e043c792e71fe623448b288c722da386270dce1b1c2e4f148ee4e1b9c2e386c7ac5165a2e223140f48eb908ba450c8968fe92972085410591fd23f645948e9505f9d723fa4a5c845d02f2417c469917107164bbc1d080f3272650844648f910cc64c3c9f3505fa5de117482f83a126163ae47f494b903d211748a1817928663f24863935320c93f26a0d8fc8a0cb45c446394332a3623149858eb91fd252e422e817903d24ec41c38381218e4f746c0865f0ce623247908d79237615548328e3727c63d0446e86b91c1a2344a8394a128fd36069f48fc91a8235e27a0d30b07024f7486393b1118e546c46281e91d7211748a1912d1fd252e40bc907320260da470c88d0a8674bbca8d88c5261607a475c845d228644b47f494b902f23e443c6877d1f024ec41c090c727ba4d4c463907320260da470c88d0a0272314463907303d2404c1f39233207650cc8ef5013918a231c83992c7202621b44328f41237a36048ad535384164d4c94a551ba2e223149858eb91fd252e422e817903d24034a8d83a101e63a9caf893e91afe49e446883691d424bbc9c988c90cc6579c74d93e71f224f4ca1090c711a60b4494a8d3d0f1a1df495888c727a241cc79e88c29d4345c40f4845d1d723fa4a5c951b074223140798ea727d235fc93c88d106d247049859143225a05e475088d31fd60b44a3f83f3222206fc46390e321ee372c7af8e0f1dd6153a750c38b03d2117475c8fe92972546c1d088c501e63a9c9f48d7f24f223447508369261605e4a66947f208e43b47e95279a382231475c9143225a49e438c870f0e16234ca6682ef25de10dc0f788c91f2e481c29292af23be121423f88c327de4fcaa8dd00d26163ae47f494b903d2546c8ed8ef711a249e438788d305de2314270817901e65864461805f203e416c0b58dad1cb634eca5192330ebe42fab0cc8c509c21214b0c8e1d25713bde8b88ef723b611740f482d124d6546c46284e126163ae47f494b902f203cc9f8854f208e5864ab653f182f24fc2823d1710a9e586446190470e1e4b4a9f8c45d113657341d08ff29def476ca8d88c509c2403498581e91d7211747f494b902f23bdc9f8870f11a20b447ad838707024f749698f9107420cd47368f7aa5a745c4468854f25b23a6c96988c31fe249b2736d171261607a40bc845d1d72450c7f494b9225a546c8ed8ef70e1e23447ad90c71cda0e041c382d1118a13847f58f25083a10eca3f83f311ba444484e8e33103a20847f19495250a21bc461945f1e813d6e8b888c509c2506c2a78f9127a53bde77b88d2a3b70da4468870f11a63bdc0f4845d1d72450c7f4900d2a360da446892790e1e476c463820b297246d48b888c509c244b470c8f5b23fa1d4c931878f108e1b5c8db51db91a60bbc1b488d106ca2314270930b03d23ae422e9143225a3fa4a5c81791c323bdc8b6916123b60e8421b912b1b524f749ac816b02963c84925551ba01a4c2c0f48eb908ba450c0bc92ef0cbe19cc46493e30416231ca8d925f11a61c3c468836902f2117475c81e92286197c464820b118e478c46882d127c62374a9395baa3c74bbc32f88c907020ff41d091e2ab7745c446882d102f2117498592ef0ce6197c464925f11a623140f48eb92286082c9f184e1225a3fa4a5c93dd2b760e1c8638f212b7e35e479f8f25083a10847ac83e7066a4b247a08d309e7f05e498593dd08ba4bbc339865f1192497c46981e91d72450cadd83871e4235e446882d104164f8c7f4912d29720e8479f4d3191a20b4475c8fe901a2231427081e908ba450c69894b902f2436c78894c1242204f44618d5500a2))) (q (q (ReplayFast.packedGroup 6 0x417c46d8e99118a03cc75181e9036e470481791e9225a4534464935709be230c6b5907f11ba08544638ecf08c247fc66f8ce921c244549ad943b1ce2135486280c901a234cc6468b8f20ba445c81d962d201a55e488890f6a01b403446e88c3118a4d5c1d383a5036e0da41af83c511a240e4387911911a6017c8188d0f27223504b0d562d9d4603cc9ab90c5118a137c46188c71d9e40ec5b9937d14a2138cac492c5074e58b4a1d84d5074a06dc5af929f06d20f14468941d20724ecc1b48bf717724df48928ee51dc63a3ca118b17230e2d9c8ce91971d022fb45ff963d16262344665958116da466c8ca8f6d223e3eac7df8bf3232623744618a51118a34cc88c8af11b3a3a6c02f88d323761aec98395db231a56bc77f958d265d36769d98af126fa44947728ee3284658f4589836911a2332c1af836b17723a3c58b9581230e2db48cd91951eda23746878d4102d636749ac93171a8a34f469c95af2416563460f93829b3b23746ce838323e634b44694d4191ba35049a68e5b23e6054ca2c529f9d4606dc8e09579222243da81dc8dd074a0f5c18d83c7207647cc09c929f1b4e0e5c6ce8d4d00a205aa8f3d4cb09c223129c7d4cb03d223149c783a923ce2352817d1e929963a8c0f488c509c240bc8e0938f07521354271820b041e2374896905f2b4a460a881d4cb03d2440c46251e9a99605e40f4846123d2440c46254cba2e2417ca6588d511b63774a1888c910ea3ca49868eb908c205e469991b11d5235ac8628e9b1a3e230c0648f6b260137768b8905f11b6532c46a88c51d7250c4464846120d605e40f488dd01e6377469991b1218a502c9ad88c71c0a0344919831b061a10fcaa888d1250e54fc75491ff07da0e9c8298e6b2072477cadc91bd118604ec82b93fcaaa3236c0bc9550a46748cca65817911aa118482f88db1d7223746ee88c72aa22342919c17908c2417ca658eb911ba377469981e92862232407991b1246638648b888c71c0a54fc89688c520d6236c8b684f720e641742a99039222e4d1432491df236e47cc8de86c122224e8c09d553f918a1244a9f5233a2e2417ca1888c911b6532c46a88c51d7211846998e0502f223746ee88c7236203cc8f3906b03d210f491994c1066a3e44a8754c182f2417c46d8461118a3ae469988dd1bba231ca60879122da234c14c8e1911a14a1e8b888c51d364a1c2ab88c3255e56e2a60c8d502f2417c46d84612996543c4625233a2e2231491982d123be23448de94c1092240dc461813b06ca4a1c6d3951302d654b46ce88d326b234fc906943d258d38168b8906b11b6381472951e788c2417c46d81790f12543aa18d17108c207a40bc905f11b6532c46a88c52862231c83580f323ce23441b482d12926234c96888c329824e14a87543184163ae48f451e7a3ce532c82f846111aa236c0bc88c52a1e50c43c7877f258d479e46294cb20be11840bc81e91d721d4c8f38fdd29722374ad290731c31532e079917103d2417c46a8461299639040bc88db118a3ae48f4820b118e3f7489691e729720ea483593b128fe2344a1a8d9124661d243a9955907ce43cc9b38365272a3c84a96816b11a63a6c94391610efe221472c902526d5364646295b923be230c8de8491250e04c46c8816b06ca3c82a1ad1712972231483588db286a218441b8e19258e45b47198552a8ff07a482f88d508c2532c720817911b63ae48f4820b118e3f7446e912d23ce0ea41b482d128fe548c93583f310d64d9c82490db237a4c429d8d171299605e40f4846120be236c75c91e90416231c7ee88dd23ce52e41d4906b27624bf4468947f106e21acb0392c6a5fb45c49d8817903d2417c46d8eb923d2082c46391e729720ea483592fd036a44cc46987910a9e07ac6bc513383d206d48e0913302f23ae48f4912d23ce52e41c18389280a4d6472d94352032414481b52fd918a236c4238e1922da41cc97e9066a80b44cc0da93591cb647041f7940520a139068b8817911b6231475c91e90416231c8f394b9075241ac41a88431c823fcc4688e2120e63862a65c8c522e24ecc464937d224a3b945c783a908c2417c83588db02f207a475c8bb929962d7c0798d3329ea43140d681b5225a294469291c122824b046ee9309236a06f40e081bf27522b8c292852b0a5e481c51c8b75258a56bc57d8b17230e56045b68b67233646748ca91971eda3a047898861106e3d1c7ac4f13a2e2417c46d88d51d722ee488f8b8f1f563efc5f99193119211848358ce903d2337c7f983ef07da2344b1e82cd064a3c4c70d912316264c54646931f1dbd45068b888c7299603cc1d481e9036a470482f88db08c23ae4a7a912d229a05e46999141119241ac6d891d322da41cc2a7855322c2210c41b938d1fe646f4a608dc1211623445fb84912a22454491f8365258639e4abb88dca3a7474c6cd90f6a997417c46d88c90752118441c88471fe62344a6591fb118e38648b8906b11b645b428193f4a3f7532c1d4846120be236c41c8ff311a23ae470c91b122e2236c423906b225a47ec7054e1b91ba386c23f848f236653646f95141a2e2232423088d520be41ac46d81e911a645041b2836906be2344a4688c322e203d43c883a902f250c42a9952d25ba4a1c29a8ffb036a5214991514188c250c482f88db075211840bc81e92282) (ReplayFast.packedGroup 2 0x135486280c901a24d5c1d383a508c234cc5dc8b5f223e32345c7906b19d235ac8ff8cdf20fe2374870935b042a44544638b731d9e508c7d58b17230e3efcac08b6d16ce466c8ce9195232e3db47408bf3232641743c888d32c6e518c91e903b11a240e488c929f078a40346ce505da9964e3c8f3910302f2)) (q (ReplayFast.packedGroup 1 0x40bc464937d224a3b949c791e7220605e482f88db29963a6452888c509c603cc75181e9036e47048f4912d229a56249628ee31d1e50ec73884df1186) (ReplayFast.packedGroup 0 0x1d72232c46a91712766))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000000000000010000002000000002010002000000001020220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000000010000002000000002010002000000001020220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000000000000010000002000000002010002000000001020220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 53, 60, 97, 112, 121, 157, 184, 256] 0x10000000000000000010000002000000002010002000000001020220001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
