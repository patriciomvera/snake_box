import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x130830)) (leaf 0x17a2b45588d)) (.fork (leaf 0xc217c2e821) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17aeee2a4)) (leaf 0x1d636c6584b)) (.fork (leaf 0x13623c4688b) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12d653278)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfa1e43a855) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1ba2f44e895) (leaf 0xd85a9350))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x11662526c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe21a424829) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16e2644b887) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1458da)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1fa1f43683d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1ca2b452885) (leaf 0xecdd23a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x10c611266)) (leaf 0x1e22c456891)) (.fork (leaf 0xda1a432863) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2bf)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x13866927e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1f21e43a859) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1d2394718a5)) (.fork (leaf 0x1822844c891) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x122e3e272)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3846e8db)) (.fork (leaf 0x13a26c4988b) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x15eeb6294)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x18a23444885) (leaf 0x13225444885))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1d22a444829) (leaf 0xf6de625a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 29 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(start h 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 38 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 49 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x107607262)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1c218428821) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1887092ac)) (leaf 0x1a233c6588f)) (.fork (leaf 0x19a27446885) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x13e8cc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ee1e43b837) (leaf 0x43))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023846e861)) (.fork (leaf 0x17e27c4b88f) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11d633270)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f47687d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1b23244c859)) (.fork (leaf 0x1b22644b889) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x153ea028e)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15229c52889) (leaf 0xf1ddc3b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x111e1c268)) (leaf 0x10d1b3)) (.fork (leaf 0xee19c31847) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x16a2644a885) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x141e7c284)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10317b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c62cc51883) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x128e4a276)) (leaf 0x1f22e44c839)) (.fork (leaf 0x1e21c437831) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x16ced229c)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1e23bc76871)) (.fork (leaf 0x1d62ec568ab) (leaf 0xfb5ef25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 61 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 31 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 46 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 34 4 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 53 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x131832)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21742c851) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x181efc2a8)) (leaf 0x1da3346288d)) (.fork (leaf 0x15a2744688b) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12fe584ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x10714b) (leaf 0x1c237c6e861)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x119e2c26e)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xde1ac3182b) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1b235464899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14fe9828c)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ce2a453827) (leaf 0xefdd8256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x10e615266)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1131d1)) (.fork (leaf 0x13a2644a893) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x13be704de)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c629c528a3) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x125e44274)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21bc36869) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x165ec4298)) (leaf 0x1ae32463847)) (.fork (leaf 0x12e23c44887) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15e2b4558a3) (leaf 0xf8dea3d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 36 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 30 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 45 5 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 39 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 33 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x109e0c416)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1c619c32863) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x158900)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15e23c4380f) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x134e6227c)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0xf21dc34859) (leaf 0x7f07e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ce39471863)) (.fork (leaf 0x1c23045089f) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11f63746c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21bc3382f) (leaf 0x1fa3b46e87d))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1be36c698cb)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1576a754c)) (leaf 0x1ca32462885)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1622a452889) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11462126a)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21a433829) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x114195) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x146685286)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc216410819))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15a2a452885) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13c848)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1e21c434831) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x17a2844e88d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x173ee02a0)) (leaf 0x19e3346584b)) (.fork (leaf 0x15222442809) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1131ab) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 37 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 31 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 47 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 42 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1025fd260)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x1c21842f859) (leaf 0x1181f5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17e6f52a6)) (leaf 0x1ba3446688d)) (.fork (leaf 0x15626c4788b) (leaf 0x2023f4608bd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13d84a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ea1e43a835) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10d1df)) (.fork (leaf 0x1ba2744681d) (leaf 0xd95ab354))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x11862926c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xda1ac3184b) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae2644b817) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x14d69328a)) (leaf 0x1822f4588a1)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e2bc548a7) (leaf 0xee5d53a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x10d613266)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xda19431825) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c234464851)) (.fork (leaf 0x1a626c49883) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x13a66d280)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea394718c5)) (.fork (leaf 0x1c230450891) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x124641274)) (leaf 0x1f23045c8b5)) (.fork (leaf 0x10716f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1626bd296)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0xf7de83ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 23 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(bitC h 57 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 58 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 29 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 44 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 26 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 39 4 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 33 2 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x108e0a412)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1578fe)) (leaf 0x19e32c6388f)) (.fork (leaf 0x15a2744680d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x133e6027c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x73))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x20238468861)) (.fork (leaf 0x14227c4e899) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11e635468)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21bc3582f) (leaf 0x1fa3d47687d))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13225444819) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1488e0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xc21742884d))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1622a453829) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11361f26a)) (leaf 0x1161b3)) (.fork (leaf 0xf21c434867) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a25442815) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1438d6)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x129e4c276)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe21b428831) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1706d929e)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x15226444885) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x2023c468871)) (.fork (leaf 0x1d62b45582b) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(prev h 25 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 37 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 31 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 34 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 54 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x105603404)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1c21842e821) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x184f022aa)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15a2744888d) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x130e5a4b2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x5602c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1c237c68861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11be3026e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe21b43284d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23846c899)) (.fork (leaf 0x13225c4a889) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1478de)) (leaf 0x20230450841)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ce2dc53827) (leaf 0xf0dda3b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x10fe18268)) (leaf 0x1762dc59833)) (.fork (leaf 0xd219c31827) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a885) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x13f6774ec)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1de39c718c7)) (.fork (leaf 0x1c62cc538a3) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x13b8c6)) (leaf 0x1f23045c839)) (.fork (leaf 0xe21bc34851) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1696cb29a)) (leaf 0x1ce35c63847)) (.fork (leaf 0x18e23c43883) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12e8ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 24 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 60 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 36 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 30 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 40 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 92 [96, 124, 28] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10ae0e41a)) (leaf 0x1622b454831)) (.fork (leaf 0x1c619c31823) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x2b7)) (leaf 0x1e2344678c9)) (.fork (leaf 0x340580a012223044010) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x13666527e)) (leaf 0x1822f45689d)) (.fork (leaf 0x1f21e43b839) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744c821) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x120e3a272)) (leaf 0x1822e45b899)) (.fork (leaf 0x1de1fc3886f) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1b634c6589b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15b6af55c)) (leaf 0x1ca33462885)) (.fork (leaf 0x12621441803) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22a452829) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11562326a)) (leaf 0x17a2d452895)) (.fork (leaf 0xf21a432829) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1ee35c698c7)) (.fork (leaf 0x16e2644b893) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x148e8a288)) (leaf 0x118a2f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x820f41081d))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d2394648a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x12c651278)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x17a2844e81d) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1776e72a2)) (leaf 0x1d63346588b)) (.fork (leaf 0x1922a44c889) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(start h 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 38 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 32 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 48 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 43 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 35 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1015fb260)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xc217c2c851) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1538f6)) (leaf 0x1ba334658c5)) (.fork (leaf 0x15623c45883) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x12de54278)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21d432835) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd8daa352))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x11762726c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xde1b435863) (leaf 0x1121fb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x14c69128a)) (leaf 0x2023045f841)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f23a454869)) (.fork (leaf 0x16e2a4538a3) (leaf 0xeddd4254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x10ce12266)) (leaf 0x1e2304588a9)) (.fork (leaf 0xea1b432863) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x1a625c49883) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1408d0)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a42c839) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1da394718c5)) (.fork (leaf 0x1c230450899) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13a844)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a26c4981b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x14b8e6)) (leaf 0x1131c5)) (.fork (leaf 0x3105209411821441004) (leaf 0x19231444885))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1da3345686d)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xf75e73cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 23 2 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 35 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 29 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 44 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 50 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x108609264)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1101f7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x188f0a612)) (leaf 0x1be3446788f)) (.fork (leaf 0x15a2344280d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x13365f27c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x64048))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1c2364688a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x11de34466)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f45e87d))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1b22844c895) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1546a128e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1622a453889) (leaf 0x12c828)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1358ba)) (leaf 0x1111b3)) (.fork (leaf 0xce18c23827) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13225442815) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x142e7e284)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10817b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x12964b276)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21b434831) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10e1dd)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x14f8ee)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x19226444887) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1e23b474871)) (.fork (leaf 0x1d62b45588b) (leaf 0xfbdf025c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 25 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 61 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 37 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 31 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 46 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 41 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 34 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x104e02262)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1c21842e859) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15587a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x19a2b44688b) (leaf 0x2023e4708d9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1306594b0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe1e43b867) (leaf 0x4c018))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11ae2e26e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe21b43584d) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23846c8c9)) (.fork (leaf 0x115197) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x150e9a28c)) (leaf 0x1822c450841)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2bc53827) (leaf 0xf05d93b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1348b8)) (leaf 0x1762dc598a3)) (.fork (leaf 0xee1a433863) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b635469853)) (.fork (leaf 0x16a2644a893) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x13e6754e8)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1d239c718a7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x126e46274)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xe21bc36831) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17626c4581b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14d8ea)) (leaf 0x19231c43847)) (.fork (leaf 0x12e23c43883) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1d62bc568ab) (leaf 0xf95eb3d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 24 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 36 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 30 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(inc h 45 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 40 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 33 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10a60d418)) (leaf 0x1622b454891)) (.fork (leaf 0x1c619431823) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x2b3)) (leaf 0x1c2344678cd)) (.fork (leaf 0x12223c46889) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13f84e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21dc2c839) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1822844e899) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x11fe3846e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe1c43784f) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1be36c6989b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x157ea854e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x1ba1842e85b) (leaf 0x1e23b45686d)) (.fork (leaf 0x1622a452829) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x114e2226a)) (leaf 0x1ea2d459835)) (.fork (leaf 0xe21a432849) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c69897)) (.fork (leaf 0x13e2644b893) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1448d8)) (leaf 0x1121bf)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2a452825) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x12be50278)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1422744681d) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x151872)) (leaf 0x1b63346588b)) (.fork (leaf 0x19226448889) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c4568ab) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(start h 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 31 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 47 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 110] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1035ff260)) (leaf 0x17a2b45288d)) (.fork (leaf 0x1c21842f851) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1548f8)) (leaf 0x1ba3346288d)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x12f65727a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1d432835) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd9dac356))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13783e)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf61bc35863) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4b817) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1468dc)) (leaf 0x1822f450841)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x820f41c835))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12b826)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x10de14266)) (leaf 0x16e2d459893)) (.fork (leaf 0xea19431825) (leaf 0x2023e46c879))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1a62cc49883) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13b66f280)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x124e42482)) (leaf 0x1722d454899)) (.fork (leaf 0x10a16f) (leaf 0x2023fc5f87f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1762744d81b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14c8e8)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xf85e93d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 36 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 39 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 33 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10960b414)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x18c711620)) (leaf 0x1de33c6588f)) (.fork (leaf 0x11318d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13466127c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21dc3a859) (leaf 0x7c078))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238450861)) (.fork (leaf 0x1822844f899) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11ee3646a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe1c437867) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b22844c819) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x156ea654a)) (leaf 0x19a32462885)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1d22a453889) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x113e2026a)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xe21a433829) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1ea35469895)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x145683286)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a29451885) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12a64d276)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1e21c436831) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1ba2744d88d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1508f0)) (leaf 0x1b633c668cb)) (.fork (leaf 0x13222442809) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1d62ec5582b) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 25 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(prev h 62 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 37 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 31 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 47 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 28 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 42 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 34 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x106605262)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1c21842c851) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x15687c)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19a2b44888d) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13165b4b4)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xf21dc33857) (leaf 0x5d03a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1be2844f88f) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x138840)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1da1f43886d) (leaf 0x2023f47a87d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f236464899)) (.fork (leaf 0x1422644b889) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x15369f28e)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1111a7) (leaf 0xf15db3b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x110e1a268)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0xde19c31847) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b634c49853)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1428d4)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c62cc558a3) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x128649276)) (leaf 0x1722a44c839)) (.fork (leaf 0xe21bc28831) (leaf 0x1fe3bc5f87f))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3746685d)) (.fork (leaf 0x1422744d895) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14e8ec)) (leaf 0x1b232462889)) (.fork (leaf 0x18e25c47887) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15a2ac5182b) (leaf 0xfadee25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(inc h 24 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 36 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 46 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 27 5 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 34 3 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1338b6)) (leaf 0x1e2304588ad)) (.fork (leaf 0x2c41c8350660c818c21022) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2bb)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1a626c4a893) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x13766727e)) (leaf 0x1822f45683d)) (.fork (leaf 0x1f21e43a869) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1c23045089d) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x121e3c272)) (leaf 0x1722dc54899)) (.fork (leaf 0x1de1c43782f) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x14a8e4)) (leaf 0x1ca35462885)) (.fork (leaf 0x10ea1b) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a444829) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x13683c)) (leaf 0x17a2d44a835)) (.fork (leaf 0xf21c434829) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee35c69897)) (.fork (leaf 0x16e27c4c897) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x149e8c288)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2b452885) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x12ce52278)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2744a88d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1528f4)) (leaf 0x19a32c4584b)) (.fork (leaf 0x19226444809) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(start h 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 38 5 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 32 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(conC h 6 (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 35 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1308b0)) (leaf 0x1da2b45588d)) (.fork (leaf 0x1c21842f85d) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x153876)) (leaf 0x1a23346588d)) (.fork (leaf 0x19623c4688b) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12d6534a4)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfa1e43a835) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x116e2626c)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1d21c434849) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae2644b887) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14be9028a)) (leaf 0x1822fc50841)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x720d414825))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1f23a464869)) (.fork (leaf 0x15a29442825) (leaf 0xed5d3254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x10c611420)) (leaf 0x1822c454891)) (.fork (leaf 0xea1a432863) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x63e)) (leaf 0x1c234466891)) (.fork (leaf 0x1a626c4b893) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x140850)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1f21e43a839) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844c891) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12363f272)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1de1fc37867) (leaf 0x2023fc7d87f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746d89d)) (.fork (leaf 0x1762744d893) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x14b866)) (leaf 0x10e1c5)) (.fork (leaf 0x3105209411822042804) (leaf 0x15229444885))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xf75e725a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 35 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 29 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 44 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 26 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(finish h)⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 32 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(pinD h 50 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1328b4)) (leaf 0x1622bc5388f)) (.fork (leaf 0x380400610b816028020) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x188f0a2ac)) (leaf 0x1a233c6388f)) (.fork (leaf 0x19a2b446885) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x132e5e27c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0xc3))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1c237450861)) (.fork (leaf 0x1be27c4b88f) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11de34270)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1da1f43684d) (leaf 0x2023f46e87d))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1f23644c859)) (.fork (leaf 0x1422644a889) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x153ea053e)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xc216428849))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a4538a5) (leaf 0xf25dd3b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13583a)) (leaf 0x10f1b3)) (.fork (leaf 0xee19c31827) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba354698c5)) (.fork (leaf 0x1aa2644a885) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14267d284)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x104a07) (leaf 0x720d40c815))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x128e4a492)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe21b434851) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1422744d81d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x14f86e)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x15226444887) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b45582b) (leaf 0xfb5ef3dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 61 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 37 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 31 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 46 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 28 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 41 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 34 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1318b2)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21742c821) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x181efc5f6)) (leaf 0x19a3144684d)) (.fork (leaf 0x19a2744688b) (leaf 0x1fa3b46e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13065927a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xea1942a835) (leaf 0x42004))) (.fork (.fork (leaf 0x10914b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11a62d26e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfa1c43686b) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23646a899)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x15069928c)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16e29c51827) (leaf 0xf05d9256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x10e615428)) (leaf 0x1762d459833)) (.fork (leaf 0xde1a433863) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ae35469853)) (.fork (leaf 0x13225449885) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x13de744e6)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1c62ac528a3) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x126645274)) (leaf 0x1822e454899)) (.fork (leaf 0xe21bc36851) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fa3846e89d)) (.fork (leaf 0x17626c4981b) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14d86a)) (leaf 0x1ce32463847)) (.fork (leaf 0x14e23c44887) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762bc568ab) (leaf 0xf95eb25a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 36 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 30 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 45 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 40 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 33 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10a60d264)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x18ff182b0)) (leaf 0x1a233c668c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x134e624c2)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21dc34839) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d639471863)) (.fork (leaf 0x1422744c891) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x11fe38270)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1de1c437867) (leaf 0x1fa3b45e87d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x157ea8290)) (leaf 0x19231442845)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22c4548a5) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x114621440)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xf21c434865) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x117195) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x144858)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x14226410819))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x13c8c8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1e21c428831) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1ba2844e88d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x173ee05be)) (leaf 0x1d636c668cb)) (.fork (leaf 0x15226448889) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1622b4558a5) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 63 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 37 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 47 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 55 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x102dfe260)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc217c28821) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x154878)) (leaf 0x1a23344684d)) (.fork (leaf 0x1962ac4788b) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x13d8ca)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1d432855) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x116a2b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x118e2a26c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xda1ac3182b) (leaf 0x2023f47d87d))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f23846c8d5)) (.fork (leaf 0x16e25c49817) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14685c)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2a453887) (leaf 0xeedd63aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x10d613424)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea19431845) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e234464891)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x13ae6e280)) (leaf 0x1171bd)) (.fork (leaf 0xfe1f43d86b) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c230450821) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x124e42274)) (leaf 0x1822e45a839)) (.fork (leaf 0x108a0f) (leaf 0x2023fc6f87f))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x14c868)) (leaf 0x19e32463847)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xf85e925a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 23 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 29 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(prev h 26 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 127 [128, 111, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 5 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x10960b264)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x18c7112ae)) (leaf 0x1be33c6588f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x133e604be)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf3))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1c234450861)) (.fork (leaf 0x1822844f89d) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11ee36270)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1de1c43786b) (leaf 0x1fa3d46e8bd))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1b22844c889) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x156ea6290)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22e4548a7) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11361f43c)) (leaf 0x1171b3)) (.fork (leaf 0xe21a433849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x144e82286)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1fa1f43d875) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a29451885) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x129e4c496)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1e21c436851) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13a26c4a81d) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1706d95b0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x19226444885) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1762ac5182b) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 25 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 62 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 37 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 31 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 47 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 28 3 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 42 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 34 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 54 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x105e04262)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xc216428821) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1857032aa)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x19a2744888d) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13165b27a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x5b036))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1c237c50861)) (.fork (leaf 0x14227c4b88f) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11c63126e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1c43684d) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1f23846c859)) (.fork (leaf 0x1b22644b895) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x152e9e28e)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xf15db256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x110619268)) (leaf 0x16e2cc51893)) (.fork (leaf 0xee1bc33863) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x16a2744c895) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x142854)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c629c51883) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x127e48276)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21bc34831) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3746689d)) (.fork (leaf 0x11519b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x14e86c)) (leaf 0x1ae31c43847)) (.fork (leaf 0x14e25c47887) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x15a2ac5188b) (leaf 0xfa5ed25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(inc h 24 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 60 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 36 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 30 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 46 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 34 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x133836)) (leaf 0x1822c456891)) (.fork (leaf 0x1c61ac31823) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x2b9)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x136e6627e)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xf21d434859) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1d638c51863)) (.fork (leaf 0x1822844e891) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x12163b272)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1de1c43784f) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f636c6989b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x14a864)) (leaf 0x19a31442845)) (.fork (leaf 0x14621441803) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22c454889) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x115623444)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xf21c434849) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x13225c49817) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x14968b288)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc21741081d))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1ca2a452885) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12c6514a0)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x152874)) (leaf 0x1d63346584b)) (.fork (leaf 0x15226444809) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1f23d45a875)) (.fork (leaf 0x17a2b4558a5) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(start h 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 38 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 32 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 28 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 43 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 35 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x101dfc260)) (leaf 0x17a2c45688d)) (.fork (leaf 0xc217c2c821) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17def42a6)) (leaf 0x1ba3346588d)) (.fork (leaf 0x19623c45883) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x12de544a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf21d42a835) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x17a2744681d) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x117e2826c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf61b435863) (leaf 0x1181fb))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1b235c64899)) (.fork (leaf 0x16e2644b817) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x14ce9228a)) (leaf 0x1822f45c8a1)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x820e418829))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15229c51827) (leaf 0xee5d5254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x10ce12422)) (leaf 0x1822c454831)) (.fork (leaf 0xda19431845) (leaf 0x1f23d46c8b9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e2384688c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x139e6c280)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1f21e42c839) (leaf 0x11221404805))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1da394718a5)) (.fork (leaf 0x1822844c821) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13a8c4)) (leaf 0x1822e45a899)) (.fork (leaf 0x10416f) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x161ebc296)) (leaf 0x1151c5)) (.fork (leaf 0x3105209411021441004) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xf7de825a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 58 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 35 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 29 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 44 6 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 39 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 50 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x108e0a264)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x380400610bc17028020) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x15787e)) (leaf 0x1de3446788f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13365f4bc)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x6604c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1c236450861)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11e635270)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21bc3584f) (leaf 0x1fa3d4768dd))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1181d9)) (.fork (leaf 0x1b22644a889) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1546a1540)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1d22c4548a7) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x112e1e26a)) (leaf 0x1141b3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba35469895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x143856)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15229451885) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12964b494)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e21c436869) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0xb212423845) (leaf 0x10f1dd)) (.fork (leaf 0x17a2744d895) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x16fed829e)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1922a444887) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x2023c474871)) (.fork (leaf 0x15a2ac4582b) (leaf 0xfbdf03de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 25 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 37 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 31 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 46 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 28 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 34 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 54 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x105603262)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc217428821) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1558fa)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15a24446885) (leaf 0x2023fc708df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x130e5a27a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x4e01c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1c237c688a1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xdb5af35c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11b62f26e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1c436865) (leaf 0x1fa3ec6e87d))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c236464899)) (.fork (leaf 0x1422644b895) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x14785e)) (leaf 0x20230458841)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e29c43827) (leaf 0xf0dda256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x10f617268)) (leaf 0x1762dc59893)) (.fork (leaf 0xd219c31847) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1aa34c49853)) (.fork (leaf 0x13a25449885) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13ee764ea)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62ac538a3) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x13b846)) (leaf 0x1f23045c899)) (.fork (leaf 0x1e21c43786d) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x168eca29a)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x14e23c43883) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x12e82c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 24 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 36 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 30 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 27 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 40 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10ae0e264)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x2b5)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1622844888f) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x13f8ce)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0x1f21e43b859) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1d639c71863)) (.fork (leaf 0x1c22844e899) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x139842)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe1c43782f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f636c698cb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15aeae55a)) (leaf 0x1aa33462885)) (.fork (leaf 0x14624c42883) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d22a452889) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x114e22442)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xe21a432829) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c69897)) (.fork (leaf 0x13225c49887) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x148689288)) (leaf 0x1171bf)) (.fork (leaf 0xfa1d43685d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2a452885) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12be5049e)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2f45089d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x176ee62a2)) (leaf 0x1b63346584b)) (.fork (leaf 0x1922a448889) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0x10815f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622b45588d) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(start h 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 48 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 43 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 35 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x103e00260)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1c21842f821) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1816fb2a8)) (leaf 0x1ba3346284d)) (.fork (leaf 0x15a23445885) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x12fe5827a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1378be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xde1ac3184b) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e25c43817) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14f69728c)) (leaf 0x2023045e841)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf21d41c835))) (.fork (.fork (leaf 0xc216424819) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2a453827) (leaf 0x12b8a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x10de14426)) (leaf 0x16e2d459833)) (.fork (leaf 0xca18c22825) (leaf 0x1f23a46c8b9))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d1)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x13be70280)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1101a1) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x125643274)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10c16f) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1656c3298)) (leaf 0x1ae32463887)) (.fork (leaf 0x3105209411822042882) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xf8dea25a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 23 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 59 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 36 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 45 4 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 39 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 33 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 51 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x109e0c264)) (leaf 0x1622bc568a9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x158880)) (leaf 0x1de37c6788f)) (.fork (leaf 0x19e2444780f) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1346614c0)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xf21dc3a839) (leaf 0x7e07c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1c22844f899) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11f637270)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe21bc3384f) (leaf 0x1fa3d45e87d))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1576a7290)) (leaf 0x19a32462845)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1d22a453829) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x113e2043e)) (leaf 0x17a2d459835)) (.fork (leaf 0xf21a433849) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10e195) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x145e84286)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1ec3683d) (leaf 0x820e410819))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1d239c648a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12a64d498)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a428831) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1422744a81d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1736df2a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1922a444885) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 31 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 47 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 42 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 62 [61, 54, 30] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 34 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x106e06262)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842c821) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x1568fc)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15a27446885) (leaf 0x2023fc7e8fb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13e84c)) (leaf 0x1822f45d83d)) (.fork (leaf 0xf21dc2b837) (leaf 0x60040))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x17e27c4d88f) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1388c0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1da1c43684d) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f236464859)) (.fork (leaf 0x1b22844c897) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x15369f53c)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1dc3785f) (leaf 0xa213424845))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1131a7) (leaf 0xf1ddc256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11161b268)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xde19c31827) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x13a2644a815) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x14167b284)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c62ac51883) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x128649490)) (leaf 0x1f22e454839)) (.fork (leaf 0x1e21c437851) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1422744d88d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x16c6d129c)) (leaf 0x1d232462889)) (.fork (leaf 0x18e29c47887) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114a27)) (.fork (leaf 0x1762b45588b) (leaf 0xfadee3da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(inc h 24 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 46 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 34 3 (by decide))⟩,(up h 92 [84, 124, 28] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x10be10266)) (leaf 0x1822c456831)) (.fork (leaf 0x10a163) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2bd)) (leaf 0x1a233464891)) (.fork (leaf 0x1a625449883) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x137e6827e)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xf21d42c839) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1822844e821) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12263d272)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1de1fc3786b) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x15e6b5294)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x110a1f) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22c454829) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1368bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1d21e438869) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14585a)) (leaf 0x1822fc588a1)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x12ce524a2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x13a2544681d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a6ed2a4)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1922a444809) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 26 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(start h 6 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 38 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 32 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 49 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(conC h 7 (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(prev h 35 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8740074227843a089e1138e8c843b087411ac1c91cf1087610e8235843608d610c82359cc608d673282359cb608d672e82359c9a08d671c82359c6608d66a38e34801f003c11ac227046b08ac11ac013046b08a411ac225046b3c9c11ac0c5046b3c1c11acf25046b3c4411acf0f046b3a3411ace9f046b3abc11acebf046b3b5411aceef046b3b3c11aced1046b3b1411acec7046b3af411acead046b3a7411ace8b046b3a0c11ace85046b042411ac6e51a2d031600980c5843a03160e480c5844e031611580c5844a031611480c5804603160628235819608d676982359cc608d677682359cf208d678482359d1a08d677482359d3e08d676782359d5e3afa009c013046b08a47604013802608d61128eb0802708ac009c0131d4108ae113822b84563a42113c227046b072473d4227843a089e1138e68843b086c10ec21d1c9d086e723821b838e3922065cef70197032c77a400f801e086e114821b844a086e009821b8456086e0e4821b844e086e785821b9e1a086e77a821b9dee086e011821b9dda086e062821b9da6086e760821b9d62086e750821b9d22086e73d821b9cce032e72d80cb9aa23972062cef7018b3bd4062cec5018b359476340239dee008e77a80239db6008e6b68edc801f008c007c22b001f004c007c229001f0894007c1c9001f0874007cef1001f3bcc007cedb001f3b74007c0c5001f39ec007ce91001f3a84007ceb1001f3b04007ced3001f3b54007cec5001f3b1c007cebf001f3abc007ce9f001f3a34007ce79001f003c065ce4f0197398c065ce5b01973974065c0cb04371a6468a400f9c8e003e0078e48818b089c062c21d018b399c062ce69018b3974062ce4f018b031472440238436008e1148023844a008e00980238456008e0e48023844e008e10e80238432008e76b80239db2008e76280239d82008e75880239d42008e74780239d22008e74180239cf6008e73380239cd2008e72d80239ca2008e01182359c6638e2115c1c9045708ac73e41c99ce207260e48e72843708a410dc21b1d8508a675a822980063ada10dc2250437086c75942259d4a08960e58ea68437004c10dc21b1d45004e11b80138456004e74980139d2a004e74180139cfa004e7388013802639ca10dc21b044b08dc74b421b844a086e10d8e80844b08a4112c2251cdd08a611a82298452396211ac239046b08d47224239a48208e691f8e30846f086c11bc22b1cfd086e112821b843639b2112c229044b089472b4229846a08a61148e42846b48fc11ad23d1c5d08ae10d822b844e39aa10dc2250437086c72a4225845208961128e40845348f4114d23b1c59089e10d8227843a394a10dc2250437086c71f4225a476089691c8e2a843b086c10ec2191c79086e91c821ba46e38a210cd237043348d4713420fa3f2083e69491f48017002c861420b80164302103c00b217d081600590bc840742ec005cd21216d0026004800b9b76002a0fdc00903f736e400540078012001e6db800a800b0014003cdb3000d07d600281f59b62001a0f8c00503e336bc00341ef801207be6c0800a80070014001cd61000d000600080039aba000a0efc00103bf356c00141dd800207766ac8002839700040e5cd570005072600081c99aa6000a0e3c001038f353c00141c59a5607166918d3c838734a40e1cd211a7506f669181bd9a5634e20ddcd21037734a469b41b79732002a0dacb97001506ce5ca800a83632e4c00541af971e002a0d6cb8d001506ae5af800a83532d7400541a596b2002a0d0cb570015067e5aa800a833b2d4c005419996a2002a0c8cb430015063659e800a8317002c0c5cb3b0011060e0058183967200220c0c00b03032cdc004417d801605f659a800882ef002c0bbcb33001105ce55d800682e32ae4003416f956e001a0abcaaf000d0556556800682a72aac00341519552001a0a7ca7d000d053653d8006829729e4003414994ea001a0a3ca73000d051653380068287298c003413f94be001a09ec007027b29740024139800e04e652d8004826f001c09bca59000904ce5148002825b209c001412b8ebe002a093c75b001504963ac800a82471d5c00541218eaa002a08fc7530015043e3a8800a821b1c84001410b8c96001a082c647000d03e6322800681eb190c00340f38c82001a06dc63b000d036600180d98c62000206bc60900050356303800281a7181400140d18c06000a067c5d90005031e2ea8002818b174400140c3891e0022060c48d001102b62458008813f1224004409d88ba002204dc44f001102662268008812f1124004409587560012049c3a7000902461d28004811f0e8c002408d873e0012045c39b000902261ba8004810f0dcc002408586de0012041c36d000902061b3800480ff0d8c002407d86be001203ac359000901ce1ab800480df0d54002406d86a60012035c00500d70d440034069800a01a61a7800680cf0014033c34b000d019600280658692001a031c00500c70d1c0034061865e000202fc3290001015e0d68000809f06ac000404983520002021c153001101060a58008807f0524004403d8246000201dc11f000100e604c8004806b025c002402b81260012014c0910009009e0478004804b0234002402180de000200fc06d0001007603480008037019c000401380ca0002007c0430001) (ReplayFast.packedGroup 6 0xfde8f183f7897247921fac4fd07eb0fa41f7c00708a105060a083ef8e6a03721f4c4ad07d312940e143e392a6268a1efc90f1a390f7668c83dd90260f7640e83dd835a0da21b9cd3106e716ac1b9c37307bb12b40e140fb8d9a03ee07d8d1c87b3347c1ecc73513350f5e27e83d79b1213e21e7c33b084d0f1e68f83c78e7a0f1e687899a85fb0bf469242ff9a320bfe40982ff903a0bfe0d682ff9776071217dcd2505f70bec17fcda505fd0ede17d8d24876b0e2c1dac38303750eae48c83a9929a268a175c2eb0753314c1d4c19d07532dc40e243a787120e9e1be81ba874b347c1d2ccf90103256c4d1407f9a6201fe03f8081810216ba128cd2d04a3340c12843a3953e0e8e54e80dc874334641d0c819074337a440b418f8f1e063e0c78d1a873f1cd41cfc93f13350e76560839d959a06f21cdd17f073700148c0437f8bd20dde3b387cc86eb1d141bac8d313350dce2d58373818216ba1b8cc591a590dbe567836d977e32d21b5cce71a610da63ec81c486cf2a6403b436598ae0d9670e8c5280ef2a7403bcaa300ef349403bc33d084501c603b807180e234ca1b1ca8f06c72a140de435f80aa0d7e2f88d1286ab2a041aa435b88f60d6a1aacd3106ab33bc1aaca8b06a90d765e0835d893e349a1adc33d09ed0c0e18183598f1a07121abc0a91a2d0d560de835595d60d566318ce686a72db41a9cb7703890d4614b826c869f1f6c1a7c7e503890d362e58d12869730641a5cc110697346c1a5c52b1a610d2623e834988fe0d1e2fc87c2867f108c199c3c906670f0c199cd170663189c693432f8efe0cbe3b481c4865b2fc465e432b8ee60cae3b281c48653234c194c5f906531f14194c7c30653043c194c77303890c9e1e28426864b1d14192c73d064b3454192cd17064b01e4192c0a702210c562a8831598ee34c2189cd1d062731b4189c6d7121d0c3e2d88d30861b07ec0e1430b9a320c2e3b7830b8fc6206a184c38706130dec0dd43058b5e34c2181cd1b06071e14181c84b11510c0668f830184de266a177c13b05db266c68f42eb9a5a0bae62c82eb9c32315a174d23324850006000914085cf000489f42e5800244f2171c0012275077e0ef8ffe85c3077c7fe42dd83be3fea16dc1df1ff10b660ef8ff685af077c7fa400f801e3e2a064c0c91ee90ae60648f72856f03247b842b581923dba159c0c91ed907760ee8f4e856307747a642af83ba3d2a156c1dd1e910aae0ee8f468027004c79e42a980263cea05ac0b51e3d0a9e05a8f1c843b087477342a5843a3b92057c0af1d950a8e0578ec8845308a475d42a184523ae2112c2251d550a7e1128ea88207040c74d410182023a2214ec1011d0d07260e48e76852b072473a421b84363932149c21b1c95086610c8e3a8523086471c428fa46a3892146cd2b18f50a2e6958c20851334ac60142879a462702142cd2b10bd0a0e695885c850334a42af427f9a420c3213dccd904f712b413dc5270b6109e66898279805a09e669f802e84ef134c13bc59f085909be3a3826f82623452136c9a31a3d09ae2f4826b8bf600de01b8d1284d302ac134c0b104d31abc134c5eb1a25095e696825791a209465f88c52849b34b4126c8c1049b303c62a424b8846092e03f84268493348c124cd130493349c124c2d1137d091e3c382478f220712122cd25048b0afc122c33705ed08ae569822b928e32d2113cc651971000689a8001800244da0efcff103bf077c7f940c5a02203160ec9012802702d4009cf230027004c06240bd817a089e05f82279a36089e0dd82278d22089e0f881bc816b087405ac0b5044d004e05a801380263bba10ec0af043b087476640b5843a02d61158ed0815f3b14057cec7015702ac057cd17015f197c057c669015f3454057c0af1a2502ae05a80ab8156091668982458cca3452113ceeb044f3c0c113cf05044f008c772421d843a089e1148ebc843b0874113c2251d590876081821d844e3a72081c1010207087474541019d060406742807b80f6040668b81018c52346203dc07b0203344c080c6251a31003e064800f801e3dda064cf69019307bc7b5400f801e032600980c9845603267b280c99ea603267aa80c98472032608080c99e0e032677680c99dde032676d80c99dba032676780c99d8a032676380c98192040e34b8d1482030774080c00f02030874080c22702030894080c22b020308a4080cf65020308e4080cf6702033d3c080c23502033cec080cf210203040c080ce8b02033a74080c101048b3ab4122cebd1da108e67aa82399ea608e677a82399ae63bda11acf55046b3d4c11acf29046b35f47954101843a04061138101844a040611481019eaa04067a981019e42040679181019e1e040678881019e06040677581018206040674581019d3a040675681019d7a040676681019d8a04067638101820208d636e8d1682073c44081cf0f02073d54081cf5302073a0c081ce850207040c11ac6df1a2d003e0ee800f801e3d420eecf4303bb07747a2400f801e08d61158235802608d679f82359e8208d679482359e5608d611a82399d9e08e67778239818a08e679082379e1e08de6bb8f10818b031478342359e5608d679482359d8a08d66b48ec6802708ac009c0131da908ae115823584523afa115c22b046b0894757422b844e08ae1158e9e801f)) (q (ReplayFast.packedGroup 6 0x286a280c33d0a033494280c33b0a03349c280c3450a0306b4280c1b70a0314042cacd130b2b26b42caca1b0b2b188c68c4501836e14060d68501868a140619d8501867a140669285018b16140668b85018792140609d85018b1e140629285018b0a140626485018852140628085958b2a165e68e85978fc234622cacd170b2b165425145019a2e1406693850183e2140628085978166165e1b085978892165e16a859780f6286a2cac1b10b2b06d42cac3e50b2b0f842cac4cf0b2b13042cacd310b2b380c2cac2151a35029e68b80a780f6029e31180a78892029e0538d128b1f09d42bd445f9066117a2bbcd1d0aef25342bb458b8b16163e1188d148b171cd468f4589829a06f22c2c41b0b0b0e1c2c2c4110b0b0dec2c2c33d0b0b34942c2c33b0b0b0d142c2c1ad0b0b06dc2c2c5850b13345c2c4cd190b131f842c4cd1d0b13128c2c4c2710a49161e90185878a3648122c2c3930b0b34542c2c7351a3d149668b85259a4e149608a8525822e149603d85259a9214922c1d229245515f6074857d81e20c222bdcd1d0af71f8468c457790920f7a2bac73f1a3d15ce9018573869648122b7cd1f0adf1cd468a456d88a6347a2b4cadb197109961328d1c8acf1acc68a4179845a34520bac17902eb05d46994189845e34b20bdc17b031306240e145658a5215961c884608abf028c2afc1170abf00e4100455d9db615763438edc8aaf0d9c2abcb8118a5154e05c836089073e34241c78f1f1d11fe23f84838906154e6968553970634922a8cd4902291536693854d943215367068a168a970ecc2a5c3c10375150e2e18d128a7734c429dc4630a5514be68f852f92763462296c1c9020114ae6748d308a530e342114527a18a149e4dd90c68a4b286c292c9ad1a25148668b852189461482291cd170a470e14291c4db0a4306ec290c0a3022d147668c851d927a347a133c3c904cf0f34133cdff197d009e68b80278792009e21180278496009e13380279a4a009e013851d870e14761c4851d9a5a14762538d14804f345c013cd1d004f128c01342679a2e099e1e482679a3a099e1c2826789b6009e08b802784c2009e13380278aaa009e01381ba8a2713fc289c3b10a270efc289c4ab0a2706ec285c379084913fe21384ff884613fe1c284aa89a3134426144f39a3a13ce0eb84f381ce099a278c33d09e3136c211425f9a3a097e251825f8376097e0eb825e89df028c277c0b7095513b668b84ed889213b608a84ed816e128a274c67909d31a140de44e78ab606ea272cc0f19d9132668c84c9836a132659184c9965a13260d684c98992139665c84e59276347a271c07909c302c422444db86f2136e1c284a2899f33ac69844c9835a13260db84c9899e132668c84c98992136e3f084db9a3a136e68f84db9a2e136e13a84db9a32136e59184db9656136e26184db8786136e6bf84db864a136e68984db9066136e49d84db8ee2204a26bc1d509af056c10044cf899e3462268cd2709a3372450f44cf80f6133e6bf84cf8fc2133e19984cf9a3a133e26484cf9a2e133e13a84cf8892133e68f84cf8e8a133e0548d14899b34c4266cc0f19d5132639e8d1e8987286469344c199ca34c225fc449097f02c468944bd9a2e12f605184bd81d2045a25dc6b11a2912364d1848d9bc6267214bc297091912ce3b884b38bde1f0a258cd2709630c74258cd4b064512be4a984af92b612be68e84af839a346a198c49b06631274198c331102512ae1ed84ab87c206ea254cd1b095322a4254cddb1141129e2fc84a797021f0a1a4c47b06930d24692426f84de129e1e481168947039c251c0ed0375128651e84a196ce2faa24fcd1d093f098424fc03904c912464f7849193f234d214bc2970923255468e448f8e6a123e1e4844885370a6c247cd1f091b257468d448b950e122e54881bc89130ebc244c3db085903de07b848981f606ea243c917090f254c4d044859a2612162e684859b8a1712231c463090b307c68d44799a2e11e603c811288eb0c6c69341938326070a238c7171a2d11ae633846b8aba34c2233c02508cf351401b446598b634b2231c34b08c7148469640259a2600960128463806a00ba08dc11b1a2d09ae35c8d1480db01b422c40559a2601560128055806a015601b805584d6015602a8d1488c3314c696445f8ede204a22ec84908bb213c22dc2631a3911666938459859a0c6a22bc07b08af01e422bc4311a4d11562f487c288a734c4229ccf908a7303c229c95b19d1113e693844f866e113615f831a889734b4225cb7b18a511260888d16888f349c223cba1088f06cc50f44458eda11164288886888734c4221cc650887254c221ccf319d10bde17b8d2488832f2c220cbc703890d663c28358887f346421fc627087b2efc409443b948e10ee52484f48873347c21ccd11086f20f44cd4435906210d641d8d34886726b42e144319a3210c65d98431907a204a215c15d0857059c1f443039a360c0e18188a888433464210cba508431f8440a441f9a5a107e5f8841f9a02314a1ccc3991a491076689841d9a9610660188d12882f2b6c1b6440d881a45b2204c409238d1056206916e882710348b8440f88124722206d167081b07d48b44409a38610260fd91c486d31f841b4439b87364612200c39b230d0fee1cd918887f3465c1fcc3ed2331) (ReplayFast.packedGroup 6 0x48142b4c56908c7118c69845698ae615a62c38d2c8aaf360c100453f970212ca292c3c90a4b0f3465c446d838611b61f4846d88da13da20dc1d504010f9662a83e5829627921e5c653037904ee1f4830e8223151c21141098402042629f810997e6314a03acd1700eb045403ac11100eb357c03ac42300eb109c03ac24b00eb01d4084c093037500ce1a28033867600ce19e8033806604262ce8d1280673464019c109006734b4019c52f0067347c019c8d9006704ec019c297006720cc4d14031806600c66a4803085ff1e5c69a413b8a5e04ee084813b82760bfe68c82ff85fe0f2e3f083cb9a3a0f2e68f83cb87ca0f2e1e5841b9a36106e084841b8276106e696841b867a106e692841b953e106e20d85259702314a20dc52f0837042420dc13b0837346420dc2ff0837347c20dc3e5083734b420dc33d0837349420dc33b0837349c20dc345083706b420dc1b70837106c292cd170a4b189c292c4c315b5106e288841b8fc2106e68e841b8b1e106e5f885a4879704241e5cd2d07970cf41e5cd25079704ec1e5ca9f079710141e5c1b1079706d41e5c4530797153c1e5c451079731641e543e58fc20f9668e83e59a5a0f9619e83e59a4a0f9654f83e588360f9620283e588220f9619d83e59a4e0f961a283e5835a0f960d883e5836e0f960da83e582ee0f9665e83e599720f962b483e5865a0f965f783e597e60f9656283e59a2e0f962bd83e581620f9603583e58a4a0f962d283e582220f9610083e581da0f9668d83e580f60f960ea83e584a60f9612183e583b20f9646c83e5874e0f962b683e594360f9668a83e5935e0f9627483e588a20f9662a83e5914e0f9623f83e592b60f962d683e589a60f92228c34b08a3303c18242ff9a320bfe09d82ff88360bfe20882ff86760bfe69382ff8a5e0bfe0c582ff83020bfe22882ff9a2e0bfe2bd82ff81620bfe0b582ff82220bfe03d82ff85fe155e4198d1e830f20cc253417f830e05fe0bf8d3289c34314270c9af218d133686b84cda1b213364ea84cd939634d2228c1b708a306b4228c33b08a30d14228cd2708a33464228c62708a3130c56d43e588a20fa21e5ccad09c104ee68c813b836e04ee0d6813b868a04ee19d813b867a04ee692813b82760f2e2c583cb836a0f2e29783cb9a4e0f2e2b483cb8a220f2e2ba83cb82120f2e69683cb89920f2e31383cb89860f2e1e583e5958e0f9621483e58a1e0f9646f83e59a5a0f965c083e598a60f9623283e5953a0f961b183e59a2a0f9600183e589560f9669883e5981e0f961098d1a842f1dbc3e1413b9a2e04ee09d82178b16085e08482179a5a085e19e82179a4a085e19d8217868a085e29782178992085e0d682178362085e0db8217836a085e5f9821789c2085e2bd8217997a085e2cc8217879a085e29282178a1e085e21482178126085e25582178376085e1f28217899a085e68d8217842e155e10985578aae34522c5c1090b1734b42c5c33d0b1734942c5c33b0b17349c2c5c3450b1713242c5c1ad0b1706c42c5c1b70b1706d42c5c58b0b2f165c2cdc4e10b37166c2d3cd170b4f04ec2d3c3cd0b4f15ec2d3c4290b4f14942d3c0930b4f16742d3cd130b4f02c42d3c1110b4f34642d3c07b0b4f1f842d3ca1b0b4f34742d3c9af0b4f16942d3c9a90b4f154c2d3cd1b0b4f12ac2d3c1bb0b4f0f9426645a5816216960e685a58402169610985a58422169610b85a582d6169668a85a5894e16964198d1e8b3b34942cec1ad0b3b06dc2cec5951a31166e2ce84e18676138669384e1868a138629784e1835a13860db84e1836a138626184e189a2138665c84e180f6138668984e18b36138668c84e18c4e138619984e19a2e138609d84e08af709c42bd459d867616766938ada8b2f0cec2cbcd270b2f165c2cec59915b5166e139857a8b33345c2ccc13b0b330f342ccc06b0b3334742ccc7e11a3101ae68b806b80d61666034859980ce166613885208b2f0cec2cbcd270b2f0d142cbc52f0b2f06b42cbc1b70b2f06d42cbc4c30b2f13442cbccb90b2f01ec2cbcd130b2f02942cbcd190b2f1f842cbc6270b2f0ccc2cbcd1d0b2f345c2cbc2730b2f04ec088458b8b2e162e0da858b8a5e162e084858b9a5a162e0d6858b865a162e2cc858b8676162e693858b9a32162e313858a8b330cf42cccd250b330cec2ccc3450b3306b42ccc1b70b33345c2ccc13b0b330f242ccc58f0b3311242cccd190b3316542ccc0b11a25165e03d858b8a5e162e0d6858b88be347a2c2c76f069114066ca8548899f229c68d43a99a3e0ea66ca83a991960ea61d48d1a8213162c084cd17021314bc084c585021304ec084c50102131324084c1b5021306b4084ccb902130f34084c42902130424267cd19099f1f84267c2711a39117e22f8d18898320cc40941099a2e04260da8109835a042665c8109879a042665e81098a12042619d81099a4e042656a8109867a04266928109868a04260d88109836e042629281098b2e042603d81098212130650d84c19a3213064d784c18fc213061b084c19a3a130625184c187ca13061f084c1899e130626085999a6216667018599842a346a2cbc1b70b2f06b42cbc3450b2f0cec2cbc33d0b2f34942cbcd170b2f06d42cbccb90b2f0f342cbc4490b2f34642cbc5950b2f02c468945959a4e16564d685958c46))) (q (q (ReplayFast.packedGroup 6 0x45ea170c2e122f1104e2ce8412881b166c20a42e185c210322ced1590bc9166e8ab85e685c345542cd42dd8be2175a16dc5f30bd90b662fa85ee85af183c30542b38b4a1672155c6090557419c30642a3a07e184a0efc1df0bb10a861708604853f0b74303429d85b6186a14ac2d90c410a4e2d482939fb60b5a114cf570565040e79682aa815f040c0574225844a0a8a081c1030451089614982a08207040c1124293853e0a4e74c8293853a0a4e72f8294851f0a4c147c28f1c6d15d6235857487230e4435cc3951a4908ce11986b991ba3452291c3790a450dde02d8376891f1d1c247426f84de345a175c2eb1a5909a60548268814f189c053455383e2154a25fc627097d08e611c8d18890f121c68f426784ce14921d5c3ab1a3d0dd61ba8d1e84f70a6c13d466d815619b2335c0ab0cd518ae03d862a864b1d2c19240318062344a280c5011a5912362468d1e883b107401b43ad800a0eb2022c1c7008909861308d1c82b307bc0ac425d84ba3472106c20d1a3516ae2d58d308d6f244c68e46b59342347a359c81b1a311ac640c8d188d5f205468c46ad902e3462354c9a51a3d1a9e4cf8d1e8d43267468f469f9216347234dc90d1a390c7e18f8d2685f30be469246998e26345a017c02f1a251a564518d1a8d273154696469198ba34b2344c9111a391a1e4558d1a8d0722a468d467f914a346a33dc70f1a2d19de0028abc8ceb285c693466980122e6a05ec0bb017919960fa8a7e8cbf279469245ad8b5a34c22d9c5b31a61195e50d8d268ca7287c693464f800e2d3a145c34b051515262a48d2c86cb0d94696464d98ae34b2325c81d1a3119263888d168c8f1c3468b45cd8b9a344a08ac1151a2d037606e8d148c8b1abc68a46438d6e345208bc1171a2d046608c8d16863b0c74693436183e20d82191c3231a4d0c861908d268227044c68b46398d6a3452016c02d1a25072e0e586388c8327a4692463f93c6349231ec9e71a4918ee4f08d2483a7074c31dc8591a3518de19d84f48c6b28546934633948e2faa18ac46b062b0c5468e463196f218c65b781c48963022c258c08f096118be5ee862f97b634d2231c8b108c70d643e5434b8696118a1e1c3c30c530cec211462589fa18961eb862588fe115218dc07b0637188c18d41dd83ba39822d4c5a9200918862d490068c3716a480445a78b4e416230bc5a720b5184e2d390568b4b1694841460f8b4a4212306c5a5210116762ce90928c17167484a46098b3a42422cdc59b22c116662cc91908b2f165c8df458f8b1e473a2c3c58723ad181e2d4900a8c0b16a480646038b4e4172300c5a720bd17de2d390608beb169484345f38b4a42222f8c5a5211517be2ce90968bdb167484c45e78b36458a2f2c59b22c9178e2cc91928bc316648ca45df8b2e47022eec58f23a1176e2c391d88bb316a480745d78b3a426a2b9c5732435004e0098f868adb15b490045698ad24822007c00f1f45175641e85d5907e13d22e9cd1d0ba7302c2e9c9530ba707142e9c7e112190d1e46683468a371fa428dc7dd0389056e0ad851b82c6070a1a5c51b06970d2c696437780a60dde02e837786ee344a131c4a304c5174628885d18a06314a1ddcd1707770eec2e8c0ed022d173e3bb8d12872b2a841cac3951a29172e5be85c9908a1f0a2dccd190b7308d42dcc8170b73047c2dc44bf9a2e12fe03d84bf8c4612fa2e3c5e91a25171668a85c58f8a171644986b88b872df42e1cb8509e9106e0af841a8b831f0c2e0c7cd0b832db42dfc123038916f65d68d268b770d643e645b9836207122dbcd310b6f153c68e45b59a3216d63b885b58c3e08d22d8c07b046916be05181ba855301ec154c61f0553189c154c44f1a250a4668d8291838a0a461ac829190b622a211cc60f0473205c11cc23504731e041a742359026346210dcd071a3d086668c82198fb2206a0e4c6af039312ec0e4c65d09d1040668b8101897a040608b80f181e206ea066c1cd019b0764066cd1b019b22fc066cc0f01970d6445440c9895634c2011c0231dfd003e00780138192004e0658013843a004e05780138452004e11280138206004e08080138392004e0ee80139cc2004e72e80139cb6004e00980cd8bf63452009c0cb00270874009c0af002708a4009c2250027040c009c10100270724009c1dd00273984009ce5b0027004c066cf61019b3d4c066c2a5019b033476d40cb8196086605a8219802608667b0821984723bfa065c01301973d8c065c2b101973d84065c2351e6d008e0658023804608661528f008197032c10cc1dd0433398410cc1c90433040410cc1030433089410cc229043302bc10cc0231dc1077610d81dd8432077614781dd9c46077671081dd8522077671981dd9a8638d2009c1dd0027004c154c2a705533c44154cf0f05530aa42d7cf290b5f35dc79545a99a3216a680185a9907240022d3c5a70b5334542d4c8dd20a9169e11990548b4b41f42d2c51d20fd167668f859da11e167614b908c8b37456c2cdc1f122b916662cc859b9a2e166e8c6859b879a462a2ccd18d0b332b848c54597a376165e00391bc8b1f47342c7c47f2395161e8e98587801247522b9d2150ae7485c2b9c5730aeb31bc68e4573a42e15ce23592148adb47ec2b6c56d0ae734b42b9c50923f915b68fd856da3fa2fca2b4d2030ad3) (ReplayFast.packedGroup 6 0x12f65f884bd922e12f633084bd888a12f63a384bd86ce12f623084bd86e212f60ce84bd96ea12f60e284bd8fc212f63598ba286cb34b41b2c4a106cb0cf41b2c09106cb18941b2c42306cb092c1b2c59306cb0e141b2cd3106cb06ec1b2ccf906cb0d9425ec4bd0ba70dc42e9cb770ba51be606a86f78b2634c2059c0b30b99009e01386f790663462374cbbf19811556689855588ae1bda12ccd2d04b32a7422540279a32009e49980278e8a009e39a80279a2e009e1e480279a5a009e5f880278a9e009e69880279a06009e2aa80278dc2009e6ee80278e8e009e1b3802786e2009e60780279a36009e1a880278dd2009e689802781be009e12c802784b6009e37880268def02c424746f18422346a013c4a7004f009c376c33d1a491ba668d86e99a2e1ba61e486e98dce1ba669286e9842214fa373c33d0dcf148c21144338bd610ca371c62308611b2657f86c88dc31dbc68c46df88521b7e2c885488aa3039c2a8c4a30aa30c2426dc42909b7020c2a4421d870a06ea0d0c1a11a5905fe1e4817f8a9e05fe698817f888205fe0bf821d89b60872250c4290943368c213421d867a108a06fc73501bf345c06fc3c901bf1d1c06fc551043903564a984a0807b00f406ac0df01a9128667c826c8183124c060c0c109f906865bd81a1953a06860d084a082ff34940bfcb7b02ff28f45f540c79a4a031e54e80c79a4a031e4d680c796f6031e2f580c682eb05d40bfc17f03851b761f18d1c841b00e4106c02904191b6e3f081c48d970b140dd46c995f206f2363cd170d8f0f24363c33d00e91b1688586c593ee44222f7d0eb0bdf439c2f7c6090bdd1b0e19e86c3890213d2360c2211a351afe6058c5e8bdf44042f7d0fd0bdf445c2f7d1130bdf17c42dbc2e30b6f45342dbd14b0b6f182c2dbc5f70b6f46bc1fd45a9929a16a64ad85b68343068434944f989f216a62c984268b4b0cec03a4529867a14a221dc09d0385054e31a81538cae054e09f815382a606f2063ca3d0c7502ce063856681430284059c0b3037510d625580d5861210a2067c0cf01ab035421a4397872e10ee54d8d2c868310ec1a0c3411a49167668a859d917a16762fc84ba8b37432c86e4587a196438a159c2b30bdd0aae15585ee8adb409c2d442a3a04e0a8a149c293202d09be1378fc28ad33ea47e1452d84de3f2215acf7f1f2508a67bf8f98844b0894114410382060ace15982958b4a0a562ce82958b360a5614a82ad8b0e09be2b681dd8ad2077629681dd83ba0ad210ec73504dd01de54c807683bb087415640af83ba02ba152c1dd0549008e0ee80228beb07742fa410383ba040a159c1dd056516960ee85a48b3b07742ce459b83ba166a14ac1dd0529161e0ee85868adb07742b6456983ba15a2296c1dd0a590ad60ee82b4855b0774156421d83ba087235ec979190d1aee4bc8c088c5b25e455346219616271a30dcb0b0db5185e5ef89c48c272f7c3f8460f97be18b22b1cc2710c9132e64188628623132c18845618ac61582306cc7f184502d663f88608047008c05a45f580463c62152c2a50be902be0578f148beb02bc78d421d815e08722b9c5732445083e8f5820e881347a42fa43fb881247821cdc3fb0735182e1fd91a48003447400045f3a23a17ca304d11b0be5181e87791048c0b43b488245e1a1de441a005c00b21a90b762f082dc8bdb17842f645df8bbe17b2301d021206d1806810903883bf3f4c0ef45999faa077a20acfd50b31003e0078fba8563003c7dc42a7854e0ac205ac0b5082902be0578efa851f38d4147440d9c6a1032200c40123bd0e6e1cd91a68bef0e6c8d042e185c24672057c0af1dc1008e05780228ae748442b9420fa3e6083a2fad1f1041d10268d9840887f745441fd4001a26600022f9d13100010b9e89782e68be344b417342e5a2560b92171d12905c9082e89282e2801742cc0054207a15e082a102d0ab040d080e85382048207040c10145efa146080a081c10321490b7683d82dc8bdb41e416e42dba0ee0b6a2f3d07505b50b6683982d88bcb41c416c42d7a0de0b5a2f1d06d05ad0ace2f182b2855741a4159410382060aaa2f1c10320d5178682985f68bbf41442fb45dda09e18022edd04d0c01176682586028baf412430145a9a08e185a2d3d0450c2d16962d285a6854741042d3410382060a8a2d2d0430207040c812459da052040e08190148b37040c80c41df9fda077a2cccfef03bd0a867f582a08b2f3fa4150429f9fce0a7a2c7cfe5053d0a767f0829c852b163c14a42939fba0a52081c1030525163e7ef810382063f022c3cfc50207040c7d3456d9f56040e0818f908ad33e54081c1031ef914b60818f8085733d7c15c42b79eba0ada15ac52d056908a67ac82b48207040c114452d82063d6a158cf390561105679b82b0855f3cd415744139e660aba156c4130559089679782ac8207089408144139e6208961128f12843b089478b4023843a008a152c2a50045089677c8225844a3b7a0eec1dd0a590ba691782e8881f48c4174428f9c420a3a206ce23051d083e2b4820f841e15b2204c4090bb510062008586881310242ee44018802163a204c40d081d10062008408881b46e42ef4401a36e165a1fdc3fb0bc10e6e1cd85e285c30b842cc43fb88260fea1cdc40d08010b86170839a8827104c8be440d881a)) (q (ReplayFast.packedGroup 6 0x40632681018a42040608082f593020bd60d582f59a3a0bd634d82f58fc20caa178cd1905e31dcc178c77505e30804178cbbf05e3094c178cd8b05e31ab4178cd1d05e3346c178c7e106b10a064c5828080631114018c74500631cd4018cd1700630f24018cddd00631d1c018c4a100630cf4018c21d0063108c018c0a3006301ac018c11700633474018c03500631274018cd1900631dc4018c775006314bc018c2f500630bc4018452f89fa1be224ec745093b1d1c24ec735093b345c24ec3c9093b087424ec06b093b347424ec9191a31111639a84459a2e11161e484458e8e1116222849d8936127624e852f9a3214be693852f897e14be419852f846a14ba260c9ad097911163a284458e6a111668b84458792111622284c19a5a13066ee84c18e8e13062aa84c18676130669384c19a32130649d84c1977e130625f84c08aab345c2aac3c90aab108c2aac0750aab131c2aac07b0aab01ac2aacd1d0aab24742aac5450aab08542aac4f50aab346c2aac8470aab16a42aac2350aab328413644f99a4a13e62f584f9935a18ea242c117090b094c2ab44458e8a11163a384458e6a111668b84458792111622284859bba1216117848489b712fc11a44c78846131e21384c781220c22242c529090b3494242c4a7090b20cc68c44458e6a111668b8445888a121668984858e8e12161e4848581621216224848580f21216693848580f612160fd8484898b1184262c693098b2fbc262cc17037911a65b5846881ab128406ac33d01ab108c06ac3d701ab035437b44859a3212164198485846a2efa222c1fb088b1114242c49b090b1274242cd19090b349c242c623090b20cc11a446996ea071210ec4a1043b0cf410ec091043b108c10ec24b043911163a384458e8a111639a84459a2e11161e4844586ce11162348445888a12164c984858382121624284c5868a131619d84c5867a131669384c59a4a13164d684c58bd613165c0863a897b02ac25ec0b10a8512161b3848589ea121627c848588fe12166988485849a12161088d1a888b340c222c747088b1cd4222cd17088b0f24222cddd088b009c222c485088b0cf4222cd25088b0cec222cd27088b111425ec449097b01ec25ec367097b17ac25ec345097b26b425ec63b097b2dd425ecb6b097b045c25ec469097b07ec25ec4bd098b1444262c371098b0f74262cd1d098b153c262cd31098b303c37844bd8aae12f612984bd87ba3472059cd8b01651216234848583f612163a384858e8a121639a84859a2e12161e4848586ce12166ee84858c4a1216213848580ea12162c984859a62121667c848580f6121611a8485995212161b88485981e12161088d1a81ab148c06acd1d01a911a60fd846988d212164198d1888d317a4234c74508d31cd4234cd1708d30f24234cddd08d31d1c234c4a708d31f0c234cd2508d32db4234cb7708d31284234c6c708d30244234c07b08d31b9c234c3dd1a390f2e33183ca888b26b4222c5eb088b02ac222c0b1088b150c222c6231a310a062308cae83f7346449d412b8b5209b2069c37b09b5009e01380d390663462060cd25018334b4060cb6b01831a4c060c1a90c7d009e68c80278182009e01380d38dc2034e39a80d39a2e034e1e480d38e8e034e24d80d3893a034e69380d3897e08d2060c9331a31009e01380c19066346202bc46900af11cc0e140278dc2009e39a80279a2e009e013805780ae030606080d39a26034e22b80d38162123a060cd190183015c060c02701831d14060c6e101831cd4060cd1701830f24060c74701831b8c060cd2701832ebc060c235018301ec060c33b00e902ce13680b38b52346a02bc9331a31009e3a280278e8e009e39a80279a2e009e1e480278e5a009e6ee80278e82009e3708027804e015e222805780ae02ce68980b39a3202ce05880b3889202ce03d80b380f202ce11a80b39a4e2efa030c631068d015e68c80579a2e015e1e480578a52015e69280578692015e18a80578cc2015e2f580578866015e69380578ba6015e19d80578786015e31b80579a62015e3128057884e015e125805780ea015e06080578722015e1c380578726015e02b806180c202ce04880b380f602ce03c80b38166034e32580d3846a034e24280d38256034e06981fb835a07ee5dc81fb838a07ee31781fb83f60a0626282818a420a0626382818ac20a02222c9331a3110ce311843c86cb10cc6894027804e0d964198d18804f1cd4013cd17004f009c1b2cd1d06cb245c1b2c6e106cb0d94222c555088b3774222cd2d088b0d94222cd0d088b1d14222c735088b345c222c3c9088b2fc4222c259088b3494222cd19088b009c222cd1d088b245c222c6e1088b1d1c222c6e3088b349c222c337088b108c222c075088b0e44222c565088b01ec222c19d088b2dc41ee43659a320d9639a83659a2e0d961e48365804e0d9668e8365922e0d9637083658e8e0d961b284459a26111605884458892111603d844580f2111611a84459a4e2efa0cec461033b06741b843658e8e0d963a283658e6a0d9668b836587920d96696836586ce0d9668c836597e20d9601383659a3a0d9648b83658dc20d966ee8365862a0d963308365888a0d961b284bd9a4a12f625e8d028ba70cec2e9c3270ba7164c31244bd9bba12f669684bd8e6a12f668b84bd8792) (ReplayFast.packedGroup 6 0x37e05480de862b345c18ac61f062b196432342f19a620bc614d85aa85030a6c698421d9f7e087628d8fbc834334940d0c33905ed064e8858193a212064e059819393e234d20c2cf8f030b06147c6418f831e064a048c33d012105fe359817f84321b6a077cd2d01df2db4077c69301df06ac3e540df8156037e05880df8b8e1912063cf11018f03bc78740b3a21602ce4fe91088063113469340278166009e11780278062009e68380279a32009e01380c78166031e28180c78062031e3a280c78e6a031e68b80c78792031e6ee80c78e8e031e0d080c7843a031e0bf80c7818e037e2f480df9a26037e06f828181620a0624e828184020a0648c828184a6347210ec031043b346410ec83d043b009c10ec0b3043b140c10ec735043b345c10ecddd043b14bc10ec771043b344c10ec0df043b02c410ec253043b155410ecd1d03f5068601881a19a32068605981a18a0606863a281a18e6a068668b81a1879206866ee81a18e8e06863ba81a182fe068606381a18bf206862948d2482ff00c40bfcd1902ff20f40bfc0b302ff1d140bfc73502ff345c0bfc3c902ff37740bfc74702ff129c0bfc5291a49031e42280c7862a031e3e180c78f9a031e23f80c796e6031e5bf80c79a4a031e1c680c78a02031e2a480c78dbe031e68d80c79a62031e2d480c78f0a031e220853a816700c4059c7350167345c059c3c901673774059c747016734b4059cd0d01670bc4059c4c701673464059c83d016705fc059c0b3018f1444063c0c7034334c40d0c1a1043b2f1c10ec445043b344c10ec0b1043b112410ec07b043b01e410ecd27043b2ecc10ec6ad043b047c10ec36705d5068618a81a188a606861088d1a818f153c063c2811a3902ce01380b385e202ce0bf80b382ca02ce01880b39a3202ce41e80b3898e02ce69680b39a1a02ce3a280b38e6a02ce68b80b3879202ce6ee80b38e8e02ce18a80b381aa02ce05980c78162031e05b80c79a26031e3b580c78f02031e06381a19a62068622081a188a606861088d1a818f34b4063c4ab018f1284063c0c70abd05fe018817f9a3205fe41e817f898e05fe178817f9a5a05fe686817f804e05fe3a2817f8e6a05fe68b817f879205fe6ee817f8e8e05fe5be817f8ee205fe3b9817f8eca05fe3ba817f9a2605fe06f817f816205fe224817f80f605fe03c817f9a4e05fe5d9817f82fe068668e81a185ea068619581a183420876692821d843a158628885618ba2158623285618d5615860d587c4843b035410e455f879e349a2aacd8b040114be3b8852f8eea14be689852f81620802263cd19127511163b584458f021102178cd1905e30bc4222c031088b1d1c222c745088b1cd4222cd17088b0f24222c445098f349c263c83d098f2ebc263c235098f01ec263c33b00e9127639a849d9a2e127622b849d8162123a222c4bf08610bc668c893a8383303c26740318062070669681c1845e07063a281c18e8e070639a81c19a2e07061e481c18062070669681c18a52070669281c1804e070628181c1888a07066ee81c18bf2070668c81c18ee207063b981c18eca070641981c18eea070668981c181aa070606f81c18162070626381c18892070610081c18676070603d81c184a607066c581c19a4e070668e81c19a36070648c81c185ea0406318810186b21f1206ac55f1a2d00c601880d5845e03563a280d58e8e035639a80d59a2e03561e480d58062035629480d59a4a035601380d58a06035622280d59bba03562fc80d59702035606a81019a3204063b881019066040668981018f8a0406088810181be040605881018676040622481019a4e040603d82f081230d14048c33b0121035649d8d18812313e469340318ae200c60488031888a00c63da803081231cd4048c74701233774048c0310123345c048c3c901230d9c048c0d501230404048c1c10123024424ec5d11a050bd668c82f5974a0bd63f086ac81231d1c048c73501231d14048cddd012300c4048c09105eb2e046924281842207ee1d58d1a83831d140e0c7350383345c0e0c3c903831d1c0e0c02703830cec0e0cd27038334640e0c4bf03830d140e0cddd038302440e0cd25038311140e0c3670383340c0e0cbbf038302cc0e0c6ad038302c40e0c11f038300cc0e0cd13038311a427c40b38166155a080c73502031d14080c74702033774080c03102030244080cd250203345c080c3c902030d9c080cb810501035601880d58e8a035639a80d59a2e03561e480d59bba03563a380d5884e03561eb80d58b26035669880d583f603561d280d58422346a048cd1701230f24048c4a101230cf4048c4810123024406ac1fb01ab13d406ac1c101a900c6018810190663462018c74700631cd4018cd1700630f24018c36700631114018c02700633774018c03102033494080c5f902032e04080c7c502030a04080c10105eb0d1417ac33b05eb18ec17acd2705eb26b417acd1305eb037c17ac0b105eb346417ac4bf05eb0bc417ac5d11a0504066ee81018e8a040639a81019a2e04061e48101804e04063a3810186ce040601881019a4a04065c08101850204062fc81018f8a04062228101862a040621381018496040603a81018122040603d81019a32040629f81019a26040606f81018162040603c81019a4e040617881018a22040628781018ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x150c081c05d02050a562a1829580ba0a520efc05d03bf150c15641dd8a86077602e81dc801f003c0ef452d801e166220ac00f082902be02e80ae854b017415242b980ba0ae62a1852c8453150c114402380460ae22fac05d0be90e6e2ff839a856b150c15a43fb8bf60fea200c5fb080117de2ff85f685c317fc170426f80ba09be2a1826e85670174159c54305651e962a18f828f3f150c7c2401380263e822dec3c50b7b16f41e6479d91aa172a1e6c3cd0f3b0f2465a40f581ea1e760ab81bc8f37235c3cdc1d30f3707343cdc4af0f37346c3cdcc0f0f3713a4267450997e614262848d2c86a30a6c1a8cd3106a3256c1a8c95306a3346c1a8c3511a391e661af879980a21f1211bc33b046d1e5e3ef87978fa634d23c9c0790f270f54224472980f61ca631187298e5211223a6c34b0e9b303c187471d93ea1c764f68d348ac334542b0c6590ac317a432242b18ac2344a153d10b054f27ec884401d805e007613c801d803a34ca11bc47d09e907666368cb883a707640e9c1d31a39003e009800f8562003e7d2800f801e08de7c682379b0a3e3a011c05d0047008c11bcf2b046f3ca411bc237054d1c6e88f871b8e3a44822ffd1730bff0e448ba45fba3ba17ee1ae91da8027004c2a1cf790a871c1c7bd405d9cba017602e85439a4a150e2ff8e5a80bb397402ec54300bb345402ec05d1cb5150e72e85438bf6396a007cf9f001d0a9e2fa82a68a233e3c288c7931f190bf628882fd8e3634920a2c74d028b141417e4143828a050e0a185428e0701ec381478f8bd21e3a3c8c07718bd1db65d1876d9bee1db62e9876d86561db23c7c7710f851e1e1c986288c9b0d64326477f95321dfe55183368e9b349c3a6c3490e9b0bf43a6c7110e9b1f343a6cd250e9b17a43a6c74d1a251dee19c80318062349a21dd0c508770b24863431f82d20fba17ecd2705fb0d2417ec71105fb1f3417ecd2505fb17ec17ec5e905fb0ce417ecd1305fb13f417ec07905fb0afc17ec31f05fb1d8417ec2fd0877030c21dc15f08751dde69287778bf61dde2f4877783421dde15f8d128eeb1f2c3bac7c50eeb157c3bac7070ee9098e1318d1c8eeb344c3bac0790ec11b8668c86e187ba1b86370864a806301e4018476d8246192a09dc13b1a61096e832825b84b6418a3b3c56905251d862fc87619a4a1d862f487619a261d8605887608ec7021c17c47618bf61d862f4875f9a261d7615f802c8eb7091c3e54337866e1d6e1e284228eb317e46924757872218a23aac3c900ed18a61e286288ea711ec3a8c33d09e91d3e34d874f82161a223a6c16908811d2e0f783e88e8734743a1c3690d111ce623287399c220dc239bcbb90e6f0f74399c76b0ba51cbe3b88d128e530f5469347279a321c9e35787279bce1ab2392cd2d0e4b22fc391cc150d251c5e68c87178d661c5e35687178eea1c5e03d802c8e231c443e543038e2e0c0a305d0eb0c174404305d1170c1717c4305c5f30c174534305c60b0e4717bc391c3fb0e47433c391d1af0e47080c391c5f70e47178c391d14b0e47169c391c2e30e4740ac391d1130e47406c391d0fd0e470a74391d0e50e473f1c391d0d90e47435c391c9d304391c868a28721868a450a367d0d90d9f368486b46cda18a1b3616890c681f717d407dcf1101f73c3c07dc6cf01f514ee788853b8d9a3c3a1f9c5e307e73f1c1f9c5a707e714ec81543f1a32e0fc68cc83f187e60fc61f881ba8e3f1bdc38fcad3084503ee77b80fb854a03ee07d8eda8e3b442c38ecda7221103ee77b80fb9a2a03ee15280fb8bea03ee76e80fb9e1e03ee07d80bc8ac3349c2b0c6230ac11c6e862871b9366431a1dbc2f9076f367c1db4227924a089a38ccb690e332dcc0e242dfa1b20b7e16f90d68e2f22c468d471580f61c5637b87028e270d6468d47119b9e1f322ddc8b10b751c3e4a385b4817b1a2c05e470d92521c364a3870d9a3a1c2e25186fc8e0f1dd468c47058db61c1611a87038e121122380c7c90e0337ac3e146ff861a146a37ec11b0dfb355408b46fb87721bee1e881ba8df31dcc1ac45cf86be173e02985cf8b9e1f0a2b0cd270ac328ec2b046f795c21bde56e86f79a2e1bde1e28d268de33194378cc610de3033468e418f848e063e004818e8b6f161c2dbd0ff0b6f44642dbc5f10b6f166c2dbd0fb0b6f44542db46ed83ea06f2373cc1508c91a4623086919c021a42371c9290dc7319465e46e18a361b8668e86e1839a099236dc07b04691b1e19587ca817f02fc0dd4687892a070a341c3690d072154344464d9a5a193645f864d88ca19363e5864d982a0caa317c0f708b5174e5d185d3977207122e3c3590b8f305434145ab970234922b2c7990ac915c645f857186b2157a183d10b060f0c1c88442919a5a0a4669882919a360a46607829186e20a46232829186aa0a4658a829196da0a465bb829186d60a4663082908acb1e4c0e24561935a18d22afc7cb0abf370c3e2453b853a406a082c695020b041434142839a3a0a0e0ec82828a234314288c2c1218d131e5c086ec868311fc1a0c3410b85030634980c18352030669280c18182131e706865e894f20fc68c449d9a2e12762518116889b0d1427c44459a3611162748445837a111642b868688830af41f743679a5a0d9e11a836787ba0d9e5bb83678322118215dc2bb06c1) (ReplayFast.packedGroup 6 0x349c2c5cbbf0b171aac2c5c8350b1714242c5cbef0b172fb42c5cbf10b170cf42c5c4250b17108c2c5c3db0b170f842c5c4ef0b1714942c5c3c10b1706ec2c5c58b10b320cc42cc69510b3347442cc271108d1a560018695977e1a56681869592761a560ec869598d61a560de869595121a5634a885984da216610a885991e2216634988598d66215e5b6832a8d2b346c34ac94d0d29213e5f8884f8a12213e108884f9086213e68d884f9a3a0eaa0b2c16102cb0594427c4331a25211e4238d168b171d142c5c7350b17345c2c5c7470b170cf42c5c4230b170f042c5c4250b170f6c2c5c3e10b1706ec2c5c93b0b17340c2c5cbbf0b1714942c5cddd0b1713bc2c5c8350b172fc42c5cbed0b172fbc2c5c5090b1730bc2c5c84f0b1706ac2c5c8330b17214c2c5c83f0b1707142c5c58b10af31ac42bc6ad10af347442bc07b10af039c08d485384e2214e68e8853907e214663581c4908709c4421484f906611160018445977e11166818445927611164278445888a2146138885184da214668e885183b22146635885191e221460de88518d662146609832a888b340c222c201088b1554222c1d7088b346c222cd1d088b305c222c1d9088b2534222484f909a213e689884f8f0610ca426c161109b05ac3e5484783ae211e07388478236211e03d882a908713bc421c4ab1083075c2ab458b836a162e2c588418a4a108a41fc10f107f048c35941d9958a076241cc69710731a742e64835977e20d668b88359a0620d649d8835879a20d619e8422905f12fc35646e382321b8e6ba8448861b068c18646ab90521aae69386ab8e6a1aae6ee86ab8e8e1aae35586e390661b8a416c07d03751e46606879195120dc2371cd030dc724ec371cbbf0dc7345c371c3cd0dc734c4371c6e30f2334743c8c2710f2312fc3c8c791105b02c4416cd13105b24ec416c77104691e4668b87918dc61e4668e879184e21e4649d87919a061e4665a8791851e1e4649d87919a061e4665e879198c21e461e6879186561e465b6879198161e42415c52f04691aae69886ab977e1aae39a86ab9a2e1aae6ee86ab8e8e1aae68186ab92761aae28486ab97e21aae41986ab8dba1aae41586ab86a21aae4ad86ab92a61aae25786ab9a361aae68e86ab903a1aae355882d8a4a20b625f82348d571cd4355cd170d573474355cbf10d571424355c81d0d5724ec355cd030d573774355c6dd0d572fb4355cbbf0d5715d4355cc610d570994355c8150d570854355c6b30d571704355c51b0d571aac077482b927620ae681826c8d2b0d6434ac4e90d2920a669288298e8a20a639a88299a2e20a63a383368383070468d44ed9a2e13b613884ec904f3474413cc650d11209663181bc904701ec411c76d0469138e2718d168dbb09c436e48218ba620860e2882198c232f240ec2710a5d206e686843690331cd440cc6590c89205e68b88178e6a0c52014c029037514ae19e852b871e108a0d2c1a50a5706a42954815846620561178815842220566968815874a346a371ccf30dc5204e03d881380f2204e11a88138f02344a1e9cd1707a711241e9c11b07a70f4c25147f58012070a206c5f9081b1fd4388428f9a2e0a3e38a8234803334c400ccd130033005c00cc28f0033103400cc4ab003300641b942cd8a0e0b361c382cd877a0b36166855281ef3c4407bcf0f01ef14ec07bc0f71a390c3610e830d900e0c323b3c5e30ecf0b5c3b3d0650ecf0a8c3b3c3fb0ecd200e2eb8802902310048f340179a26005e1478017802e10323f1cedb0fc702ec76e4505856e1e9218fc473063f141418f46838d06347218fc2cf063d0fee7df83fb8fc63ef21cdd14d07370e6c1fdc5f707f5202e40590d89007179440146e186b21e62154c2a90dc11b361d786cd8d9a20461d387ec901f06ac195480d83561f1e3e287c79bce1f1a341c6830389202e4e990d68fa3305468d43af875e1f461ed84268d9b06ec366c3a70d9b0ef421144b19a4e12c625887d08c87376c32142fd8d9a0bf617e8d1287f746bc1fd45659f1e15962b28f8c9013305462f40db8c8a036e06d84ba900f3efc403cfbd034f1f8c0d3c1a71a39200e1028803a1a20ab2348c6911a59200645e880186b21c423fdcd150ff712ec3fdcdd70acd1fe63c487f98f161fe62488358881347b4204c3f708111fde5bc87f797fa193a33bcac50cef27cc33b47b39a4e1ece30a87b28feb1f0c3fac6b30feb2de43facb6f0feb06d42df47f387821fce29287f389561fce2ba845084ab095408b47dd977e349a331c6630fb91f5e3eb811a8fe30dec3f6c3e108491fae2d184f68d0b1a1468d47e7895610920e8c1d10fcf12ac1b947e5866612fa3efc51b04bd1f7627484ba8fb734b43edcbf10f911f5e1e084a28fab0c243eac4ab0fa30ebc21347c99a5a1f265c087c9953a11823dfc94d0f7f254c3dfcd1b0f7f146469847bd89321ef623984f48c3313dc30cc4f50c3312641f446118c32184630887bd947234d23dac35d09e91ece4fa854c8f63106c09d47af8486045a3d5c49b0c6d1ea65c087a9898e0bda305c9331a3117fe68a85ff871e17ee02980dc8a7b11fc29ec53d08c117be68f85ef91aa0bb22dbcd1f0b6f246c35a40fb87b610a202ec05d01f516662fd85998bfe16da2a1c5fb0a8717fc2f742ad8bfe0ab62fd860a8207)) (q (ReplayFast.packedGroup 6 0x5440d8c79b0363155c0d8c0ab036302a40d8c0b10363344c0d8c5eb0363159c0d8c4e90363084468d41519276054668181518e6a054668b815198c205465d181518a4a05466ee8151830e0546126815182a206c64bf881482a305440d8cc6103632e8c0d8cd03036324ec0d8c2110363346c0d8c6af036306c4272424d8e6a09363a3824d9a2e0936562824d9a4e09363a2824d80f6093612684ec824f340c093c93b024f1894093cc63024f049c35fcd270d2b2efc34acac51971049e31281278062049e09281279a3a049e39a812784aa049e3a281278e8e049e09386959a2e1a561e2869580f61a56276824d878a093619d824a824f1cd4093c747024f1d14093cd17024f0f14093c06b024f09c4093c4e3024f0014093ca9d024f3774093cd03024f1a54093c4af024f074c093c1cd024f0704093cd1b024f20e4093cc0f024f12a4093c127049b11a4126c24d0d7f0c2431446958e6a1a563a386958e8a1a5668b8695878a1a565f88695800a1a566ee8695830e1a565f986958aae1a5605b869583761a5619d824a8c4b00c4312cddd0c4b061c312c1250c4b3474312c7350c4b345c312c2550c4b2fc4312c2710c4b2fbc312cbf30c4b2a74312c79b0c4b155c312c0ab0c4b02a4312c0b10c4b344c312c5eb0c4b159c312c4e90c4b084468d44c18162130668984c18c46130212ac83304a9162e03d86ae84ab24ec12acd0304ab162c12accbd04ab318412ac73504ab345c12ac3cd04ab049412acd1d04ab00c412acddd04ab1d1c12ac2550c4b349c312c6950c4b189435fc4690d7f047c35fc271105d1a56681869592761a5639a86959a2e1a561e686959a3a1a5639a86959a2e1a563a3869592761a561388695897e08d212ac93b04ab347412ac2550d2b20540c34255927609566818255997a095663082559a2e09561e68255953a095612a86958d2a344a312cc610c4b2a74312cd030c4b24ec312cc5f0c4b302c312c815065109563b582558f02095612a88208b1704942c5cd1d0b1700c42c5ca9d0b171cd42c5cd170b1737742c5c7470b17340c2c5cbbf0b17162c312cd270c4b0f14312c8330c4b189435fc76b0d7f344c34ac27109c5189649d8625902a061a2c5cba30b17174c12ac4690d7d04966ee812590660492123cd17048f09c4123c2550aad049649d81259a0604964a9826c80633774018c74700631cd4018cd250063162c018caa300630e34018c37900630e14018c247006334c4018c031024b20cc092c1250c4b189434acd170d2b347434ac4a30d2b20cc34acd030d2b24ec34acbf30d2b2fbc34acbf10d2b1aac34ac6dd0d2b152c34ac1bb0d2b045434ac0050d2b01ec34ac79b0d2b14bc11a4625906618966818625927618964a9826c81e303a407841259a06049649d8125997a04961b88125999e09b2018c247006334c4018cd250063162c018c3790063368c018c7350063345c018cddd00631d1c018cbbf0063349c018c3c5006320cc018c93b00632efc018cbc30063345c018c031024b344c092cba3024b2ee4092c625024b1e3c092c5e9024b1dc4092cb6d024b0d4c092c7cd024b1704092c823024b049434ac4ed0d2b347434ac953104d189649d8814848f3494123c745048f162c123cda3048f1cd4123cd17048f3774123c747048f340c123c93b048f1a54123cbb9048f2ebc123cbc3048f2e8c123cbbf048f349c123c3c5048f0f3c123c4ff048f00c4123cd13048f01ac123cd1d048f20cc123c2470c4b0eac312c2111a35091e68b82478146091e3c782478bd2091e3b8824796da091e3e682478c4a091e4118247848e21661ac88598b3e21662d18859841a046234acd250d2b1d1434ac58b0d2b0de434acda30d2b1cd434acddd0d2b1d1c34acd030d2b0bcc34ac69510b320cc42ac21110ab346c1d5484786d2211e34d88478d6e211e635884790aa0712420c07b0d5903960728118906b0b9c41ac39b106b452c172c2e305cb0b9441ac71b221d1a5668b86959a061a5649d86959a3a1a5634a8829879a20a62a5882997e620a65f88829814620a613888408d2b347434acd250d2b01ac27f42f39b460bce1c682f395460bce68b82f39a060bce49d82f385e61a561e68695997a1a560ce869588c21a565bb869589fe1a5634a882980d6347234ac93b0d2b20cc34acc6b0d2b0da434ac32b0d650bce1bc82f39b460bce1c682f395460bce68b82f39a060bce49d82f397e60bce5f782f397da0bce5f882f390520bce68e82f385e61a561e286958a4a1a562a586959a4e1a5634a8835906620d668188359276216234acc6d0d2b000c34ac1bd0d2b31ac34ac8330d2b0cac34acc130d290bce49d82f39b460bce1bc82f397e60bce5f882f390520bce68e82f397da0bce5f782f390660bce68b82f39a060bce41a82f39b460bce1c682f395460bce27f82f3908e0bce68982f380060bce68b82f390b20bce0b582f38eca0bce179885b80f6216e03c885b8d5a216e693885b8fc2216e1b4885b83b2216e1a9885b837a216e609869285e70464179c03505e70094179c2f3006d2166077817e908f1e3c423c771108f2db40bf483589de1282414c8331053345c414c6ab1053152c27f46ab9a2e1aae13886ab8146211a2c5cd250b171d142c5c7350b17345c2c5cddd0b171d1c2c5cd030b1724ec2c5c8290b17) (ReplayFast.packedGroup 6 0x3234193cd27064f18a4193c33b064f0f14193c07f064f0f5c193c06b064f1484193c4ad064f1294193c415064f01cc193c06f064f056c193c19d064f1184193c5d3064f11fc193c1ef07e9049e6ee8126850b0844142c22f050b1c8c68d41279066049a0abcd2702af188c2a641279a06049e49d826c82433774090c121024f24ec093cd03024f20cc1364125900a09b2090c005024300c4090ca9d02431d14090c7350243345c090cddd02431d1c090cd03024324ec090c121024b2fc4092c77d024b1da4092cd13024b0494093c155024f31b4093cc69024f32d4093cd1d024f0cbc093cbbf024f0674093cd27024f18a4093c37b024f0e1c093c3c5024f01e4093c0a1024f128c08c412597e2049654e81259a2e049668181259276049665e81258d2a04962e981259a4e04960ce81258a8e18a2090c97f02430014090c0cd024334c4090c03102432a74090c74502431cd4090cd1702433774090c7470243340c090c93b0243049c090c121024b346c092c94d024b3474092c271024b04940abc1d702af0a140abc15502af32d40abcbbf02ad0a1600282859a2e0a16681828592760a1665e82858d2a055e693815782a2055e20a81579a26055e0ce8732824b3474092cd17024b340c092c93b024b055c092c2850249055e68e815784e2055e14d81579a06055e49d81578aea055e0aa815788b6055e65a815782ae0492090cd3102430a6c090cd170243340c090c93b02431214090c121064f3474193c271064f2074193c285064f15d4193c155064f116c193ccb502af039c0abcbbf02af349c0abc62902af0cec0abc157064d0a1668b828599760a1634a82858dee0a16693828580d60a163148285879e055e03984aa824324ec090cd0302431214090c0050243345c090c94d024331b4090ccbd024332ec090c69502432ee4090cba302431ffc090c6f70243055c090cd27024318a4090c33b0243092c090c121050b09c4142c81d050b01cc2904121953a048614281218d3e04862a081218242132e2348460890b074c242c1cd090b3474242cc6d090b32f4242ccbb090b1ffc242c1570d3d049e4bf81279a06049e06681278062049e39a81279a2e049e6ee81278e8e049e49d812797e6049e5f68127824e121668e8485929a121663684859a36121634a84859a4e12161e284859b160a1220ac3090c510a1668d82859a3a0a1609b8285827a0a1654e82859a2e0a1610882858a7e0a165c082858eca0a1629782859a260a163ba82859ace0a1603c8285842a0a1608c82858d260a1636b828583560a161b4828585160a1634f8285984a0a162658284824f2fcc093c735024f345c093c127082b419420ac94d082b346c20ac1cd1039049e3a381278e6a049e68b812784e2049e84e812792fe049e3a28127819a049e68181278062049e6ee81278e5a049e3a081279276049e093841598d2105634a84159a4e10560a884158ee2344a093cd17024f09c4093cbed024f2fcc093cd31024f0a6c093cd03024f103c093c583024f2a74093cf53024f46a4093cf2b024f24ec093c125024f075c093c1cd024f346c093d03b024f1574093c957024f1594093c127082b323420acc8f082b05bc20ad10b082b06c420acd13082b054420acd27082b447c20ac7b3082b153420ac4cd082b1ff420ac4bf082b3f5c20acfbf082b093420acb81082b17e412ac3590f8d0936270824da0460936062824d804609363cf824d80260936063824d8bea0936209824d856e09363d2824d9f3a09367db824d9f2e09367d9824d9fa209362cb824da03e0936819824d8bb609362f3824d840e0936869824da1d209367e5824d8b1e093680e824da05e09362eb824d8bca0936102824da1a20936872824da206093688b824d8be2093620a824d8c0609362ef824d801609362f0824d8c1209361fc824d9a06093649d824da43a0936116824d845e093677a824da4160936057824d8ae60936112824d856a09367d7824d9f8e093614e824da0360936815824d8b4e09362f1824d84060936867824da1c2093687f824da2260936171824d849a09565bd82558fe61a4a126c409049b1c84126d14b073506c65f681b18ed606c629f81b188d206c60e281b1982a06c61178692824f0734093cd1b024f345c093c271024f2fb4093c005024f1a54093cd27024f0544093cd13024f1dac093c53f024f0714093cc15024d054668b8151878a138a093c1d7024f345c093c271024f2fcc093c1e3024f08bc093c693024f11a4093c11f024f1dac093cd13024f0544093c1270363018c0d8c3c1036313b40d8c4e303631f7442041279a62049e0dd8127909e049e03f81278c52049e093842882a3345c0a8c27102a3094c0a8c48502a31bf4093c7dd0a490496138852e819b1cd4066cd17019b1d1c066c125019b3474066c255019b2fcc066cbef019b2fb4066cbf1019b049c066c151019b06c4066c0cd049b12bc40e40cd84e20336066852e8363345c0d8c2710363340c0d8c93b03632e8c0d8cc61036314940d8ccb903632b140d8cd270363138c0d8c7711a25054639a81519a2e054613881518f3614ba093c125024f3474093c735024f345c093c255024f2fc4093c271024f2fbc093cbf3024f00c4093ca9d024f3774093cd03024f24ec093c187024f049c0a8cba302a331840a8ccb902a3))) (q (q (ReplayFast.packedGroup 6 0x1be5f9806f97de01be5f6806f97e201be00d806f9a4e01be681806f953a01be349806f804a01be1fe806f927601be4a6806f9a3601be03780fd89fe03f610880fc81a317e4068c76501a30304068c1c501a331ac06840fd8bf203f63b280fd8e0e03f63e380fd818203f60e280fd8aaa03f642980d185ea034665c80d194120346506863a80df2a74037cd0300df000c037c85500df06f4037c2f300df052c037c5f900db197c036ce0d0c7d009668b80259a06009649d8025884a0096211802587c2009627780258a4a00962a580258d56009622280259a3a009608780258356214200dcd3100372fb400dc29b00372a7400dcd170037340c00dc93b00370f1400dc3cf003718a400dc3af003713bc00dc2850037344c00dc16b0037054400dc079003709c400dc1190037347400dc94d0037346c00dc3cb00370da400dc6ad0037006c012cb810d25006e68b801b9a62006e68d801b8796006e689801b80f2006e277801b87ce006e1f5801b97e2006e5f6801b97de006e54e801b985e006e012801b80de006e00d806d8bfa00b2012cc2f004b0d2c012cd1b004b344c012c079004b2fb4012c4ab004b213c012c02500db0834036c77500db0b3c0c7401b9a3a006e68b801b9a26006e03c801b878a006e033801b80de006e1c4801b870a006e017801b803601b623b806d80da034619080d1892a034609c80d1849203461f280d1837a034614580d18da6034661480d181fa034630780d181fe034631580d186220346068827e8273270c09cc6170273183409cc67102730a2c09cc139090b053c242c66b0acd11de5098477941618ea1e5ca9d07972dac1e5c693079706ac1e5c2110ee90a16277828587da0a165f8828597da0a165f7828597e60a1654e82858ed60a163c182859b8e0a1629f8285909e0a161c482858d5a0a16096828584720a165b58284847317ac11cca9d0473071411cc239079715ec1e5c5550797346c1e5c4e90797159c1e5c3cb08ef305c23bc66508ef273c23bc9c91a69055e68b81579a06055e49d8157997a055e0ab847784e211de68e8477929a11de63584779a3611de681847784220ca654e832997020ca62fc832986560ca64068c5e82af340c0abc93b02af345c0abc3cd02af055c194c8f106530934194cd130653371c35641579a06055e49d81579a2e055e1e6815782ae0ca612683299a260ca66e386ac849b0544126c82f1a4d05963b581658f0205962348165901207120abc57502af340c0abcd3102af0a6c0abca9d02af047c0abc12d02af06d40abc46902af0a340abc46102af317c0abc6bd02af25dc0abc97302af30540abc22f0651049e68b81279a06049e49d8127824e055e65e815788ee055e13881579a3a055e47886b2824f061c093ca9d024f345c093cd03024f24ec093cbed024f049c0abc27102af34740abc17f02af2dac142412797e2049e5f9812782ae049e0c381279a2e049e2ab81278162049e68981278bd6049e26081279a4e049e093848482af34c40abc29b02af345c0abc1d302af055c0b2cd1d02cb09c40b2c1d702cb07340b2c1d502cb11dc0b2c165049b121469341659a3605965f7816589d205965f8816597e6059668b816584e205961268165830e05966988165953a05966818165927605960b285218a42150637b8541878a150629285418782150641485418fe615062ba85419086150603f85418cfe150618285418b5a150621285418a2e15061f48541868a1506269854189b21506349854187de15065b58541935e15062238541907e0712290cd170a4309c4290c4bf046911de68b84779a0611de49d8477879a11de23b85219a4e148625f823488ef10542d2424d96ea09365f6824d8c9e09364d5824d93620936693824d82a2344a0abc94d02af346c0abc211030d049e0c38127929a049e1088d1a82430334090c03102432a74090c73502433774090c74702431cb4090c74102431d14090cd03024324ec090c121024f061c093c12702af25fc0abd09d02af055c126c69502b7345c0adcd2702b70f140adcd3102b70a6c0adc93b02b718a40adc33b02b70f3c0adc24b02b713bc0adc24d02b72ebc0adcbc302b70f5c0adc4ad02b7164c0adc4a502b7167c0adc15b08ef132c23bc07b08ef192c23bc4e508ef253423bcd1d08ef09c423bc49d08ef01cc23bc06f08ef11dc290c1d50a43068c13244779a6211de09d847788ee0fd2272c2111a35132e27684cb9a3a132e4a684cb8422346a126cd17049b349c126c3c5049b340c126c93b049b32f4126c415049b2fb4126c4ed049b3474126c17f049b2dac14241579a62055e14d8157830e055e00281579a06055e20781578b06055e54e81579ea6055e8d481579e56055e68b81579276055e0aa815798da055e634815782de055e68e8157a0ca055e885815784e2055e1938157996a055e5f9815797da055e5f881578d56055e24281579a4e055e88f81578f66055e2a6815782ae093603d824d897e0936689824d84220936058824d9a36093681d824d8aae093608d824d8aba09364ab824d8aca0936127824d899a09367de824d9fae0932242cd17090b3474242c271090b34c4242c93b090b0f14242c415090b1124242c4ef079d105603d8234864f345c193c271064f15d4193cd31064f340c193cbaf064f2f0c193cbbf064f) (ReplayFast.packedGroup 6 0x103e39f8d1e87d71d1c68f43e58e6e34621e5c51d0e190ebe3948d16807b1db468c403b807600f20bfc17f1a31034e0698d2c873b11fc3d4434f919a1f6a194c7911a590c9e3bc87f68643206c68f431f90323452188c7931a2d0bce2fc8776856f016c2e741338ede14ba067c133019d0a6e2198d18830f235c0c3428b975e34620e6c77903990a1624c831e84ff31a433b425397e614f2126c16d0db5092637e8d1681fb43e407ed0fb01fb03f48794239a23e08e62c38239a1fe08e688c82398be208e669382398b3208e61cd8239a1b208e686b8239a29608e61718239a22608e63628239832608e64ed81bc836306c468f41cd976e07364d587f6836321140d8c8c505d906ae17e81ab89c2349a038c0711a2d063e284818f8ad6063e2ba8cbc82db129c68f41659a3e05964a686b482b734b40adcb8102b723542304155869605520abc7650ba505562ba8155999e052e698814b85360c1209ccd1f027322e409cc95b0d6904b63218644824f24ec093c39d1969049625382ec82434044090c1d32025043e68b810f84e21c2a07fc32d01ff055465a40cd8dc6345a018c34b006314dc1b8400f819a003e698800f8062003e54e800f8e8a003e39a800f9a2e003e6ee800f8e8e003e681800f9276003e00780ff974603fe5df80ff9a4e03fe1e280ff879e03fe1f080ff81fe043e402810f821e0486194812184da0486265812180f20486689812182ca1392087c805021f345c087cbbf021f349c087cba3021f2a74087cd03021f24ec087c125021f043c090c94d02433474090c27102430544090c1b11a25043e681810f900a043e5df810f9a4e043e5d1810f9a36043e195810f842a0f2a07fc74501ff003c07fc74701ff033407fc73501ff00c407fca9d01ff377407fc18701ff20cc07fcd3101ff345c07fcbbf01ff349c07fc3c501ff2ebc07fc3cf01ff0cec07fcbc301ff0f5c07fc5a301ff340c07fc3e101ff0f6c07fc93b01ff09b407fc15b01ff132c07fc07b01ff192c07fc32701ff23c468e400f9bba003e00780ff906603fa072cd1d01cb1184072c69301cb305c072cc1501cb2fbc072cbed01cb0da4072c1c501cb03940de40ff9a0603fe49d826c81fb43c407ec6cf0b350396635874e80e309c424e40259a2e0096699802580e20392007c121001f0334007cd31001f00c4007c745001f1cd4007cd17001f3774007c747001f1cb4007c93b001f25fc007c127001f055c007cbf3001f2fbc007cbed001f2fc4007c00f004b3114012cc33004b009407ec0c101fb1aac07ecd1d01fb253407ec2151a3503063f880c18a96030621180c1884e03061ed8308804b34c4012c29b004b25fc012ca9d004b1cd4012cd17004b3774012c747004b340c012c93b004b0d14012c33b004b0cf4012cd27004b1134012c0ff004b344c012c16b004b0304012c02501fb146407ec51701fb346c07ec54b01fb2534068c6ab1a39030619d80c19a4e030654e80c1867a030622680c19a2603064bf80c18e6a030668b80c19bba03063a380c19a06030649d80c1842a030668d80c1929a030668e80c184e2030612680c181fa03060198358801f1d14007c0cd001f34c4007c735001f1d04007c72d001f1d1c007cddd001f00c4007c121001f25fc007c127001f055c007cbed001f4274007c29b001f340c007cd17001f24ec007c00f01830cec060c33d0183349c060c10f01830094060c0c101a312fc068c27101a33474068ca9d01a32e0406840c181821ab2012c525004b0ffc01240c18676030669380c1867a030654e80c1823e030601980c188d203060e280c18bf2030207fc0ab01ff02a407fc0b101ff344c07fc5eb01ff371c07f410f953a043e6ee810f9a06043e1a5810f97021a4a07fc9ad01ff159c07fc34d01ff190407fc0f90b1103f62aa80fd840203f60e980c59a360316274867e80df1494037c3fd004b15d4182400f9a06003e698800f8536003e54e800f9a2e003e49d800f9702003e349800f8696003e0078025884e0096182801b8aea1492007cd31001f049c007c157001f2fcc007cbef001f2fb4007cbf1001f006c007cd27001f4874007cd03001f103c007c583001f482c007c573001f2e04007ca9d001f1a4c007c025001f0d2c007cfd7001f1384007d11f001f1c84007d023001f0a6c007c3f9001f3d4c007c023001f1e7c007c013001f46a4007cf2b001f345c007c93b001f0ff4007c3ed001f0fac007c3db001f0f84007c3e7001f13bc007c06f001f3474007d065001f031c007c0c5001f09c4007c06b001f13b4007c523001f17d4007c117001f12fc007c3a7001f20ac007d0f1001f104c007c6ad001f3bd4007c1cd001f0754007c24f001f094c007c2b7001f047c007c12d001f346c007d03b001f3ef4007c30f001f04ec007c7a5001f1574007cc15001f2254007c00f01fb12dc07ec4b901fb05b407ecf9d01fb02bc07ec34f01fb071407ec23901fb3e3c07ec60301fb3edc07ec22501fb133407ec1b701fb344c07ecf9701fb177c07ecfcf01fb0ad407ed10b01fb01c407ecfb301fb002c07ec59701fb3ebc07ec1c701fb3f2c07ec60501fb407c07ecd3501fb163c07ed03301fb28cc07ed01d01fb176c07ecbeb01fb40bc07ec5e701fb102407ec80301fb081c869406f9a6201be68b806f89de01be093806f82ae)) (q (ReplayFast.packedGroup 6 0x116a242cd17090b251c242c6270cf510ee207843b8a9613fa207c3e10a150ede03d83b78c460ede2428d268197032c68d42fd876e34920c2c013030b3f5c29640138046004e00981859f36061617e81859a3606162078185830a3e9217ec02305fb004c17ec4831f3506ae0d582fd9a4a0bf617e843b8876349a34ec4ab094119de09786779a2a19de68f867791a619de49d867790660bba011c0230a4f3d54293c1311ea5015602c805580aa149e365802c8877149c21dc43b1a25102620485728b3f11ec2cfc35b0b3f0cf42cfc5490b3f167c212458b8cb6162e055858b8892162e33b858a8d2b31ac65c44c3868a130e19d84c39a4e130e31384c28cef1f6468c4671861219ae28b85488ccb43ac332d1010ccb440c332d0f10ccb1b3c872465f81da197e255865f8376191e28b83048c8706bc65c434796fe0d1e41b83478ede0d1a31fc1d51a3916be05b85ae8c57124c315c497038513ee68b84fb95b613ea312c2350c4b047c3564617a28a185e1a291428c1f347c307c5190c1f1efc307cd1b0c1b22e43544609906e08d22a8cba30aa32ee42a8c3590aa31f1c2a8c8570f990f463e183d1901e1f1a1c5cd2d071722ec2a842bb87160aee1e882ba82d705ac68c439999760e667098cbc86af01ec1abc61f06af0d5c22442e3a1c20b8e1718399a1fe444a1cac39507310fce6848cb486473474191d06306470fec1f942c185820c8a302cd1d0c0b303c302cd310c0b153c302c45b0c0b00a422845cf952a34922d2c0271a29168614087ea8b3734742cdc94d0b3721242cdc5770b3706d435b41ad846a06b60d6864a8b331ce469645899a5a16265b686e68af70cf42bdc38f0af70f242114029812600a604280288adf11942b7c8950f951596098856582da0bb22abc3e1085115466968551981e154667c837086db1bdc1b6c3c506db0f241b6c36d1a4d0f9603c83e59a260f9603d83e587ca1546409855186d21ab22a3c47f0a8f0d4c2a3c74b09f90d460b6835186a209b2140c16d05030bb4140c6a90503382c1404541953a15061c885419a2a150609784228a7b342429ecacf197114de292853787fe14de2ba85ac8a5f22ec1d5437d825e0df6290837d8a960df61be87ec8a43109c290c4230a430e2425542b190660ac646a826c80b7346402dc77105350146028805b80b60ac227dc6270c8d0ac61588d2481070fa4041c13b0107020c2d644e5871a13961c984e59a4a13962fc8d1489c31864270c3e909c336ac27d44319a3210c63138430894f02b413243039a120bb213fd0f304ff1b3c878414590fe0516441814584fe05166938145860605160a284a783da129e25384e1882a138668b84e1826213860fb84e1878a1122253cd1f094f20cc68c41919a3a06460c0819198d61d0a0a2c191028b0c0c0a2c27f028b2fc40a2c883028b21dc0a2cd1f028b0d740a2cd17028b34b40a2c4a7028b34640a2cba3028b20cc0a2c231028b08bc0a2c215028b34540a2c7130289129e5d78d18890b345c242c4ed090b1bec242c3d1090b028c08743ed846215ba181cbf1060734b4181cd1f06071cd4181c2311a290a3e1c887fa84ff07b413f40e9894603a60dd80e99a3a03a6074828f98ca0a3e4a983de84ff142413fc87f04ff21dc13fc87504ff220c13fc88504ff2fc413fcbff04ff2ff413fc4e104ff09fc147cd1f051f20cc68c427f83ee09fe098827f9a5a09fe118827f845e09fe10a827f9a3e09fe68a827f9a3609fe39a827f8e5a09fe3a0827f9a2e09fe0a8827f84fe0a3e1c8828f871a0a3e1bd828f9a4a0a3e388828f868e0a3e2fc828f90020a3e3fc828f894e0a3e2b3828f97420a3e274828f851e0c0e24283038a9a0c0e2a5830380f60c0e08d830381ce0c4a13fcd2d04ff085413fcd1b04ff08bc13fc23104ff345413fc27f06072e84181c5bb06070d64181c34906071a74181c54906070d2c33f427f826209fe696827f9a3e09fe118827f9a2a09fe39a827f82a209fe68b827f842a09fe68d827f845e09fe0f3827f851e09fe272827f9a4a09fe242827f84ce09fe23d827f84fe1522133cd1f04cf09b4133c26706070d44181c94d0607256c181c57506071484181cd310607145c181c3e1029509fe1a5827f8e6a09fe68b827f8e8a09fe68d827f826209fe679827f930209fe698827f899e09fe181827f8a2e09fe294827f867a09fe274827f830209fe2a5827f884a09fe2c8827f8b4209fe1f6827f84fe14be074852f82fe116a272cd1f09cb1cd4272cd1709cb1d04272c72d09cb346c272c13109cb34b4272c71109cb0d1c272c80109cb1fe4272c47f09cb1534272c54909cb01ec272c34b09cb046c272c44909cb0f04272c52f09cb33cc272c98109cb34c4272c4cf09cb145c272c4e509d114be1e0852f875214be133852f9a3a14be630852f8946148e28b8d3089c321fc270c88309c1148668e8521878214861338521894614862ba845a89cb128c18944e19a26138668c84e1853613864198d1e87d734641f5c7e5046904c609883eb87d6345226dc35d08bd132e0db854c875f187c1d744a79126129e3d68566890b136c68c447786d21c9a222c051088b0d7c3e142ad83560ab2219c5511a59100637b8704841f1004107401380263eda207c0131f69008e011879e82d71e0c0b5c16b1a2504c6098840f9a2e) (q (ReplayFast.packedGroup 6 0xdc025c0470097012c1a1c76f068720cc1a1c327068716ec1a1c6b306871fa41a1c1e704c90266020809987d2026604c834381360d82194cd1f06530a5c194c8330d510bc668f82f190660bc635482f18bf20bc6178832989760ca628c86848533164c14cc4d30859089e419858483b312d40ecc33509ed069608981a581da069607381a58612069607081a581d606965df81a59a26069622481a58182069631481a58dee06962a581a5868a069619e81a58686069619a81a587fe069665b81a583ea069628b81a59a4a06962ba81a5837a069622b81a58b6606960b781a58532069632981a59a6606964d781a58ede069613c81a588560696419840c8333083c0cccd1f033334640cccbbf03330db430b413989ee04e620585ac80db347c036c20f00db3764036c66700db1954036cd3100db33cc036c06d02730ca4696406d873201b65fe806d910201b668f806d9a6201b6679806d841e01b66ec806d8cce01b632a806d815601b631d806d827201b6243806d98ca01b60ec806d844e01b64a9806d826201b6352806d8d4601b63a2806d8a4a01b60de806d8e2a01b62c5806d8a5201b6210806d838a01b6692806d983601b60d2806d888601b60cc806c8273220409ccd1f0273376409ccd19027304e4365c833069104e610781399bb204e668f813999e604e6284813990e204e65f881399a3a04e631d81398cb604e6055813982721b2e1bd86cb870e1b2e25186cb81d2044e089811a8273347c09cc5010273152409ccd1b02730d2c09cc95b027304e434bc697099d044e6bd81128c772efc68c4399841e0e6668f83999a620e666798399873218ee1e6863b9a32185e32d86178156185e07486178cee11221cccbbf1a310ca65f8832986520e6641283988bef0b141b045278ad20a4a233cbbf1a31083e4a18d1880df01bc107c27d041d0fde68c83f7842e0fde3b783f796e60fde5b4817e85cb31b4172cac5196d0b864e6806c841f347c107cd07041f01bc107c51d041f3764107c20f05c33474170cd1905c320f4170c2ed05c30eac170c6a305c3003c170cd1b05c334b4170c22105c320f4170cbad05c301bc170c51d05c33764170c21705c31dbc170cb7305c32da40bf420f84e201ba105c587041743fc105c0fd0417444c105c2e50417443c105c4670417082c107c5f7041f1b2c107d1af041f0b84107d1ab041f083c1fbc3f7102106ae0de81ab89d206aa037c06f0a4f347c293c2970a4f21f4293cdd90a4f341c293c26d0a4f20f468c4323935618ea0d5cc1d099d0486090832281fb06ac07e45058a4e141211cc617047306ac11c460382421d9a156c121055b185c15641038242040e2938102852b048414ac5270529077e29381de83bb149c0ee42b98a4e0ae2112c5270449161e0d5858684df149c13742b382420ace29382b2801706ac005429382420a4a0c2c1850c0704843014601824218060c286008da7048480d46cf8356433a365c6172291004e0098fce8047008c7ce46c580263f4234fc12120391a56090901e8cd706ac868460b8356434a233c617229510de30b914c8437008c7cd406f843601be037843788ce10de3358437886e182e0138d1e886f347c21bcd19086f376421bc60b086d19ae68c866b976619ae03d866b8aea19ae4a1866b997a19ae440866b906e08d2233cdd908cf196c233c0ab08cf119c335c3c90cd71124335cd190be3347c2f8c9330be320f4177446780de119e32d84678156119e23385f18dee17c622485f1826217c668f85f1926e06c2237d0fd08df4384237d1190d3d059e0ae816782ce070a1c0c3810cd5119e2ba8467975a119e65c846790f632fa037c06f1a3d115e69884578782115e2f8854a875314541d4c46f0a91099e6898267806a119a037c06f04cf099c1d4c6610753344c1d4c0ab075321f41d4c3a908af115c34ac76f1a310ea669683a99a1a0ea624781b084cf34b4133cd0d04cf199c133c65504cf2eb4133c93704cf2fc4133c0ff04cf06f4133ca8904cf2df412b420d801e0c82037cd0700df02ac037c06f041b2eb4106c20d04cf01ec133c60b08bd083624786c481d301ec22f406f926e01be5d6806f80de03a603d845e80df2eb4037c65500df199c037c0e900df24dc037cdd900df196c037c0ab00df1b14037c13100df1124037c11b00df1bdc037c5bd00df0f04037c50900df2204037cbf100df2ff4037c65f00df3474037c1d900df1a54037c1bd00df07d4037c54b00df01bc106c83d1a3101be01c806f875201be133806f80de083668d820d841a1b2e2a486cb84421b2e23f875a8d8b24dc0d840e9926e03a60d880e9826203a607486c580f6117a074c93701d3196c074c66701d31954074c0ab01d31124074c11b01d31494074c5bd01d30ecc074c3c101d321c407446bf8a52349232fcd310cbf039c32f45f18956191a074cc6301d31bb407445778fae11222a1c9330871105e68e8417922e15da200c16d08010e6e875839b8bc209fa020c03f00830104132412b8256347a171c947082d09fe30b827fa1d609fe873827fa20609fe88b827f8be209fe000827f873609fe2a1827fa29609fe13f82e28d7b056c35eca951a591ade09a86b7825234ca225ca9508950dfe469837e8d5f438434fd0f90a5b185c296d1151069142e68e850b83ae142e68e850b81ce) (ReplayFast.packedGroup 6 0x1f6133807d885a01f614c807d84ee01f6255807d813201f2194c2711a390bce27282f28357341c2f841979a62065e24b8197892609e20aec20302bb1b3c0aed0e701d1010e68e80438946010a00ac12f0af500460cb801182ba11b2006c015001b0034008c01103571adc27f40e98b0e03a687f80e981fa03a688c80e9800214b2037ce0b0d51010e131804380860982024c1ab1a35007668c801d9a3e007649b801d809200761e4801d803a01be698806f99e601be03780e9977e185a037c27d0091007600e806f809201be68f806f9bb201be68c806f88fe01be113806f9a5a01be128806f9a0601be33b8754803b346400ec049003b0f2400ec06f003b347c00ec937003b376400ec65b003b198400ec0ab003b2efc00ec329003b185c00ec76f003b20cc00ec0e9003b33cc00ecd03003b123c00ec113003b112400ecd2d003b07e400ec6a9003b00741a1cd1d06872534025c2151a35007668f801d852e0076696801d926e00762a7801d8cbe00761c3801d8a9200763df801d803a012a194c27d00910c362048582821b347c086c72d021b1aa4086c10d09750c0e102866a84af349412bd0f104af133412b42f18e8a0c0a172c23b1a590b86419800e85ab3c4416ac0f11e1d099e68f82679a120dd212bd0fd0d5d003e68f800f9a06003e00782ec841f0814107c203041f19ac107c6cf073501260f6804883eb0b4c1b041cd86761ef20d4c29d0da506660d4863c81ff02bc11240e38dee038e1e680e39c3e32da024c04901c734b4071cbf101c7083c071cd1f01c7340c071c65501c7199c071cdd901c7119c071c0ff01c70f34071c1bd01c72a24071c25701c70dc4071c14f01c7038c0ccc131033304bc0ccc30103331eec25d40e38cb6038e05580e381d21122024c8850091038668f80e18696038628c80e18f7e038634b860e80db3efc036c30d1f7901266ec8049841e012668f8049809201b603680e182da038607080e38262038e35480e3929a038e10a8d1a81c3199c070c65501c3083c070c04901c33464070cbbf01c3347c070c06d01c3196c070c66101c302ac070c0e301c303a4070cbbf01c30b94070c1bd01c307d4070c16d01c31124070c6f701c3152c070ccb701c300d4070cc6b01c307cc070c26701c300dc070cd2501c317f4070c48b01c32efc070c76f01c3086407040e3841e038e68c80e3977e038e68f80e38cb6038e05580e381d2044a036c04900db3764036c20f00db3464036c06d01c704c4071cd1f01c720cc071c6a901c72534071c2151a3501b6107806d9a3201b65df806d9a3e01b6074806c8077038c01d406d80de01b6107806d9a3e01b632a806d8cce01b603681998332073602481cd9a3207365df81cd85ca073616a81cd837a07360fa81cd9a06073668481cd8cb6073605581cd8892073637b81cd8a9607365df81cd996e073663581cd8cce073632a81cd85ca07360de81cd9bb2073668f81cd8cc2073605581cd8ede073641981cd8432073635981cd91e2073635481cd8d4a073635181cd81c207361c681cd8b3e07360fe826681c33494070c1cd01c10b5632d82d581560b56074811284f304ec13cc5150385069610186ce829b0d2c09d40e18c62038617081c48093083c024cd1f00933464024cbbf009303a4024cdd90093083c024c0e10093347c024c14d009301bc024c19900933464024c06d00931954024c667009333cc024cd0300933424024c6610093196c024c0ab00930124089401d82da007600e86b280933474024c0ed0093039c024c309009305b4024c1310093347c024c281009304bc024cd7b0093089c024cbbf00931dbc024c6b300930074024c46b009332dc024cac5009306f4024c1f50093128c024c049034b069413cc42d04f3164413cc5070a910696098827880931374024c5930859007668e801d81da0076073801d86120076094801d826a00766bd801d9a26007632f801d834a0076024801d834e00760d1801d85aa0076178801d8b5a0076187801d87ce007628a801d803a0ca616981c285e3344c178c4b505e30fa4178c2d300390b5604c82d58b5a0b5618782d588160b5628a82d589fa0b5604b81c284f30cf413cc40b04f3349413cc48b05e106960f38264829b37640a6cd1f029b06640a6cd19029b2efc0a6c65b029b34740a6c06d029b19540a6c667029b083c0a6ccf3029b34240a6c661029b02ac0a6c0e9034904e66ce85b281c3196c070c06f01c301b4070c65501c3199c070cdd901c3083c070cd1f01c30664070ccf301c3340c070cd0901c31984070c0ab01c33464070cbbf01c303a4070cd1f01c3089c070cbbf01c33474070c11301c303b4070c0e701c30c24070c1a501c304c4070cd7b01c304bc070c32901c3012c070c46b01c332dc070cac501c303840de407d8a9201f603e827881c304c4070cd1f01c3089c070c0e102730d6c09cc4f70273349409cc40b0273122c17840e18b26038614c80e1885a03863a980e1868a038669280e188be03862fc80e18916038650680e18c8203860a684ba809704d4025cd7b00973474025c0ed0097039c025c30900970384025c0eb0097347c025cd130097197c025c139009712d4025c4b7009734cc025c099009709e4025c2d3009701f4025c2c500970b54025c3e900971404025cd2500970034025cd1b0097)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac022c2b5008b149c1514025844a0ad200fc711003f1e3400fc2231a35007611d8d14801b347c006c00d003b24cc68c400d801a0076696801d8cc20076689801d803a007e693801f9bb2007e00f8025804a01161ea80458936011603e804597e201163e48d24804b0034012cdd9004900d6693803580f200d61e2844e804b34b4012c02f1a31007e68f801f801a007e6968d02801b003400fcdd9003f347c00fc01f004b009401ac035008b24cc68c40359a3e00d614b803584da00d641e8d18804b347c012cd07003f007c012c00d004b347c012c297004b3764012c937004b09b4012c8331a31007e00e801f9a4e007e68f801f9a12007e1e2801f99e6007e698801f926e007e006801f8cc2007e689801f80f2007e6ec801f8cb6007e055801f803e009668c80258676009668f8025852e00961138025906600963b7802585e600963548025842e00963e68025826200960cf8025819a00961e780258a52009668e80258b460096692802589fa00965bc802586ba05fa00fc01d003f349c00fc33b003f0f1400fcd31003f003400fc661003f344c00fc079003f196c00fc0ab003f007c012c131004b00d4012c04f004b06fc012c1950049007e68c801f9a3e007e49b801f801a007e14b801f9bb2007e41986a8801b007c006c00d008b1984022c01d008b3764022c65b008b02ac022cd13008b349c022cd1f008b24dc022cd03008b0114023c311008f0c04023c8331a31011668f8045926e01160178d18803f003400fc01f008b33fc022c51d008b3764022cd1f008b0114023c275008f3464023cd1d008f0c84023c83d008f2ebc023c6a3008f0eac023c3f7008f088468d4045801a011600f80458a3a01166ec80459a3201161068d1e803f147400fc00d003f007400fcd27003f376400fcd1f003f340c00fc01f008b3464022c76f008b20cc022c02f008b061c022c301008b0184022c3d50d7d00be1708d1e803f003400fcd1f003f340c00fc51d003f198400fc01d003f376400fc65b003f02ac00fc045003f160400fcd19003f349c00fc3d5003f11f400fcd1f003f0cec00fc02f003f175400fc565003f018400f4045801a011628e80459bb2011668f80459a320116419800e807734c401dc54f0c8d00d623e80359a2600d603c80358c5200d61e28035867600d61c380358faa00d608c803589ee00d601a803b885600ee25b803b806e00ee02680258232009601d80259a2600962138025818200961f38025806a00960128045808e00da00fcd27003f344c00fc079003f0cec00fc475003f0b3c00fc3d7003f0c7400fc05f003f030c00fc459003f08dc00fc1bf003f06e400fc119003f18a400fc4b1003f109c00fc03b003f007c022c309008b00a4022c175008b34cc022c035008b011c022c037008b011404ec09d02cd00460088d1e80fb1dec693402f8f5600be1138d1880231d1421c400d9a3e0036330800d9a26003600e800d9a4e003603c800d9bb2003632d800d8156003649b800d80fa0036006801182da0046008802f9a6200be030802f878a00be01780e181d603864a680e19092038635480e184da03860708101826204063518101819a040608c81018676040629481018c52040669281018afa040620b81018b3604062ba810199120406187810189aa040623a8101859e0406168810182760406193810183de0402075c2151a350266255842c805f347c017c937005f05b4017c011005f34c4017c061005f349c017c3c5005f344c017c079005f00bc04cc94d01331aa404cc1310133046404cc03b01330cec04cc1b9013306fc04cc3cf0133030404cc3e7013300d404cc0250133011c04cc1f3006d01861788d1e805f088468d40118022347a006cd19001b01f4006cd1f001b24dc006cdd9001b0034017cd07005f2ebc017c83d005f0bb4017c3ab005f1a8c017c3f7005f088468d400d80fa003668f800d926e003600e800d9a4e00366ec800d8cb60036330800d81560036419800d801a00be698801199e60f8a006cd1f001b089c006c937001b20cc006c267001b18dc006c76f001b0cec006c7b5001b1acc006c7e1001b0c2c006c219001b1254006c4f7001b0bcc006c1cd001b0f14006cd13001b01e4006c1d9001b1384006c00d002304c4008c52900230464008c0c100233494008c039002300d4008c63100230184008c7cf00230044017c17b02b1003625b800d8fc2003668f800d844e003649b800d90660036133800d867600361e2800d8ede0036689800d80f20036354800d929a003668d800d81320036030800d9a4a00361c6800d857e0036006802f8a0200be0fe802e8133088468d407d9a3a01f668f807d8cc201f6689807d803a01f6693807d80f201f632d807d815601f61e2807d819a01f603e809999e6026633b8d1880fb347403ec66100fb344c03ec01d00fb349c03ec07900fb02ac03ec65b00fb0f1403ec0cd00fb347c03ec93700fb376403ecd3100fb0ca403ec47900fb03b403ec0e700fb0c2403ec07d0133159404ccd0901330cec04cc42d01330b34255407d9a6201f668c807d9a3a01f6689807d878a01f623c807d81da01f6073807d861201f6075807d80f201f6066807d825201f609a807d9a3e01f649b807d835601f6113807d867601f631b807d89ee01f60ec807d896e01f6699807d9066) (ReplayFast.packedGroup 6 0x1c440fec32b03fb100c0fec4c903fb12fc39341278dee049e5678127864a349a06dcc2f01b7225406dc07901b71dd468a408b9a62022e138808b9a32022e419808b9276022e696808b832a022e45b808b8d7a022e2c4808b86de022e1b8808b88c2022e692808b9a4e022e1a5808b982e022e23f808b96ee022e06d808b8aca022e1a8808b824e022e39e808b8e8a022e68a808b8152022e04581fd83fa08361af820d841a10062a884018f4610062008cb483fb34540fec0a903fb09c40fe41279a32049e49d812790660bb206dcd1901b724ec06dc36f01b7349c06dc33901b711fc06dc83301b7065406dc8b701b7186406dc7b501b707bc06dccb501b732f406dc12701b7071406dc6f701b706d406dc6b301b71ab406dc2b501b705ac06dc7b701b701ec06dcd1301b702c406dc32501b7023406d43f18d1619fa06fc0a901bf037c68a43a9810e0d0a0cac409032b20cc68c4119837604661f8819481e34364078d0d701e3202c078c9cb01e32754078c3a901e31e5c078c11901e303c434d408d811a344a204cd1b08133464204c93b08130dd4204c2131a290f9614b813a85431b14150401380260f921f3c6c507c9008e0118fb28453008c7d8421b84363ec2112c22504510b9e173843685430a8434a43e58b2e1a5214fc29f0d3d0f5e2c7869e855f0abc28243d39a2e0f4e078811681d72b4c07543cd81da10ca1dcc59f1a59015602a8d1286870d0c68b404f9192013a1dbc2b50e2d04360868d148107020c69843a992520f921bfc37f1a3d0c7618e8d1e86170c2c68f439b8a5e347a0b2c1651a3d0aee09882ba844f231c113402f91b600ba071c3c901c50e6630f83b686ab0ea469642b184263452148ca950a8106461588d1e82ef05dc0c841bf837e347a089c1131a2d0a262848288820b34c4082cd1b020b256c082cd2d020b2354082c291020b1a84082cc0f020b2354082c38b020b1194082c355020b1e9c082437f929a0dfe48e826c86af2b5431a42df9a4a0b7e87982df85be11ba1a1c54b00e10ca64a68329923a06fa193c78506fd0c862f487cc863b1cd42db4311a2020c4633290f28447349c111c2230abd08de4ad8236861724fc1e341c183a6070625781c08413074c104c2090195081e103860a825b04b468a4307937218d217fcf8f05ff3e3417fc79505fd03fe7eb80ff9a3203fe09080ff8c0603fe06380fe85fb139c131415182a2349a168cd1905a31acc168c17f05a10bc63108c0685c3084c68a40018be6000600082e18e36445a0cacd27032b44840ca4269953a09a2168c51b04c902060408d1e859f01ec167c6f7059f1c2406642bf9a3e0afe3a282bf918e150a040c8b701010aee03d82bb8dea13b215acd19056b1ab415acdc70d6505d668a8175815205d668c81758a7e05d63b8817580b605d669281758d6605d611a81759a4e05d638a817586ae05d665c8175877205d64788175836a05d668e81758b8205d63558175842605d61db817586be05d61da81759a3605d60ba82b588fe15c214ec6f70e0509fe44c8d1a840b347c102c8d3040b24ec01742038026080e2cb82038d2a080e8198203830a080e2ed820385ba080e00582038436080e2fa82038826080e28282039f2e080e7d982039f96080e2c782038d3e080e81782038bae080e2f28203840a080e3358203a1d6080e2f082039f5a080e7e38203853a080e3698203a056080e2d382038bc6080e101827f8d9e09fe873827f84fe0ad688182b581d20ad615582b585460ad614982b58ad20ad615a82bb844a0aee05782bb9db60aee76e82bb8d1a0aee3478192808b02bc022429b97420a6e5db81c485330b1413142679a3e099e4198267927609b212bc361093900f63e1803d8f9a00f60cf803c847720cc11dc93b060108de1098d1a82eb05d406e41fd83fa043a111c7f909a107f612481fd81ce07f2106c35f041b014c106c7cd041b344c106c7711a3107f668a81fd9a4a07f61da81fd867207f606e81fd85f207f60d081fd810e20b2087cd25021f3454087c339021f0aec087c10f03fb0e0c0fec76301b901e63e580798abe01e63e2807982d601e6689807986be01e603c875e83b3073468d409381d632d2046c0530eb9022e045808d860a023604a808d811a045a045c08b0127024c08b41cd9a2a07366b580dc837f09b40dfcddd0d4d06e62098504835734b40d5cb6b0e450656183827e81cb34b4072c46901c905ee692817ba0c605ee10d817b9f6205ee362817b9a3a05ee1fd817b9f9605ee150817b8d2a05ee819817b8bb605ee2f3817b840e05ee305817b854a05ee209817b8a0a05ee7cb817b9f5a05ee7e3817b853e05ee34f817ba05e05ee2eb817b8bca05ee102817b8cd605ee332817b830a05ee2ef817b801605ee878817b8c0e05ee090817b840605ee367817ba1ce05ee074817ba1fa05ee155817ba23205ee151817b800205ee149817b8ad205ee15a817b844a05ee057817b9e2205ee787817b8daa05ee368825682eb021c17e41659176059207fc0ff0569059e68f816791920bb20accd1f02b32324136410184ea0f4a07dc44b1a5903ae37b80eb882a0332070c1a30385030e5df853c813b112404ec49d013b0f9468e405f959e1ba2027c47f009f1204027c5cf04a101161128044809b0ecc07d40479a32011e419829a808b)) (q (ReplayFast.packedGroup 6 0x2fe03c80bf9a3202fe04580bf8a1e02fe5c080bf9a4a02fe6f780bf9a2a02fe05480bf84fa02fe13680bf891a02fe48c80bf9a3a02fe1e480bf893a02fe03580bf870602fe25580bf867a10ba043cedb010f3b74043c7e3017d01e668a8079825e01e668f807980f2021e4198d1880f301e4043cd27010f347c043c233010f3454043c0a9010f0c34043c08b010f09f4043cd19010f0e04043c0a7010f0c1c043cd1b010f0e6c043cd1d010f0534043c0c3010f2a54043cd25010f021c0f2c26703cb0a5c0f2c23703cb16a40f2c58d03cb2efc0f2c49703cb24ec0f2c30b03cb2b3c0f2c2ed03cb08d40f2c05b03cb045c0f2cb2503cb04cc0f2cd1303cb18d40f2c1d503cb093c0f2c2c903cb154c0874087952a021e1cd80879a3a021e69380879a3e021e28480878a06021e2878087977e021e04381e5852e07962b781e58ee20792043cd25010f030c043cd15010f349c043c0a7010f347c043c6a1010f1234043c731010f1d24043cb1d010f2c94043c071010f088c043c635010f344c043c2c9010f014c043c2fb010f021c06e414d8736053668e814d8116053613e814d814e053668f814d8ba20536133814d852e053611b814d8b5205362c6814d977e053624b814d9276053611a814d82660536118814d83aa05360a68692860f084c68a4085810a0c1e044814a8447349c111c55f0447088c183c78d060f2eec183cba50419088e6938223875e088e183822283cb079468943818792022a03ccd1f00f301e41c0c8331a3101e604580799a3e01e611980799a2a01e60548079861a01e613e80799a3201e61c080799a3601e61cb80798a1201e628180798d7a01e623280799a4a01e603c839d912a099a1cbcd1f072f0ddc1cbc5a904cd0e061098d1486eb0dd468c41e59a2a079610981e59a36079611881e591aa079628481e58a1e07962e881e583ca0e0635e838188ca0e0606183818c0a0e062fd8d2486ef0f541bbc49b0b190c3618683779a3205421bac23506eb37c4358430d845a345217cc50905f3140c1c54195906617ba07ec58701f9036e45d837e8117036c045cd2d0117347c045c8d50117022c0cacd19032b20cc0cac3ab03290a2e1868d3081b7036c145c2151a3501f62f4807d8bf201f6689807d80fa349206dc0db0517347c145c8331a31036e04580db9a3e036e48e80db916e036e4a6826c811708cc045c0db0117022c145c22d1a29022e045828b85160be668f82f9907a3462145cd1f05170184145c93b1a31036e06d828b9a360a2e109828b9a2a0a2e0a88d1881b708cc06dc08b01b7347c06dc84501b7036c145c2ed051724ec68c40db964e036e1ba80db9a2a036e09780db8116036e14580db9a3a036e1c080db86ea036e68a80db8462036e69680db8466036e04580db9a3e036e05480db82ea036e0fe80db96fa036e34980db8d22036e68c80db96fa036e42280db84ce036e17c80db86ee036e06d83978c6634921c0c08b07030dd41c0cd15070308c41c0cd2d07032df41c0c233070307f41c0c1750703347c1c0c8450703349c1c0ca4107032b3c1c0cbad07032fac1c0cd1906ef24ec1bbc64304190dd60a88d1885fb347417ec27105fb02dc17ec0a305fb078c17e4373870234b2045c08b06e70dd41b9c22d06e734641b9cd2d06e7081468a41399a6204e61f4813982720dca1bac22f011505460a88d1e864b0494192c93b1a31022e0458d1e85f3329c17cccab05f32b3c17ccd2705f32b4c17cc6f705f309c417cc4e305f31cbc075420d86b21b1a0fecd2d03fb2db439241759a5a05d65bb817597da1a420aac00902ab075402b408b8116055669681558462055668a81559a32054649d815190660dd2093cd8f0a91043e68e810f84c2043e04184a281870e5c35c408b8116030e68c80c39276030e41980c3964e17ba045c08b018720cc68c408b8116030e49d8d188117022c061c5ef01871d14061c2311a29022e0ca808b916e022e68c808b9276022e419808b874a022e68c808b9066022e49d808b8bde022e68e808b8116030e68c80c39066030e49d80c384e2030e09880c38e8a030e68a80c38152030e061810f994e043e075810f824e1cba061cd1d01870544061c74501871cf4061c1310187022c061c1950187030c087cd1d021f22dc087cd19021f20cc087c509021f11fc087cb6d021f043c0aac93b02a9043e692810f9a2a043e054810f8ba6043e5df810f8f0a043e1bb810f821e349a0aacd1902ab06440aac47f02ab34940aacd1502ab02a40aacbed02ab14240aacd1d02ab09c40aac6ab02ab05d40aacd1302ab014c0aac33d02ab0e3c0aac39d02ab17fc0aac2f902ab0b141d440c39a32030e49d80c38322030e0a880c39a4a030e3a280c39a2a030e05480c38116030e41980c3832a030e45b80c38e4a030e34980c381b6030e44a80c39a4e030e3e380c38f96030e2af80c39656030e0618155977e05561af8155865605566898155836a0556223815585920eda0a8c19502a322dc0a8c27102a32e040a8c1ab02a31a4c0a8cd1902a306540a8c8b702a32e040a8c83302a312cc0a8cd1302a324ec0a8c19102a322540a8c71102a3055c0a8c12702a31cf40a8c13102a334640a8c93b02a332e40a8c15102ab04c40aacd1902ab20cc0aac93b02ab06540aac8b702ab22540aac15503fb) (ReplayFast.packedGroup 6 0xd9a190c91907c50c764a6850a85f7347417dc1d705f7075417d430792720f62174c8d505d33434174cb7d0ba10b661168d148517009c2c6401b80360a2e68c828b84e20a2e68e828b9a3e0a2e681828b841e0a2e68a8204841f347c107c213041f346c107c8330735063e14582e882eb160c174401b8036347a084c03d0213131c084cb81060d03fe68e80ff9252211a05fc1b50e4d02268118089843602261708089a06602262ed80899f9602267eb808987ae022681780898bae022616d8089840e02260c2808985ba02260058089854a022601e8089a35202260dc80899f2e02267d680899f8e02260d48089a05602262d3808985b2022607f820e8037006c044cd03011319dc68c401b803602266b180899a2a022668c82048037346400dc01b01133454102401b9a32006e49d801b9a06006e119801b807a006e118801b8426006e116801b9a36006e419801b8322006e0ca801b8756006e040801b852e006e698801b8112006e0b5801b803602fe26380bf970202fe5b680bf96ee02fe1be80bf9a4a02fe27980bf871e02fe19b80bf8a3602fe69380bf977e1aca00dc16b003734c400dc297003720cc00dc93b0037340c00dc03d00371f2c00dc56f00371e1400dc78d0037225400dcbed003702fc00dc1c500371a4c00dc3910037042400dc37d0037108c00dc01b0a1504260b5810992760426681810980661aca044cd0301133464044c93b0113084c044cd1b011320cc044c081011334c4044c23301130eac044cd1d011300f4044c0890213131c084cb8102130df4084cd250213075c084c52b02130804084c50906d9022668180899a32022649d80898426022668d80899066022604080899a62022611980898756022668e80898322022614b8089807a022608480899a4e02265df8089811205d61be817583ae05d62858175831e0802044cd19011308cc044cd030113084c044cd1b011308b4044c83301130eac044cd1d011324ec044c081011334c4044c1090113349c044cbbf01130644044c29701130654044c23101130d14044c33d01133494044c53f0113344c044c17501132a14044c089063b12fc18ec235063b1ab418ec773063b00cc18ec20d063b0d6418ec64d063b305418ec7c7063b1e6418ec509063b277418ec3a3063b080418ec153063b074c1f84089868a02266938089977e022669880899a3a022637b808986da02261ff80898a4a022629b80898a1202265f680898aea022626c808989a602262568089894a022620d80898a1602261828089838602262a5808987de0226044831d935e0c761d1831d888e1b820bacbbf02eb11840bac69302eb05d418ec1ab063b142418ec20d063b080418ec033063b075c18ec727063b1fcc25f41099a06042601e8109878a042619d810986fa0426211810983ae04261ca8108861b00f4186c3c1061b0e14211430b929a0c7214ec4d1053b0a7432b43078876349217dc4ab027101ce14b80739a0601ce06d8073891a01ce3d78d1c806b236c01ac509006b1f2401acd25006b346401acd27006b00d4039c07305f71c3c689409d82b63492039c50900e700f4039c33700e70f14039c77f00e70de4039c073013b067404ec3cb0139003e68f800f91ae003e49d800e85c33f2c15042659f2e008a01ec03d04cb342468f424f96f21f0a101d11f0407349c101cfd704073464101c3fb0407004c101d0330407176c101c5e70407081c101c43f040708d4101c6b304073cac101c61d04071f4c10142379a3608de0c085c6844722f4111c007044705a4111c35904470c8468940438276010e03f804281c33efc070cfbd01c3201c07041e58bf2079645e81e583ca088e3b982238eca088e1ac82238c621f1a0f2c70103cb0864318403d807a079669681e58462079668a81e59a3205420dfc919037f1efc0df414d87763472087c1fd021f3464087c35d021f15fc087c175021f12fc23b40bf977202fe5d181c481171e3c045c6930117344c045c34b0f61020e494817e80f32fb403cccaf02fd00f601e80799a320542035c2d5040500f668a803d825e00f668f803d807a01ae4198d18807b346401ecd15007b00f4035c23700d701e4035cdef04cd00f6045803d80f200f66f7803d96da00f65c0803d9a4a00f6041803d807a01ae5bb806b9a3201ae1e4806b852e01ae698806b9a2a01ae054806b84fa01ae0a6806b889201ae03d806b817e01ae68e806b8a9e01ae035810f8776043e1bb810f8b1a043e1da810f9a4e043e1ae810f892e043e49d810f80b6043e312810f8e4e043e689810f86a6043e3f4810f8836043e2fb810e817f346405fc39b017f381405fcd1b017f0f7405fc16b0aa9020e03c80839bde020e68c8266807b345401ec03d0107020c05fc95b017f084c68d40838116020e03c8083807a020e6f780838d42020e17080839a36020e59382f8807b02fc01ec297007b34c401ecd19007b022c01ec50f007b143401ec30d007b01e401ecb81007b349401ecb77007b2db401ecdef007b345401ec0a9007b09f401ec14d007b0f2401ec449007b01ec01ec1e5007b347401ec54f007b127401ec383007b021401ec083007b037401ec1d5007b0d7c01ec053007b099401ecd13007b146c01ec771007b1ac401e41e59a32079668a81e5873607961098d1a829b24e41e340bf9a62))) (q (q (ReplayFast.packedGroup 6 0x3464024c83300932354024c2ef009300d4024c01b00930f24024c27d00930124038c07300e31634038c07100eb033c03ac13300eb12bc1364049806a0122039c01b00e73464039c83300e72354039c07300eb346c0954073803601ce2a780739a3a01ce01880739a3201ce419807391aa01ce01e807385de01ce01a8073879201ce13e80738aaa01ce0b5807380e601d62118075884e01d62c9807580ea01e623f807996fa01e606784fc80eb00c403acd1900eb20cc03ac8d500eb006c03ac7c300eb139403ac0ef00eb118403acca900f101ce19e80739a4a01ce0c382b080e300c4038cd1900e320cc038c8d500e300f4038c2ef00e300d4038c01b00e30f24038c27d00e31634038c37700e3125c038cd2700e3033c038c13300e3362c038c1e300e3346c038c07100e73454039c07300eb01d4045c1110117043c045cd1d0117142c045c109011501d6263807589a601d618780758e9a01d629c869280e3006c038c27d00e300d4038cd1900e300f4038c83300e32354038c2ef00e30f24038c58d00e3033c038c13300e3362c038cd1b00e30d74038c37700e3349c038c4bf00e31ab4038c23100e307f4038c19500e309b4038c32b00e300cc038c0f906f900d668c8035927600d601a807191aa01c668c8071906601c61778d02806b346401ac93b006b00d468140438152010e2d280de806b00f401ac01b006b09f401ac3c9006b346401ac2e9006b235401ac075006b174401ac253006b023c01ac503006b142401ac15b006b349401ac4c7006b092c01ac371006b0d2c01acb77006b067401ac50f006b20cc01ac579006b15ac01ac751006b13f401ac351006b010c01ac2f9006b346c01ac071006b055c01ac32b006b00d4072cc6101cb12fc072ccc101cb0bd4072c33701cb2b6c0a64071906601c615480708087006c021c56b008715e4021c03d00870f24021c4c70087108c021cb770087140c021c50f00871434021c50900873464021c27d008734c4021c04301cb151c072c4b901cb0da4072cc6b01cb2e8c072c66901cb00d4072ccc101cb281c356408f9a2a023e0478d02819f0d74067c49b019f0fac693408f8036023e281808f8a12023e01e808f82b6023e2bd8d248063360c0184049815201260248d148063347c018c22d00633454018cd190063235c018c8330063340c018c031011f04c406740319a3200c64198031811e00c611680319a2a00c601880e58092039669880e592762052067c2ed1275012605880499a2601260518049816e0126055804991ae012668c8049807a012600d80498792012613e804989de012634e8049884e01266928049868a012613480498bd6012601380498e5a012649d8049867601262c680499a4e01261ae8049897e0126260804989f201264d680498b2a01263b5804988d201261a680498c8201260198049819e1ab2018c08f0063006c018c27d00631554018cd1b006308bc018c201006308b4018cd150063235c018cd19006300f4018c3c9006300c4024c04901cb34c4072c38b01cb303c072c4af01cb0704072cc9301cb0dac072c67901cb1b245f740499a3201264198049807a012600d804984fa01261e480499a3201260478049845a012668a80498aaa012668d8049845e012646b8049860e01261d5804982f201262248049822e012668e80498b1a012603d804989ae012649d804986ba012613680498c4a0126356804986ee012627880498c560126692804984f60126349804986e201262348049995a132a018cd1b0063074c018c22f0063235c018c42700631284018c42900633494018c03100930e2c024c4af00930704024c67900931a04024c67d00930cec024cd27009312fc024c0e5009320c4024c83b00932efc024ccad00932fbc024c54d00931c7402440e5902a32ba018c1d30063235c018cd3100630494018cdf3006300c4072cd1d01cb153c072c58d01cb134c072c5ad01cb0a5c072c24301cb1ad4072c735022d00c646b8031835600c60b28031861600c64a68031804e00c608b8031848e00c60bb8031862600c62c6803181ca00c6269803182fa00c62d980318d0600c66498030824b34c4092c8d7024b0c1c092c3ab024b05e4092c117024b3474092c58d024b090c092c4d30b59023e68f808e81f30a5c18e408f9a06023e119808f811e03e609880f9825e03e668c80f9906603e600d80f98a0603e628480f98ba203e61b880f98d4203e63e080f9897603e6108827e811f08cc047c125011f340c03ac0ab00eb02a403acd1500eb02c403acd1300eb17a403ac56700eb346403ac77100eb037c03ac73500eb006c03ac50300eb142403ac03d00eb0f2403ac27d00eb174403ac37100eb056c03ac4c700eb053c03acd2500eb109c03ac24b00eb01d4047c5af011f01ec047c005011f023c07cc4bd01f3173407cc0f9058306f4160c9b70583349c160c49b058104961198125824a340a19bc727066f08d419bc773066f0da43ef41798a9e05e62d48179804e05e668e817992321aa2092cd19024b20cc092c01b024b140c092c50f024b1424092c03d024b0f24092c27d024b1744092c19d024b056c092c4c7024b2df4092c7b9024b3494092c24b024b05e4092c071024b24e4092c735024b0cc4092c1250d8501c64198071889201c6038833780f60cde68e83379232) (ReplayFast.packedGroup 6 0xd62088035860a00d668c8035906600d60bb80358c6200d61e88035806a082201cc01b007334b401cc07d007308c401ccd150073155401ccd1b007308bc01cc2330073080401cc027007333cc01ccd310073341c01cce09007300e4047c3e9011f04ec047c5b3011f0a5c047c08f01ab11fc06ac47b01ab015c06acd2501ab002406ac5f901ab346406ac83301ab0f4406ac34901ab1dcc104408f87b6023e119808f9a5a023e2a4808f880a023e1fe808f8612023e2d0808f87da035201cc01b007334b401cc07d007308c401ccd150073155401ccd1b0073080401cc1d3007308bc01cc2330073009c01cccf30073382401cc4730073152401cc38700730e3401ccd250073010c01ccd19007320cc01cc6a900730fb401cc08f0073075c01cc03901ff347407fc17701ff092407fc7dd03c9023e00d808f9a5a023e01e808f88e6023e2a4808f871a023e692808f870e023e1bd808f800e023e100808f83a6023e119808f8aaa023e698808f8956023e060808f8a96023e04780ff8b6603fe1e780ff89a603fe69380ff935e0fba047c01b011f34b4047c03d011f1394047c38d011f0e1c047c37b011f346c047c0c1011f152c047c10f011f0d14047c3d3011f023c07f4043804e010e6798042811705ac045410982d604266988109803604266968109807a04262558109818204262d98109867604261f481099a4e022e0af808b808e344a03ec01b00fb363c69640739a6201ce00d80739a5a01ce01e8073895601ce03e80c0804f009c039c6771a31018e68a80638722018e1848063825a018e0028662804f0424013c02700c708cc031cd1900c701cc13340278212009e68e80278116009e00d80279a5a009e68c8027824a009e11980279066009e013806388fe018e23d80639a4a018e25980639a26018e20d8062822f0d2408b406388e6018e41980639276018e10a80638a66018e68d806384ce018e04083e4804f3464013c08b004f0424013cd1d004f20cc013c233004f24ec013c01b004f34b4013c03d004f0394013cd15004f04cc013c16b004f0854013c1e1004f346c013c267004f0e7c013c2ed004f009c031c0f900c7043c031c06302970f040a5c62902970aec0a5c43d1a4d04ce01e8133803604ce07281339a2a04ce0928133906604ce1198133927604ce6968133840204ce10a813383a604ce0eb81339a3604ce1338133873e04ce1768133810204ce4ac8133821e04ce3a081339a6204ce2a481338c5204ce02681338a2e04ce0608133869604ce6938133837604ce2a5813384ae04ce1a28133867a04ce5df8133897e04ce0f881339a4a04ce2fc8133935e04ce31a81338cae04ce5628133818a04ce3fc81338ee6093a092c01b024b08bc696411784623452088cd2702230d14088c33d02233494088c9ad02232de4088c7f90539043e1bd810f870e0d0a084c01b021334b4084cd1901df08cc077c21501df346c077c94d04cd03961188d2c819303a40c7408f9a4a023e0c0808f96de023e0cc80ca8117006c045cd8f1a5901f626c85b280f322dc1bf407585c6349a039c01b00e734b4039c21500e7346c039c0b700e7078c013404380e2052a013cd1d004f006c013cd2d004f0a5c013c95b004f197c22d401b807a006e00d80278086009e0138073989201ce70880739a4a01ce1c88073879201ce19e8073884601ce33b8d1880e303e4038c95b0191010e68f8043808601c64198d188087009c021c04300e304bc038cd1500e33784038cd1f00e33464038cd0300e3347c038c2ef1275012679580888087010c024cd1f0093346449d4043804e010e00d80438792010e02180498152012603b8d148087347c021c8d50087006c021c0710087346c021c043009304ac68140439a32010e01e80438036010e01380438722010e1e480439a3e010e024804391aa010e03880439a36010e1d280439a62010e2118043868a010e13e8043808601ce3ab80738eaa01ce19e80739a4e01ce68a80739a4a01ce25f807387d601ce39380738ee601ce118807380e601d6287807586c201d64d780759a0601d631a807585da01d60198075995a1932039c02700e72a14039c03d00e7006c039c3c900e709f4039cd2700e712fc039c39100e7155c039c42900e70f6c039c42300e70d14039c4ab00e70cdc039c00300e71e34039c15300e727743e34071804e01c600d8071879201c6109807180ee3452024c0270093006c024c75505b1010e5df80438676349a013c0271a3d00d62138035894200d61a280359a4a00d62fc832280631bac1e940279a32009e49d80279a06009e46a80278036009e13e802780e2009e01880279a36009e021802680630124018cd3100633464018c8330101009e03880279a32009e419802791aa009e01e802785de009e01a80278036009e13e80278aaa009e0b580278062009e5c080279a4a009e2bd80279a2a009e01385ee806300c4039cd1900e720cc039c8d500e70bbc039c01b00e70f24039c27d00e71f0c039c0cf00e7084c039cd1500e701f4039cbbf07d501c602480719a6201c668c8071906601c646a807185de01c601a8071803601c61e4807184fa01c62c6807186ee01c61ae80719a4e01c60678071897e01c63b98071826601c60e980719b1601c62578071846e01c668d80718de201c62dc84528093)) (q (ReplayFast.packedGroup 6 0x8d4021c6b300874874021c07b008712fc021c1a70087063c021c11b00870f04021c54b0087097c021c0e700870b54021d063040500e600d8039804e00e6679803980fa00e60038039804200e668d80399c1200e601a80399a3200e64198039846600e60b580399a5a00e62a48039845e00e61c38039871a00e62728039808600e608480399a4a00e638080398f9a00e6354803996f200e65b780398f0a00e61f680398ba600e604180d0806b05ac01ac01b006b058c01ac097006b026c01ac169006b039401acd19006b344c01acd15006b20cc01ac05b006b088c01acd27006b06b401ac3c5006b0cec18d40218036008610a8d2c800f01f4003c027000f33cc003cd31000f0fe4003cd07000f3824003c01b000f4834003cd2d000f0804003c555000f08cc003c231000f08bc003cd1b000f40ec003cd15000f3bd4003cfa5000f4274003c483000f1574003c035000f14cc003c515000f00e4003c131000f3464003c833000f1aa4003c60f000f0a5c003cd1d000f0754003c00700430384010c3e90043070c010c5ad0043102c010c4fd0043124c010c09f004302b4010c49500434874010d10900430984010d11f0043063c010c1070091001e00d80079a5a001e03e8007a13a001e11880079a2a001e01380079c12001e01a80078072001e098800799e6001e69880078402001e2aa80078466001e11780079f4a001e29a80078a66001e68c80079066001e3078007a0ca001e81d8007a046001e68d80078906001e10d80079dea001e2ae8007854a001e68e8007818e001e0578007855e001e7cb80079f5a001e7e680078542001e81980078bb6001e2f38007840e001e0ea80078d52001e07c800792b2001e4ab8007852e001e01e80079af6001e68380079fae001e1eb8007a05e001e2eb80078bca001e1818007811e001e6938007a23e001e02d80079a26001e0038021885a00860fa8070800f408c003c185000f4194003c5df000f002c003d0eb000f1784003c00700433474010c03d004304d4010c129004335ec010c1310043006c010cd2d004334c4010c51700430fe4010d20d004346a4010c34500430cd4010c33d0043102c010cd25004343c4010c5ad004317e4010c4b7004309dc010c3ef00431634010c2d300434874010c1bb0043128c010c18f00430eb4010c26100430ab4010c0210133442c04cc0b3013334cc04cc9f10133071c04ccd35013318740e5408f8676023e24c808f87ea023e19d808f8596026201cc01b007334b401cc027007333cc01ccd31007300d401cc5150073145c01cc07d007314d401cc34b007308c401ccd150073155401ccd1b0073080401cc1d3007308cc01cc03d007318a401cc04d0073349c01ccd1900732efc01cc039011f023c065c94d019703e4065cd1d01970304065c54b019706ec065c1d501970d14065c33d019712fc065c1f101970d84065c1c301973494065c009019726bc065c6350197326c065cac501970314065c78501971e34065c359019718c4065c32b0c9d023e01c808f804e023e683808f807a023e00d808f9a5a023e03e808f806a023e29a808f8c52023e693808f9a32023e5df808f9066023e88f808f99e6023e698808f8a2a023e28b808f8696023e2aa808f9a36023e118808f9a2a023e2ae808f8906023e84e808f845e023e7d2808f9dea023e81d808f8402023e0e9808f8466023e704808f899e023e254808f8d52023e33e808f8d02023e3c4808f8f1a023e1f6808f8e82023e795808f8326023e04780cb8386032e0ed80cb83aa032e2a580cb9a3a032e0bb80cb897e032e1958374811f34c4047c3f9011f006c047d20d011f0024047c807011f0cac047c089011f0fac0474039804e00e601e8039803600e6696803980fa00e601a80398a6a00e631480399a4e00e668c8039977e00e6419803999e600e66988039809a00e628b8039869600e611880399a2a00e62aa80399a3600e61178039846600e610080399c1200e601c80cb9302032e4ac80cb81f2032e06080cb8a96032e0dd80cb868a032e19e80cb897e032e1b080cb85a6032e69280cb9a26032e2fc80cb8ee2032e3c780cb8396032e08887cc8073001c01ccd2700732efc01cc8330073006c01ccd2d007308c401ccd150073346c01cc1d3007308cc01cc03d0073133c01cc4a900731aa401cc0cb007319f401cc68100731e2401cc3ed00731d0401cc1770073124401cc1d700730d0c01cc0c10073152c01cc36100730b0c01cc2d300730d1401ccd2500731654689403580fa00d62aa80359a3600d600d80359a5a00d61198035840200d6013803599e600d67048035806a00e609880398072035623980d59a32035641980d58d52035614b80d5929a035631f813a811f48740c74039826200e601380399c1200e600d80399a5a00e62a48039870e00e602180398d5200e64198d18806b006c01acd2d006b01f401ac231006b345401ac555006b346c01ac201006b074c01ac22f006b08cc01ac027006b33cc01acd31006b382401ac03d006b00e401ac1ef006b076c01ac1d5006b030401acd1d006b0cf401ac94d006b349401ac5f9006b00d4047c549011f11fc047cd19011f20cc047c177011f1f1c047c6f9069100d619e80359a4a00d62fc8035867600d669380359a3a00d64a6803583a600d61c88035880a) (ReplayFast.packedGroup 6 0xfe2ac803f8ab600fe020803f807e010e045804389e6010e69380438612010e19d80438a92010e2c8842c808334c4020cd2d0083070c020c51500831524020c407027100e600d80399a5a00e610a80399a3600e601e8039801200e60038039825e00e668a8039804e00e646980399af600e60988039840200e668c80398cee00e6419803999e600e635480399a6200e64a680399a3a00e60ea803983ae00e62ac80398ab600e618480398a9200e602080398b2200e628a8039837600e62168039838600e61b0803985a600e619d80399a2600e602d8d268063234c1a440278036009e6c78d2c80133464004c0270013001c004c01b001334b4004c03d001324ec004c009006305ac018c03900630394018c03100873454021c52900873494021c043009308cc024c833009317e4024c7c300932de4024cb6f00930854024cd1b00932004024c04d009306b4024cba3009334c4024c07b0093020c024c6df00930474024cd1d00930e1c1e640438036010e1178d2c8073006c01ccd2d007320cc01cc233022d00c668c8031927600c600380318aea00c61e280319a4e00c65df80318a4a00c667980319a6200c61e08031801200c60b58031804e00c600d80319a5a00c601880399f4a00e64198039811600e621f8039846a00e603d8039823600e612d8039842a00e668d8039890600e601c80438946010e1bd80408073006c01ccd2d0073427401cc215007340ec01ccd1b0073346401cc03d00730f1401ccd2700732efc01cc93b00731acc01cc0e500733bd401cc525007333cc01ccd3100730fe401cc3c90073487401cd20d007300e4021c18f008746a4021d02300873474021c0490087080c021c8f91e2100c61178d2c80133464004c93b0013009c004c0070013006c004cd2d001300f4004c20100131554004c233001308c4004c22f0013346c004d03b00133454004c8330013010c004c52900133494004c5f900130134004cd31001300c4004c47f00131514004c34900131f14004c62900131dcc004cd2700130d64004c4bf0013002402bc2f500af18fc02b404d99e60202021cd190087006c021cd2d008708bc021c833008708c4021cd150087074c021c93b008715d4021c3c50087349c021cbbf00871494021ccf3008734c4021c043009b3474026c049009b2534026c47b009b05dc026c1e51a49010e1d980438036010e696804383aa010e0eb8042809300f4024cd19009324ec024c3c50093349c024cbbf00931494024ccf3009334c4024c3f9009300e4024c01b00934834024c3c900934874024c18f0093447c024c3c10093408c024cfd7009334b4024c22f00933e94024c4830093086c024c3e7009340cc024c5db009320cc024d09d009308c4024cef500933454024c233009346a4024cd1d0093418c024c94d00930fec024c5e7009305dc024c68900931aa4024c20700930794024c7d300930fb4024c74100933494024cf2b00930dcc0354039878a00e669380399a0e00e65d685248063009c018c01b006300f4018c0d30063001c018c57500631554018cd1b00630804018c1d3006334b4018c23100631b7c018c39100630e1c018c03900633474018c91d0061010e2a580438612010669680418ab2010628b804180ae1522018c94d00630f7c018c03100830f4c020c3ed0c8900e60eb80398ab610d2013c01b004f363c696402196fe1722003c01b000f34b4003c03d000f009c003ccf3000f34c4003c007004302ac010c0a9004302c4010c4ef00433454010cd130043234c010c5e9004300e4010c021008304c4020cd7b00831914020c26b00830e44020c42d00830cf4020cd2500832a44020c2150083346c020c4e900830014020c5af0083145c020c5b3008313642a44021800e00860518021816e0086013802199e600866988021803600866968021807a0086020802180e6008629880218a2e0082020c027008333cc020c0070083028c020c03900830104021cd1b0087006c021cd2d008734c4021c03d00870304021c0b10087344c021c0a9008702ac021c22f0087010c024c517009314d40104043867a010e69280438676010e6938043935a010e1a280439a2a010e2f4804391a6010e69680438a92010e1c8804380c6010e1848043889a010e2b380439326010e002804396de010e2748043864e010e56a80438536010e31a80438c463462020c01b008308546964039803600e66c78d2c804301342d74007804e001e67980079a0e001e70480078036001e6968007800e00860b58021804200e609780399a2a00e646980398072010668d8041806a010602080438692010e4198d18808304c4020cd31008334b4020cd19008320cc020c6a900830a5c020c94d00830104021c3e9008709e4021c5ad0087102c021c4fd008707842534039842a34b2010c007004305ac010c01b004334b4010c23300433464010c8330043045c010c01b004334b4010c039004314d4010c01b004334b4010c027004333cc010cd31004300e4010c5150043145c010c03d00430394010cef50043341c010c00700430084021cd1b00873824021c03500873464021c8330087120c021d03b008705ac021c3f900874834021d1a90087408c021c62900870134021c22f0087349c021cfa500874274021c08b00872efc021c43f00870fac021c1c30087)))) (q (q (q (ReplayFast.packedGroup 6 0x7401fcd2d007f232401fcbf1007f00f401fcd07007f24dc01fc259007f00fc020cd25008316f4020c33d08450076020801d9a2a0076002801d803a010e4628043807a010e5d78043907a010e6838043926e010e021804987ee01261af804986fe012605481d8808709c468e4041803a01060028041868e01066928041801a01063b78041918a01065d78041907a01066838041926e0106359804184e2010668e8041843201063f080418e3201060208043910e010e475826680831424020cbfd00832fc4020c4630083346c020c47b0a01007600e80418086010641e80419a0e0102021c2711a39010619486c0807f001415f403d9a0e00f6002803d926e00f609881b0807318e401ccdcd04d500d60298035856e00d6689803586a600d60d984d0806334b4018c56f02b1009e04280dc80470e54175401b96fa0ada002c0051a3d00264a6860c800f06fc003c60f000f33cc69840059a3200164198005800a001e13880079a3a001e28e80078036001e6968007800e00260988009825e002668a800991a600263548009929a002610a8d1a800f008c003cfa5000f00f4003c005000f09f4003c007001333cc004cd3100130fe4004cd070013006c004d20d00134874004c18f001309c4004cd1d00134274004cfd700133464004c51d001334b4004d1a90013408c004c0310013346c004d03b001322dc004c94d0013120c004c6a90013009c004c39100130dec004c39300130e1c004c38d00131394004c10d00133454004cef500133494004d0f100131574004c73500131d04004c009006b3cac01ac0d902f5009e0028027a13a009e1388027a0c6009e81180279fae009e68c80279a3a009e1fd80278026009e819802784fa009e003802799e6009e6838027804e00d60188035a07600d62ed80358bce00d61038035830a00d62f68035801600d601180359f4a00d668d8035890600d610d80359f9600d61eb8035a05e00d62eb80358bca00d61818035a1d600d62f080358a3a00d645b8035929a00d63548035807a00d6698803587f200d600d8035a41a00d690e8035831e00d66968035a35200d631480359a4e00d688f8035977e00d602d8035806a00e62ae80398e6a00e67958039846200e677a8039854a00e60448039837200e615380399f2e00e60f280399f5a00e66928039a1e600e609080398a5200e623d8039867a00e61b98039a20200e60d280398a9600e6873803981d200e600b8039856600e618682d4806b006c01acd2d006b08c468a4031803600c610a8d2c804f07ac00240238036008e1178d2c80134274004c2710013418c004d02300130614004cfd700133464004cd1d00130fec004c013001340cc004c5ed0013002c004c5db0013179c004c2070013181c004c2d5001317d4004cf2b001306e4004c0af00130894004c02300133f2c004c3d7001340bc004c5d700131794004c30300131994004c001001300f4004c3f90013359c004c51d001346a4004cfad00130484004c1a50013439c004c0e9001343f4004c2ab00134464004c52d00130a8c004d0f900130a4c004d0e1001315a4004d0d90013435c004c80b00130094004c1dd0013272c004c51100130bfc004c009004f1e5c013c5d3004f18543564009a1b2002686b80099396002668c80099a3a00264ea80098f2e00268d480099a4e002608c8009878a00260788009802e002664482b4800f0014003c271000f3474003cd19000f006c003c0ef1a590016002800790663462002c009000b02a4002cd15000b0014003c47f000f02c4003cd13000f009c003c00700631dc468c40278036009e1178d2c800f234c22a4005800a001e4198d18800b0024002c0a9000b3454002c8d3000b009c002c01b000b34b4002c031000b3824002ccf3000b34c4002c005000f04c4003c0df000f1aa4003c391000f0a5c003c549000f145c003c60f05f90016018800599e6001669880058012001605880059a26001605480059a2a00162f4800591a600160138005814600160558005800e001600d80059a5a001601e8005818200161a280058676001619e80059a4e00166928005935a001610a8005845e001668d8005864e001601a80058722001618480058822001618f80058ace00160488005800a00e604a8039822a00e65b7803989d200e603d803985360d5a01ac01b006b34b401ac03d006b1b7c01ac549006b145c2a54031804e00c6018803592763462018c009006302a4018cd150063234c018c0a30063001c018c01b006334b4018c2150063346c018c26d00630ca4018c08100630a5c018cd1d006334c4018c55b006319c417e40278036009e6c78d2c80130024013c12f004f3454013c01b004f34b4013c035004f009c018c16b00633464018c8330061009e01a802788fe009e0138039801200e609780399a2a00e60988039803600e66968039840200e62aa8039846600e611780399a3600e623d80399a4a00e62fc80399a3200e649d8039906600e63e380398d5200e61a480398f1a00e64a68039865600e60aa8d1c806b00d401cc93b1a3100d601e8035801200d609780359a2a00d600d8035800e00d6013803591a600d66bd8035826200d66968035842a00d668d8035807200d601a803f9a3200fe33b803f906600fe679803f8d5200fe698803f852e00fe4a6803f9a3a) (ReplayFast.packedGroup 6 0x10e2b2804384fa010e017804385160c92017c16d019d006e017801b9a32006e002801b926e006e003801b9a2a006e281801b8792006e419801b8036010e14582ec8037001400dcd150037003400dc0070037004400dcd190037089c00dc7ab0037349c00dc3c9003719dc00dc5290037349400dc043003720cc00dc01d003700bc00dcbbf003724dc00dc01b008f0cc4023c0b10891010668a80418b1a0106145804180721b7a017c27d000d0076002801d8ede3462003c007003b11fc00ec005003b24dc00ec8c5003b346400ec833003b0074017cd2d005f0944017cbf1005f340c017c391005f0db4017c2ef005f18a4017c077005f349c017cd15005f2efc017c45f005f07b4053401d9a320076002801d800e0076113801d84623452003c007003b0074017cd0301c9007668c801d800a0076462801d800e0076097801d926e007600e802f97e200be1b6802f8a5600be692802f970200be011802f8c5200be693802f977e00be22f802f83da029a011c39100470e4c128401d81ca001e003801d9a5a007668a801d9a320812003cd19000f0014003cd15000f24dc003c02f000f3464003c01d000f0104003cd1d000f09c4003c005000f1dbc003cd15000f0034003c937000f231c003c0070047221c011c1d3004720cc011c12700470134011cd1b0047011c011c131004719dc011cd7b004733cc011c6a9004734c4011c2970047222c011c5170047008c02bc26b00af349402bc5e900af0cf402bcd1300af10b402bc05900af164402bc29905ed011e13880479066011e00280478ede011e49b80478c52011e6938047977e011e0238057887e015e22f80579a26015e03d8057897e015e058805781c6015e2918576809b049c026c271009b0014026c937009b147c026c501009b1464026c507009b07fc026cd31009b33cc026c677009b0db4026c629009b01d424e40419a3a01061388041800a01063b780419a2a01060068041926e01064638041800e01064438041906601061bd8041870e01061c6804180720106272804180820136251804d9a4a0136098804d8e6a013602680579096015e44680578f9e015e3188057835a015e03d80578732015e02b8d12809b085468d401d800a007668c801d8ede007668a801d801a007649b801d918e0076003801d910e0076424801d842a346a003c833000f0014003c76f000f3454003c8c7000f0034003c937000f1424003cbf1000f0514003c039000f1404003c549000f08bc003c1f7000f07cc003c1ed000f346c003c04d000f0bb4003c007003b1aa400ecd31003b326400ecd1d003b01ac00ec517003b117c00ecd25003b01ec00ec071003b349c00ec761003b00743e64071800a01c649b8071808e01c621f80719a2601c62bb8071822601c66bd8071894601c6162855280d71c44035c8930045018e44986a880b70ee402dcd7b00b70d6c02dc2770ea5015e08a80578226015e1d980a0809320c4024c95704d9010e68980438efa010e311836480830e44020c4e50acd00e61c8803989ca1912008c0111a31008e01c8d14803b224c1354011800a00463b78010803701ec11a4011800a0046008801b9a5a006e464801b97e2006e41e801b9a0e006e49b801b8602006e011801b81b6006e68d801b803a006e07d801b857e006e692801b9a2a006e00d8041815201060e68041818601065be8250803b001400ec937003b20f400ecbaf003b004400ecd2d003b2fc400ec8c9003b341c00ec167003b056400ec023003b010c00ec321003b34c400ec301003b0074020c5bd00830104024c5b10891010e00280438dea010e3778043903e010e4758886808302a4020cd15008313bc020c25900831284692403f80f608d2013c07f004d008e0028023926e008e6838023907a008e5d780238022008e696802397e2008e464802382ce008e01f80239a3a008e18080238b7a008e0118041819a010603d8234807f1bd411a402383ee0012008c233002320f4008cd0700230014008c93700230bbc008c011004708c468a4011804600460028011926e0042011c22f004700fc011c02300830104021c2311a2901060028041926e010668380418b7a01062118041868e010619e8d24807f001401fc22f007f1dbc01ec38d007b139401ec0211a49008e41e8023800a008e49b80239a0e008e0a282ec803b0074011cbaf004720f4011cd0700470014011c937004700f4011cd2d00472fc4011c8c900471dbc011c27100473474011c00500470104011c6b300470864011c00d00471f84011c0231a2900f600e803d807a00fe1c98d14807b001401ec8c7007b003401ecbaf007b20f401ecd07007b24dc01ec03d007f00fc021c76f00830014020c6b30083221c020c8eb04d900fe1388d1c807b001401ec8c7007b20f401ecd07007b24dc01ec14505d90076002801d803a00f6696803d97e200f601e803f975e00fe683803f926e00fe01f80419a2a010605480418082010e68a80439a5a010e4648043907a010e3b7804396fa010e2e5804386be010e0e680438062346a020c005008334b4020c8c900833454020c83d00830104021cd1d0087087c0fd40419a2a010605480419a5a0106002804184ea01061968041996a010616780418742010611a8041836a0106197804196ca01062328041843e1f4201fc005007f)) (q (ReplayFast.packedGroup 6 0x4603782ec801b17a4006c5f9001b344c006cd25001b016412240078466001e0068007845a001e0068007800a001e00f80079a5a001e5f88007926e001e68c80078046001e00380119a12004600d801186a200462b2801182da00462c480118ede004601a8011807e00465bb8011805e0046008804183f201060208043977e010e693804382560dda020cd1d00830014020c76f00832fc4020c0a9008303ac020ccc1008315d4020c1e705a1004601780119a3a00460028011800e00460068011803e004601180119a3200463b780119a5a00465f88011926e00460548011803600460b680118022010668480418aca010601f804188fe010601a80418d7a0106692804186de010669380418672010602080438086011e1ae80479746011e2a88047878e011e082804786be011e12480478a8e011e073804781da011e15e8047876a0682021c0eb19690106109800c805f001c017c023005f006c017c16d005f342403c4023801a008e1098d1a8037003400dc22d0037346400dc005003724dc00dc00d0037007c00dcd2d00372fc400dc023003702a400dc01b005f00bc020c00700833424020c01100831af4020c589008320cc020c23b00833494020c339008300fc020c47f0083170c020cb7700831ed4020c17f0083126c020c22b0083024c68e403f9a5a00fe5f8803f9a1200fe49b8030806b09c40214023800a008e3b78d188037001400dc01f003734b400dcbf10037001c00dcd09003724dc00dcd270037346400dc36f003709f400dc00d003708ec00dc01b0047008c01ac0a709b5006e68c801b9066006e020801b805e006e002801b803e006e696801b97e2006e003801b9a12006e008801b926e006e00d8035868a00d61a0803589ea00d620f8035809e00d659280358ade269a00dc0410037001c00dcd270037346400dcbbf00372b3c00dc02f0037003400dc0350037014400d4035800e00d66848035800a00d600f80359a5a00d65f88035805e00d668c8035926e00d66938035808200d641980358d7a00d66928035801a00d65df803580be00d65678035806200d600d803596ee00d61af8035806a00fe0c585ba8037003400dc0070037342400dc23b003720cc00dc0050037007c00dcd2d00372fc400dc937003702a400dc2670037054400dc3c7003700fc00d404386fe3472020c00500831dbc68c40158a9a005600a8674805f346c017c2130019008e1ae80238dee008e2bf83f28037253400dcd1d0037033400dc6f70037256c00dc2970037001c00dcd090037001400dc9370037024c00dc01d0035007e118800c803b15d400ec5a91971006e0138100802b0b24692400d800e003668a800d9a3200366848150800f0014003c937000f001c006c00d002b34b400acbf1002b232400acd03002b006c00ac015003b349400ec599003b007c00ec351003b0074011c15b004705b4011c01500473494011c3c900470a44011c4dd00471d34095401d800a0076006801d9a5a0076681801d803e007600e802397e2008e00380238036008e00a80239a4a008e09780239a32008e05480239a36008e0b680239a5a008e464802382b6008e5c080238722008e0e6802386be008e0cd8216803f006c00fc007003f0f2400fc12f003f346400fc01f0047349c011c023005f029c017cbbf005f0014017c93708bd008e13e8006803f006c00fc12f003f001400fc00d003f34b400fc8c9003f004400fc007003f1eac00fc629003f11fc011401d801a0076002801d9a5a0076003801d8036007600a801d9a4a0076681834e8037003400dcd2d0037340c00dcd19003719dc00dc01b003b346400ec005003b003400ec007003b0f2400ecd2d003b340c00ecd15003b24dc00ec76f003b20cc00ec1f9003b033c00ec28b0329006e13e8006801b0014006c8c5001b006c006c007001b328c006cca1001b340c006c3c9001b0014006c937001b0074006cd19001b003400fc015003f04bc00fc393003f1e1c00fcd25003f108c00fcd27003f0d1400fc0a7003f153400fc635003f26ac00fc2e5003f001400fc76f003d0036003800d8a060036021800d82da003668c800d800a003668a800d844e0036006802f803a00be00d802f99e600be698802f800e00be650802f993a00be681802f879200be49b802f8ede00be443802f849a00be0e9802f805e010609880418502010635480418072010628080418a92010668d8041929a01064448041831201060fb804183e6010628b80418b52010638880418f9a0106131804188ba010669280418bd201060328054805f00bc0204043800e010e28180438086011e09880479a32011e0088047800a011e68a8047844e011e00680478036011e67980479a62011e6818047926e011e3b780479066011e01c80478d52011e28080478a92011e0c480479a36011e02d804780d63492021c00700870044021cd1900870014021cd150087089c021c7ab0087349c021c01d0087006c021cca1008724dc021c76f008720cc1f5401d84fa001a00dc2330037006c00ecd19003b001400ec937003b001c00ec3c9003b04bc00ec787003b349c00ec01d0087029c021cbbf08bd007e419801f8e22007e00f8043903e010e0918043836e071200ec27d000d006e00e801b800e006e1e4801b800a006e49b801b9a2a006e281801b8036) (ReplayFast.packedGroup 6 0x344c00ac171002b05cc00ac54d002900ee68d803b9a2600ee003803b9a2e00ee68a803b818a00ee3d0803b86b200ee02a803b836e00ee0da803b8916005600a803b8cea00ee65b803b850e00ee1788288804b34c4012c273004b153c012c03b004b106c0cb4019842a006681d8019a046006668d80198906006611780199f4a006610d801987ce006681980198bb600662f38019840e00660c280198bbe00660058019800e006679480199dea006668a80198aba00661528019837200667cb80199f5a00667e6801987ae006681780198bae00662f280198606006687580198bc2006601a8019a41a0066698801987f200668d480199a26006668b80199b1e006619d8019859a0066142801980da00667e380198352006681580198b4e00662f18019834a006687380198032009629a80258a2e0096244802581ee00960dd8025802e00960eb8025804a010e1008043831e010e139921c803334c400cc3f900330a5c00cd0230033001c00ccf290033345c00ccef50033363c00cc01900870134021c201008709cc021c04300974874025c103019100e668a8039800e00e668b80398e6a00e611980399a3200e6419803985da00e66818039802200e6698803980c200e6354803980b200e66898039815600e60528039817200e601c804b89f6012e693804b8676012e244804b8376012e10a804b845e012e28b804b9a36012e093804b88fe012e23d804b8eb21712004cd19001320cc004403d9a3200f6419803d9a3a002668a8009800e002668b80098e6a0026004803d842a346a01dcd310077347401dc54f007700ec2c6400f8ee60952006cd15001b001c006cd17001b003c006c4e5001b17e4006cd25001b11ec006c00d007b349c01ec43f007b20cc68c403b9a3a00ee68b803b8dee00ee1df803b807600f6034803d814a00f60eb803d840200f6028803d8cb61a6201dc3bf00770ec401dcd31007712ac01dc03b0375003e007803d9a4e00f6003803d9a2e00f668c803d906610fa007c00f007b211401ecd15007b001c01ecd17007b08cc01ec06f007b08bc3e1400f845e003e68a800f800e003e68b800f8e6a003e119800f9b1e003e68c800f9066003e3e1800f8f9a003e1a4800f80be003e031800f8dca003e788800f801e00f6354803d929a00f610a8d1a801f3454007c007001f345c007c735001f20cc007c233001f0164007cd13001f196c007cfd7001f408c007cf29001f3474007d065001f00f4007c273001f4274007c011001f0bb4007c6a9001f4874007c00f009734c4025cd0900974834025c18f0097012c027d1a9009f0fe4027cd13009f0b34027c285009f0cec027cef5009f3454027c483009f1574027c893009f1fec027c391009f049c027c515009f145c027c0e1009f1224027c1bb009f005c012403d800e00f668b803d9a2a00f632d803d815600f6166803d850a00f6010803d8e6a00f6119803d9b1e00f6100803d883600f603286a88043008468c4031908a00c2010c16b00433454010c233004320cc010c349004308cc010c05b00430164010cd130043001c010cd17004305ac010c06b004310c4010cd27004300f4010c1690043057c010c83300433454010c7350043363c010c00d00431f0c010c021009f1e74027cd25009f0044027c2ed009f34c4027cbe3009f0d54027c7f5009d01be5f383d880d73454035c83300d705ac035c23300d70d24035c00700d7345c035c06b00df0bcc037cd27087d01ae68a806b80b601ae419806b82d601ae119806b869201ae02c806b9a2601ae0b4806b82be01ae003806b9a2e01ae39a806b9b1e01ae3e1806b8f9a01ae031806b8c4e01ae693806b867601ae008806b85da01ae354806b9a6201ae625806b87d201ae27e806b892a01ae0e1806b842a01ae28a806b9a3601ae2a4806b91260a3a032c29700cb0cec032c4af00cb0134032cd3100cb0fa4032c51500cb1a1c27e4063833e018e11a80638c96018e0d68063831a16fa02fc03900bf09ac02fc64500bf314402fc50100bf018c68d40599a2a016600380599a2e016639a8059902e016630f80598cb201662f480598ac20166238805984d6016609f805880b705ac02dcd1500b7001c02dcd1700b71cd402dc23300b7058402dcd1900b7344c02dc31500b7187c02dc65900b711c402dc5e900b709ac02dc64500b7050c02cc14901e9001649c8005926600160028d1680af010435940559a2a015639a805591720722026c4af009b34c4026c04d00ab346c02ac94d05f501463178d1c809f3464027cb69009f1c64027c32b009f20fc3e6404d839e0742023c03f008f047c21f40258bea00960dc802584ca00961708025a06600967e580259f2e00960578025804a011e7d780479f8e011e14f8047a05e011e2ee80478bce011e1038047830a011e16e80478016011e0d48047a056011e2ec80478bca011e1818047a1d6011e2f08047806a011e13780478526011e2b680478bc6011e0d28047a1ce011e07480478556011e1518047852a011e81d804784423e92021cd3100873c3c021c53b008703dc021cd1d00870f84021c517008708f4021c241060901060d386fe807f346401fcbbf007f189c3564035a1d60c42018cd0705d900be5d786088047001c68f401f8722007e1c9801f871e027200dc93300371dbc00dc8330061))) (q (q (ReplayFast.packedGroup 6 0x2fbc00ac213002b346c00ac233002b340c00ac37f002b099c00ac3a5002b006c00ac73d002b04c400ac019002b358c00ac4eb002b0054018c06700630e24018c52100631b34018c71f00630efc018cd2700630074018ccb90063189c018c03f0063011c018c1b500630d64018c20d00631e64018c1fd00633054018c141006300a4018c13d006304dc018c173006305bc018c67b00631534018c66d00632a94018c62d0ce500a668d8029851a00a605e8029990a00a633f80298ac600a6141802981e600a60858484802b004400ac22d002b346400ac833002b34b400acd03002b001c00acd17002b1cf400acb7d002b13ac00acde3002b2ebc00ac5b5002b344c00ad09d002b084c00ad03b002b3e9400acd1b002b120c00ac21b002b3ca400ac019002b017400ac1b9002b3e5c00acfad002b3f3400ac2a1002b006c00ad023002b40cc00ac5db002b3f5c00ac3d7002b40bc00ac5d7002b0b6c00ac207002b180400ac2dd002b002c00ac233002b0dfc00ad065002b179400ac303002b43ac00ac5e1002b00d400acd1d002b099c00ac297002b003400acbed002b142400ac3a5002b05d400ac3f9002b46a400ac131002b3bdc00acd63002b482c00ac087002b007c00ac003002b01a400ac1d7002b005c00ac0f7002b0ae400ac1df002b06a400ac293002b008c00ad02b002b0a8c00ac56d002b07a400ac581002b0aac00ac2d7002b487400ac1a5002b15cc00ad0e7002b03f400ac587002b03a400ad0ff002b446400ad115002b0b9c00ac025002b007400accb9002b00b400ac395002b109400ac01500530d8c014cd25005317fc014c053005300ac014c029006300dc018c41900630974018c07b00630b1c018c7270063068c02040159a260056634801582de00561ac8015a21600563cc8015841600568908015802a447a016cd2d005b07f4016c4c5005b31a410640259a5a009638f8025959200961c884c480473474011c1d700470a5c011cde300470084011c20100470074011c16b00471bcc11a40219a3a008620d80219a3200860eb8021893e0086100802182d600860b48056803f0e9c3f3400d9a5a0036681800d9a320036696800d800e003668b800d9bc60036008800d845a00360c8800d852e0036107800da0ca003668e800d8e7a003600f800d8426003668d800d846600362c4800d906600361d2800d9fae003600d800da0460036794800d8262003600c800d9dee003681d800da13a0036010800d801a008e2d4802384e6008e0ab80238b12008e68c80239a5a008e2b780239702008e5bb8023898e008e6928023867e008e28980238c96008e28d849e801b1624006c833001b0fe4006d1a9001b120c006cfa5001b482c006cd2d001b4874006c2e3001b2ebc006c157001b2ee4006cd27001b063c006c56f001b0874006c33b001b1b34006cb81001b019c006c7e30019008600880218426008668d8021846600862c480219a3200864198021800e008668b80219bc600860118021996a008601080258de60096195823480473464011cd2d0047001c011cd170047378c011c01100470644011c2970047083c011cd1d00471cf4011c01f0047084c011cd1b004708cc011c589004720cc011c131004716a4011c27300470f0c011cd270047189c011c3eb00471c9c011c77300470cac011c51b004700cc011c49f0047108c011c42500470efc2554021996a008665e80218de602fa00dc0070037345c00dc73d0037378c00dc1310037004400dc22d0037084c00dcd1b003708cc00dcd2d003707e400dc1f3003707b400dc1e70037051400dc0210037346400dc83300371dbc00dcd030037162400dc01f0037006c011c1910047131c011c2970047108c011c6f700471094011c023004b0d74012c3311969008e5c080239a4a008e5bb802396fa008e23f80239a32008e27e80238b26008e1688023887e008e5d180239a4e008e22085468043346c010cd2d004334c4010ccf90043256c010c1911a31006600c80218e6a00860118d16803334b400ccd190033001400cc1951a05005618b8015863200b2009c3bf1971004669680119a06004611980119a32004600380119a2e004668a801190660c1a004c0090023001468c400d854a00360dc800d845200367e5800d87ae0036817800d8bae00362f2800d860600367cb800d9f5a00367e3800d83520036815800d8b4e00362f1800d834a0036873800d80260036819800d8bb600362f3800d840e00360c2800d8bda0036005800da1d600362f0800d806a0036000800d85be0036074800d81ee0112004cd8f00133454004c0070013345c004c73500130084004c23300130034004cd1900131dbc004c0590013344c004c03d00130024008c8330023004400ac031002b1aa400ac297002b00e400ac025002b0bb400acd03002b018400ad09d002b419400ac773002b1d9400acfd7002b085400acd1b002b256400ac957002b006400acd27002b13ec00acadb002b00fc00ac627002b2efc00ac651002b197400ac649002b005401dc1bd007713a401dc043007700ec025c34b0097051c025c59d00971fec025cd2500971394025c47b024d010e06b804383a6010e14180438402010e433804390d2010e43580438c26010e30d80438d76010e36c80438512010e11f8043996e010e0da87ee802b) (ReplayFast.packedGroup 6 0x2e8c005c5510017349c005c54700170d7c005c1a10017026c2204003802a000e0088003845a000e68c80039066000e10980039a36000e11980039a5a000e681800386fe000e8328003801a000e5f68003800e000e68b80039bc6000e1d280039fae000e00d8003a046000e7d280038906000e79480038032000e02e80038372000e7cb80039f5a000e39e80038262000e77b8003a076000e84e8003a416000e00780038006002e5df800b9746002e693800b841a002e2b8800b8046002e1c881fc800708cc001c011000708b4001c2130007346c001c0070007345c001c00d000734b4001cbed0007003c001c01500073464001c8330007340c001c37f00073474001c26700070a5c001cde300070124001cbef00071424001c3a50007006c001cfa50007120c001cf2900070064001c05d000706e4001cf9700073eb4001c73d00071cec001c72b000704c4001cef7000740ec001d09d0007358c001d20b000716d4001c01d0007344c001c00b000707f4001c69300070834001c45100070f6c001c3e100070004001c6cd0007000c009c021002700b4009c273197100061fc8001a352000669380018002004e01f80138376004e2908013836a004a005c0070017345c005cde300170044005c22d00173464005c833001716d4005cd13001734b4005cd03001708cc005c2670017084c005cd1b00170074005c00d00172fb4005c00f00170054005c37f00174194005c29700170124005cbef00171424005c3a500173f5c005c73d00170fe4005c01b0017408c005cfa50017120c005cf2900170064005c05d001706e4005cf9700173eb4005d1a900171cec005c72b001704c4005cef7001740ec005d09d0017358c005d20b00170e54005cc3100171094005c42300170f6c005c3e10017008c005cd270017189c005c03f0017011c005c001001706ec005c3bf001732e4005c1b500170d64005c79900170504005c029001705cc005c16f006100066898001843600067e68001854200068118001a06600062ed80019fae00061eb8001a05e00062eb800185b6000610380018c02000616e80018016000683280018bca00061818001a1d600062f08001806a000600080179a3a005e001801780ce005e3f18017802e0096010802581ee009615c802583be00961398025835200961498025a43a00968158025854600962b68025831e0096155802585ae00960d28025a1ce08e2011c42500470f84011c4230047086c011cfcd00470a84011d0330047176c011c3d7004740bc011c5d700470b6c011c20700471804011c2dd0047002c011c5e500470c0c011d0eb00471784011c03500470fe4011d1a900470f0c011c6cd00470ef4011d21d00471f8c011c017004703dc011c18f00470ae4011c1df004706a4011c293004740ac011c2a3004715b4011c2ab00470b5c0ae400f9a5a003e681800f9a32003e419800f9bc6003e1a2800f8676003e19e800f9a4e003e692800f8c4e003e5df800f887e003e01f800f8c6a003e019800f841a003e007802393ba07f200acd2d002b340c00ac011002b346400ac233002b099c00ac297002b001c00acd17002b378c00ac213002b346c00ac833002b0e9400ac73d002b04c400acb7d002b2ebc00ac01f002b007400ac01500470f6c011c451004716b4011c69300470e54011c4df0849007e696801f9a06007e56d801f9a4e007e19d801f8d9a007e0018024802b005400fc007003f345c00fcde3003f004400fc22d003f346400fc833003f2ebc00fc5b5003f344c00fcd2d003f2df400fc213003f346c00fc233003f340c00fc049003f003400fcbed003f0dfc00fc267003f142400fc3a5003f006c00fc73d003f1cac00fc131003f006400fcd63003f007400fc01f004732e4011c0370047008c013c02700570d64015c20d00572134015c183005707f4015cc1500570e54015c141005700a4015cd2700570cec015c02b0839009e68c80279066009e5d780278b6a009e696802796fa009e6818027836a009e0d98027807e009e35680278d66009e693802780f6009e0b580278986009e3668027811a009e00180279a4a009e1b1802c804716d4011cd1300473464011c35f00471114011c05300471e64011c00f00473494011c78b004706d4011c1af00471ab4011c61117d5007e6f1801f9a32007e419801f975e007e2da801f9a26007e68e801f852e007e39e801f8262007e139801f8046007e2c6801f877e007e199801f803e009e0dd8027805e009e39380278066009e013803986be003a01bc13d006f001c01bcd17006f378c01bc011006f08b401bcd19006f20cc01bcbaf006f16d401bcd13006f34b401bcb7d006f003401bcbed006f2fbc01bc213006f346c01bc233006f340c01bc37f006f006c01bc73d006f04c401bc019006f358c01bc173006f31a401bc16f006f00b401bc359006f083401bc395006f30c401bc84d006f1e6401bc183006f050401bc4c3006f345c01bc031006f01ec01bc627006f00dc01ccd27005700ac3664031872a00c609b8031827a00c633d80318cda00c633780318ce600c605a80318c5a00c61418031954a00c633f80318a9a00c605d86cc802b001c00acd17002b378c00ac011002b08b400acd19002b20cc00acbaf002b16d400acd13002b34b400acb7d002b003400acbed002b)) (q (ReplayFast.packedGroup 3 0x60088001845a000668c80019066000610980019a36000611980019a5a0006681800186fe0006832800184ce000614b8001800e000668b80019bc600060248001801a00065f6800197de00062848001874a00067eb80018036000681180019f4a000624180019e52000600c800180ba00060dc80019f2e00067d680018e7a000639d80018e56000609880019dee000681d8001a13a00066b18001a4160006001800196da00065c08001898e00066928001871e00062078001884a00061ed8001801600062da8001803a000601180019a4e0006000800f865610fa005cb8100173494005c47f00170d74005cbbf0017) (q (ReplayFast.packedGroup 2 0x340a000c001000734b4001cd19000700140ca40018002000e4198d1880030044000c2130003346c000c0070003345c000cde3000308cc000cd2d00030e94000cd310003001c000cd1700031cf4000c13100030044000c2130003346c000c233000334b4000c00100071bdc001c01f000714ac2d54001802a) (ReplayFast.packedGroup 0 0x1a3e000600080038012000e11880039a3e000600080039a5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002000000000100020002000000010220100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002000000000100020002000000010220100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002000000000100020002000000010220100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 57, 64, 97, 113, 128, 169, 253] 0x2000000000000000000002000000000100020002000000010220100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
