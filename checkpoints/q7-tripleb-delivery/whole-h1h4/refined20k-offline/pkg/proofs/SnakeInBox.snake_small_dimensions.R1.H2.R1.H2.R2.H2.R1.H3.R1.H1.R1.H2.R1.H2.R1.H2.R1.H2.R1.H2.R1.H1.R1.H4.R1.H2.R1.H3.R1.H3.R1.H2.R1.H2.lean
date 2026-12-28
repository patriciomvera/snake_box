import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023f44087d)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe05b924c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x145e84286)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc4d82302)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12d653278)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfadee25c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x165ec4298)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb4561234)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11de34270)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xeb5cf252)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd219431845) (leaf 0x153ea028e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x123896)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13a66d4d8)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x105e04262)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x181efc2a8)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 5 7 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 1 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 24 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c678c7)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1368bc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1288a0)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x10815f) (leaf 0x14c69128a)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x121812)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xffdf83ee)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1736df2a0)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xbd5732e4)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xca15422843) (leaf 0x125643484)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12c828)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15deb4294)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1428d4)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1338b6)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x2b7)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 3 6 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(start h 3 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec4e89b)) (leaf 0x1021f43d875)) (.fork (.fork (leaf 0x820e41a829) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe2dbe37a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x148e8a288)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc8589310)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e8cc)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x16c6d129c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb8569236)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xa611421803) (leaf 0x121e3c272)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xeedd63aa)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x149862)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x124898)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1418d2)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10960b414)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x188f0a2ac)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 62 [61, 64, 58] (by decide))⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc738e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1378be)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xe7dc8250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x122894)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x102dfe3fa)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x17aeee2a4)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc157b2f4)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12964b276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12d8aa)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x161ebc296)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xdd5b3364)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x142e7e284)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10e615266)) (leaf 0x1ae33c63847)) (.fork (leaf 0x104177) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e895)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x111e1c436)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12781e)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x144858)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xc6d8623e)) (leaf 0x115197)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12fe5827a)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1696cb29a)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb6565234)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11fe38270)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1566a5290)) (leaf 0x1ea3cc5a875)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xd5da4246)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13b66f4dc)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x107607262)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x185703604)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x117e2826c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe6dc6250)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xce595242)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e6627e)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x101dfc260)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1776e72a2)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf4de2258)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x15eeb6294)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdc5b1360)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x141e7c284)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10d613266)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x2bf)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe3dc037e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x149e8c288)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xca58d240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x133e6027c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x16fed829e)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xba56d236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a844)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf0dda256)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd95ab248)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e675282)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x10a60d418)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x18c7112ae)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 25 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb255d2b8)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11be3026e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe95cb252)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14785e)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd1d9c336)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x140850)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc357f23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13c8c8)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf8dea25a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c868)) (leaf 0x2023e470881)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xdf5b724c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x144e82286)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10fe18268)) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43a859) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2b44e88d)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11161b434)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe0dba24c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x146685286)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11f88e)) (leaf 0x110197)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13d84a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14d8ea)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb5563234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11ee36270)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12a8a4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea19431845) (leaf 0x148860)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13ae6e4da)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x106605262)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x184f022aa)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee39c6b8c7)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xe65c5250)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xcd593242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13f84e)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x130830)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11d80a)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xca13424845) (leaf 0x126645274)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf3de0258)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15e6b5294)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdbdb035e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14167b284)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10ce12266)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x2bb)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394568a5)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe35bf37c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14968b288)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x120890)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14f86e)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xb956b236)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122e3e272)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12b8a6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x159eac292)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xd85a9248)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13de74282)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x109e0c416)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1578fe)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb155b2b4)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x129822)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x15069928c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd159b244)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13866927e)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1538f6)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11e88c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xa212423809) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1626bd296)) (leaf 0x2023f470881)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x12689c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x143856)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x134838)) (leaf 0x1a232463889)) (.fork (leaf 0x1021e43b869) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c5b897)) (leaf 0x1f61ec3583b)) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11361f26a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe25bd24e)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x148689288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc758730c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x130e5a27a)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfcdf225c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14e86c)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11b806)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x10210418821) (leaf 0x1398c2)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee5d5254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1576a7290)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xd65a5348)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13be704de)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x108e0a264)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1568fc)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 61 [53, 29, 125] (by decide))⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 47 6 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c728e3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x118e2a26c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe75c7250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xcf597242)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13766727e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1528f4)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xc05792f0)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf5de4258)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xdcdb2362)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x14267d284)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10de14266)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21dc33837) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5b8b3)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x115623444)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c1380)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1458da)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xcb58f240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13466127c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x150870)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xbc5712e0)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x124e42274)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf1ddc256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14a864)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12581a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f677282)) (leaf 0x1ea3b4728c5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x10ae0e41a)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x2b3)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 14 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0xb355f2bc)) (leaf 0x19626c45883)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x138840)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xea5cd252)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x152e9e28e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd2d9e33a)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x139e6c280)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1318b2)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1548f8)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc3d802fe)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12c651278)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12e82c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1656c3298)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xdfdb824c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x145683286)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110619430)) (leaf 0x1d236464889)) (.fork (leaf 0x1021e434839) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 0 7 (by decide))⟩,(up h 69 [65, 77, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc4087f)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11161b268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe05b9370)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x145e84506)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11f80e)) (leaf 0x10d197)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12de54278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x165ec4586)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xb4d62234)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e635270)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12a824)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1546a128e)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13ae6e280)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x105e04406)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1558fa)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c678c7)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x116e2626c)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe5dc4250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x14c691520)) (leaf 0x1ee3d4798b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x121892)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e624c2)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1005f93f0)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbdd742e6)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x125e44274)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12c8a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdbdb024a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x140e7a284)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10c611266)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x2b9)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec4f89b)) (leaf 0x1021fc3d877)) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe35bf24e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x148e8a512)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x120810)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x132e5e27c)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12f8ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x16ced229c)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xb8d6a236)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12263d272)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12b826)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1498e2)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xd7da8248)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d673282)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x109e0c264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x15787e)) (leaf 0xf616c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 63 [64, 61, 59] (by decide))⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 2 4 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb0d5a2b2)) (leaf 0x15623445883)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11a62d26e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe7dc838e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14fe9828c)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd0d9a244)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1035ff260)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x153876)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11e80c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf75e725a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x161ebc576)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12681c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10e615428)) (leaf 0x19231c62889)) (.fork (leaf 0x1021e43b875) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 15 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be35c4f897)) (leaf 0x1f61ec3585b)) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13583a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12789e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1448d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc758723e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13065927a)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfc5f13e0)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1696cb594)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6d66234)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x139842)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xeddd4254)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x156ea6290)) (leaf 0x3e83f07c0f51c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xd5da4346)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13be70280)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1328b4)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x15687c)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 61 [53, 45, 125] (by decide))⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 47 5 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc6b8d3)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11862926c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe6dc638a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xced96242)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x136e664ca)) (leaf 0x1121dd))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x152874)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xbfd782ee)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf55e3258)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdcdb224a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x141e7c4f6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10d613424)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x63e)) (leaf 0x720dc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 38 4 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(finish h)⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc5a8b3)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe45c124e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x149e8c516)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xcad8e240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x133e604be)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xff5f725e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1706d929e)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbbd702de)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf15db256)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15b6af292)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd9dac248)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13ee76282)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x10ae0e264)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x18ff1862e)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 3 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 25 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0xb2d5e2ba)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11c63126e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe9dcc252)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1478de)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xd259d338)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1408d0)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x131832)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x154878)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xa212422809) (leaf 0x12be50278)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf95eb25a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c8e8)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xdf5b736c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x144e82502)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110619268)) (leaf 0x1b234464889)) (.fork (leaf 0x1021e434859) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f88f)) (leaf 0x1f61ec3985b)) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x111e1c268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe0dba372)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x146685508)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc658523e)) (leaf 0x114197)) (.fork (.fork (leaf 0xda14426845) (leaf 0x12f65727a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xfbdf025c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x168eca29a)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb5d64234)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11f637270)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xecdd2254)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1488e0)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13b66f280)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x106e06262)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1857032aa)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 61 [57, 45, 125] (by decide))⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 13 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a8d3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe65c5388)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcdd94242)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13666527e)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1308b0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x176ee62a2)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xca15424845) (leaf 0x126e46274)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf45e1258)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdc5b124a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x14167b4f4)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10ce12422)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x2bd)) (leaf 0xf61ac1d82b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c5b8a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe3dc024e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14968b514)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc9d8c240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13365f4bc)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14f8ee)) (leaf 0x7506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb9d6c236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12363f272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf05d9256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xd8daa248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13de744e6)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10a60d264)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x18bf102ae)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb1d5c2b6)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11b62f26e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1298a2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x150e9a28c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1386694d0)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x17def42a6)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc2d7e23c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13c848)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1626bd578)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xdedb624c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x144681286)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1348b8)) (leaf 0x1b232463889)) (.fork (leaf 0x1021e43b859) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 50 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14227c4e89b)) (leaf 0x104a07)) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x113e2026a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe2dbe24e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x148689510)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc7d8830e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13165b27a)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14e8ec)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb7d68236)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12163b272)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee5d53a8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x157ea8290)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x124818)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141852)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10960b264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13783e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe75c738c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x122814)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1376674cc)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x102dfe260)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x17a6ed2a4)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc0d7a2f2)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xce12423843) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12d82a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1616bb296)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xdd5b324a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14267d4f8)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10de14426)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 50 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63cc5d8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13683c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x128820)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14be9028a)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xcbd9031e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1346614c0)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xffdf825e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1508f0)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbcd722e2)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xca13422843) (leaf 0x125643274)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf25dd256)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14a8e4)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12589a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142854)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x133836)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x2b5)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x11a804)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1388c0)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xeadce252)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x15369f28e)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x123816)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a66d280)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x105603262)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x1816fb2a8)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc4581300)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xd212422809) (leaf 0x12ce52278)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12e8ac)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3584)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdfdb836e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x145683504)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x110e1a268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 16 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c13f444d889a1e1a22bc7870b52125c26144558c7609ea0d3c1a70f191136261880f0981112e3a787530f49110e332882b0cbd0d5620f8354887f157c3cc4093812611fc3c74225844a1e4221ec32f066a0d543cc443b86b60d8c04e837b04f910e63c6814f07720c9a128c65d04a2198a21bc78f0eb215ca21ac78f02860802219c5410a8a105a218c1c5044910be2f6865c885b1994412866288571d54314865c88531c5c213c1a10f19109600487670e2a1d443b944238c26208c30b44218e8a1d24166441f8daa1b5c13d441d85820af432e841b8eaa1e6220cc4c70f0d105e336867104fd105626487868827042c086827c88231e3c10087e103f910361848786880f0afc15d827887ff0a84153827c87fb2f6c5f5433b8676295a1fdc33b14a90fe619d8a5287ef0cec52843f58676293a16dc2db12d90fce16d896a87cb0b6c4b443e185b6259a1eec2db12c90c5618a895e87b70c544ae43d1862a256a1e4c31512b10f1e18a895686430c844a043c5864224fa1e1c32112790f06190893a876f0c8449c43b3801624c21d7c33d11b10eae19e88d687530cf446a439f867a234a1c9c165116d0ca619488a687230ca4452432b865622621a8c32b112d0c7e4448351063e21ea1b8c35110ed0d5e3c085d880771dfc01d43558eaa17bc378434f82021e2219dca4b00022932193c19d0f1900863c480fd0042040a029c28d00a60a52192c8af1162022623680890f250c8649a8285126d0c564a9895502a31e340a8851d0f1d0c3e4a187db12890ba64b7897102fb05f43c642db92c20a2c4b140c1894603043c840f39242247c47987d511e903ae48480eb1215002e005891b1212242c0b8800b06460cf448d80f311922364475800b067a059448d80f3123a240448188f311ea239c46b8355118d05c646e87d111bd03ce4858909117e1f2c460400b86ae03cc19e88db0646233419d88bd065222b40b882e9061e0c5419082db00162fa45f3883c8017002c42542db85b62162190c32510c50c561908870861f0c5444042e985d222420b8c327113d03ce19e832302ca0ca419588ef11e2237446f88d91192232c45f88c11172229c44c80f3063e0c3c43c887b10ea21a40b8886681e72224441888501e60d3a1abc33d06460594482890711e623d41a988eb11b2232c1aac8b7115e1f14458435391ea23cc46e87cf11bd0d461a888650502219a1a8c30f10d10d3e2688788867b233c14388d08647059419d88ba82cb0cf41a78323063e0c3c445888d110a21e443d887510d20594433434f8656226a19ec32911510cee19d832b064e227219dc32911550cae449800311290ca6450828311450c9e1748323111d0ba618a82e910fd0c56190831510dd0c86192832110c10c96192832717ce2f9441d432780162122192c2db10ad0c8e174831f10f90ba618a82e910d90c56190831510bd0c86190832317ca2f8c41c43238016211a190c2db10a90c7e174830f10d50ba618a82e910b90c5618a831f17c62f8441b431f8016211218ac2db10a50c3e174885b061e0c545ef8bdd10650c560058840861f0b6c42742e985d20c3c5f08bdf10690c3e005884285d3214416dc7831099002e3bf883e80130024401800a85b30024400800a858f00243ff800a853b00243fe800a853700243fc800a800f00243f7800a800b00143da8006851700143d98006850f00143d88006800700143d78006800300043d68002850b00043d58002850700043d48002850300043d3800284ff1e143c087a084fb1e0c3bf879e84f71e043c2879c84f31dfc3c1879a84ef002c3bb800884eb1dc400542738ec6002a135c7210015096e38f800a84af1c7400542558e36002a129c5f9000d09462fb8006849b172c00142358a56001a117c529000d08862938006843f1494003420d8a46001a0f9c509000507c6283800283df141400141ed8922001a0eec48d000d076e245800683b3117c00141d588b6001a0e9c455000d074621e8002837f10e400141b1886e000a0c2c4350005060e219800282e310c40014165885e000a0b1c007085a00120b0c007085600120afc007085200120aec007084e00120adc007084a00120acc007084600120abc003084200020aac003083e00020a9c003083a00020a6c003083600020a5c003083200020a2c003082e00020a0c413001104fe1fe800882770fec004412b87ea0022090c3f3001104561e3800882130c9400440fb850a001207cc283000903de140800481e309fc00240ef84fa001206cc27b0009035e13c800481ab09dc00240d384ea0012067c2730009031e12b80008187095400040b784a60002052c2510001028e0b280048143058c002409f82c2001204ec15f0009026e0ae80048133056c002409782b2001204ac157000901ee0aa800480eb054c0024071814a0012037c0a3000901b6050800480d7027c0024069813a0012033c09b0009019604c800480c7025c0024061812a001202fc07100010176037800080b701b4000405980d6000202bc06900090156033800480a7018c002404b80c20012022c05f0009008e02e800480430164002401f8046000200ec0210001006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d00460028015000d003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x962165c2cb0f250b3e167879285a70b4c3c942d185a21e4a309c28300e5036e06d878681bb03743c340e181c21e1a012c2810049068e0d1878c82cf0a2c0b3419f833e1e320c9c1930f1506260c4878a8a17063c3c5419183221e2a1ccc3990f2d093e142850a83f707ec3c741fd83fa1e3a0fcc1f90f1d001e003824e83ff07fc3c745378a6e1e2a302c7290f3117f639687988bf700243b945f98e4a1e622ccc5990f2116b639787988b2b1cac3cc44e58e4e1e6207fc0ff0f1103f607e878889c313843c4446585061192271c4e50f11136e26d878889bf138c3c444dd89ba1e221e1c4df0f110ea62ca8790865716443c840b1878602c4494892b1242247c07983a9016224a4079891f124224ac27887891216243c47c832b11ba030446f43a98f0e044c484890f11f20cac0b8c8dd0172237a058c5ad0752242c4848171075224242fc85ad01620cac47d88e1073e15e4174839106a214c41b888730f7621d22fcc3a9121216b43c388f511f202c4195417191e623e40b8832a8163237405888de8bef2c2425d8b0a8beb1e442d484c08317062c3c545f38f321d5c2af85448bbb02f405d82788bb7152420b45d98bde10aa2ebc78d02f2052419345d38f12091c02480fc8b9b0ccc13c410382061e222e5c05504f916fe1cc87968a6314c444343a98752244a1d7c3af176116f61d78bae8b5b0ea448a42e985d222ca2bcc5ad118515ce0198057051d148e103820504fa099429182948997079c3ee81ea896f2ae41548aba88a727d42bc89f688832c243398b0a87670a3406c828e8727101c18282fc86a7001413e433d946205945174325940628144fa89f713d21fb44f043238ae61e3a190c5a50b250c5614a87b905210c3e134879280a301442298788834b06943c642df8e7a1cdc3d242db8e8a1d243c9826906b5092e13483e706b50916337866b0f49038e3c380e30f72037a120c72b0c521e4a0b2c1650482092c3c642418b7a1e220b2c791048209143c785bf0f1103ae23d84da81cf0b7c3398792818b0a04220400b861e172c16d8315065225441908393064a002c0b28323067a24c448f893311ba0d4c07388df11ba248448f88af1162031425b878681cf22dc46580eb11be2374490891f117e230407384cb0f1103ae46c88c711ae23b448080eb122d0c9619288e7076603cc47e4393876603cc1c989011232002c49945cb82ee25ea187c98f131a172c4be830f12fd172e194894d07b60fcc1e2c17712f10ca61e285cb0752246419483931205172e49783a912262424485892d12421f5c48f43a9865223fc47e835306570c7c4714329863e0c94474431f8752172c2e68329065614c418f45cd85d222d22e5c5ad118914c629887891106114c442453191060144442445d947a001c51f43d994ee001453c431d87b21e2459c831d16750f6659c86c116750e9e5c683a7171d0ebe1d78bad07b22eaa1d7c45d0f310b665e582d917990eae5e9800917a90e4e19288ed075e16b419188c8864b0eac19282e907250c962d688c685d322bc1928787010e22c20bbc96f02ee25bc17487910a6225c20bbc78b12e205dc3cb45c994d217c453545c7810601fc3c985c58d3a1e1a0fbc1f70f1d170e196843a8b831e340d78043084d16b645f80931181068648f89210a0613f413f419d95662b1c5648ab915762ab43fb8aa480f71e340ce807b0341166e13f8589850e09f22c2c33104c20d922bbc7990c5e14d22b8c00104be0962235c78706160c0c2358418870b2de41c28b7a8a97133420c454785720abc13e45458f321c94414872c840308043c745398a721e2a0bec17d0a621e422a0c4eb04fd148e1018205041209f415585230f4514f60e381c904f114ae14a805306c60d6c07c852a8a77104c01880dc8a6b1cfc364872e8a57027413e45298b5a08cc3c540d381a609f2293c5ef0ccd149606f80e50b5200d43c54523873a0ab414a4521839201ca28fc0af0f110146028878c8a3b0e94198835a8a2b0dec1be827c8a271e2426f81db09b514461ff828e8a13195c3c9409583ee07f404a8501840e09f227fc229046e164a27dc4ff0a021e9227cc7050e021bfc381827f09f213ec3d2450796f21c1c5bd45058d0a1a1c13f44e783ca1f0c0f443a7874e1e5a268cadf0c922b82264c4690985131e2a3854b0f4913063c8852d0ace164a22ecbab175a11743a38792897f1e442db855f0b2d12f62d4859289771a0c33e827e88530f9c16643bf8f1a10a41df84b98fbe068a111c2230b2d12ae21b872488d711ac3c944a39356270224ac9f5041627da249c7550c7617b4248c66710161982082c1050f11123e32d8792891b199c406866489170e2c3d144898dea208c37c44878a22142a14ecb9d053a2e7a242cb7916f61c2c386827e88c317bc3aa8460820f1e2412381068907041c3c441018f121f24080447d8e52207c3974093812611f43c4448195ba2bc214dcb4505362d1a237cbb708dd11fe3c4824302010b1e1638bc088df0b1c5df445f88be1e4a236c7690ea216ec3b9422f8f1614e4117853688b71d5422d446389261192230c4370cb9117e16787f505a10dfe5bc837f16f511765d583e91759116e2f7865c858f2eec1638bbc88b315a42b3827a88ab107c39244378c7a1152128c595103e166a10fc78f0c6e10dc3ac82510aea)) (q (ReplayFast.packedGroup 6 0x150e4d28543134d1e0e06f804501b506ce4d281b3134d07b60f6878e8f03105c248842d0bce11c413f477f88ee09ea3bec67108e2198a3bdcb6116dd1de603f821309951dde35787a48eeb272c4e947738272078a2bec9f50afa27da282cb090a0a2c2a3b8c13906c11d9604780a68aeb010c0cf41ed88e6198c0f6857483bb0de43b241278cce077432e41239242247c091812704f91dbe5808b148edb29641368a5a80530134014476996ca2dc45be476781ce09f23b2c3770f451d8e4e989e88ec3105c13f85e30ccd1d4e233846489c7138c40583c28ea311dc232446b8c46187c3d2440d881a0c24274846a8e9302cc05a82788bab1c5c1de860e8b9f17542e74747875a00d4146474383f61f7c0fe472787aa1c9a2a5c78708d2152c21e473d865620642cb45298a52089c2cb417382e609e239bc52f0a5a09ea38ec78701661c72397c28f0fe60a4a396c52d090d0fa61f483d50b291cae13c853d02511ca6381870504fd06360bd816f0f1605f425e408981121e1a019c78b035e00cc0c644b98f1a12e4213472787d21392392c0b50df9173619885cc849308e412487a28e4316d42d082508e3f097430a4029805202d40b680248e3b1e1c118807901b51c6e01687008e33098430a41898f160ec409c81890fc6062a388c1ab035e09f2387c08505991c0613483b105191bfe3c58231025a062a37ec02b02fe009237cc4a508c91b4e36886d304f51a7e34f83130f251bce1d183988cfb020406f43f796aa2cc41fb467b961a2c7a33cc3d915fd19de5728afe8ceb2b9457c465b957e2b5232cca951551117654a8aae87eb0fd422e45eb93f6283a1fec3fd13c9177e4e789e48b93273c4f543dd87ba27020bbc1771339166e4c1899c8af305dc4cb453b9306265a298c5210cfa2c3a290c3d90cf62bea1ecc3d90cf22b9a1ecc3c90cee2b5a1e4c3910cea2b021c8c33d0b922aaa19ec3d907220f2419e8a6087b30f6454b43918a420e4432d8a268a43118c32c8a1088c7103c2f589fc881f0ff42bc89e687fb0ff429889d087fb0f7429089c287bb0f1c1ee89ac878f05dc1e3899882ef0eac0bb8984864305ec3c8816f03020c843c543f1802a004c3c380af0a750ae615c861d0c4a0abc2cd43db8c7a119c141855908ee118a1dbc7190bbd0ebe20783f0863f0c7c1ed4351863e243c1a883fd124d0eae18f83b70756244214ec29d075d112622483ae8dd32ddc5c146e796ea2e0a372cb7717011b8e5ba8b808dc32d6c5b546dd96b62da236ccb2907f11b3e5838b1a8d8f2c1458d46c5960e2c62360cb0516311ade56e8af28d672ad456546ad956e2b2a355cab515991aa655b8acc8d4f0f94550433b94360cea352ca1d06751a664f98a068d0f27c4503468593e62822340c9c913b5002e00589b887e7002c4db43db921e0eda18fc3db063e23921edc8e111f50b665e182d8878b2f0c5e340b1816226821b8c0b1133d002e058800b13450ca61b8898681631a041e283f307b602c4194894e8d030dc44c5467f86e2262216ccbc505b10b1e5dc82c6875f2ea41d745bd974e16f214ecb8b053911265c4829c87f72e1c22443f9966e0fea18ecb3507f10a6e599829b063a2cfa14dc29b169519f657b867b95c619e65698677957a19d655385c987b22a4a1f2ca6707c90f8653283e087a3298c1e8445d94be0f221ecc33d08ba0f6452e85c914d90f661ec8a7a88bb2a14543433b945a0cea1e0ca2b07810e7e514839e87eb28941c8433d8cb60fd422e8a23067a28ca22ec45d1481196e506865993f217ae4f18579939a14c64df852193520f764ca83c782ee26021dbc92506a105de1fe817707ba0f1c4a38923076d05de0bb897287fb24341d5c8e111ed0ba643a82e8874f21cc17442d9874e0eac16c8bd087570eac5ec43a787fa0e9c16c8bce874f0eac5eb429d853a2e6c1d38b92853b0a745d1444988922e641d38b9088930a745d043fb87f60c745a143fb85362d3a1fcc3f9063a2d021fcc29b16990fde1fb831d16790fde14d8b4887cb0f941fb85c914e90fde1ec8a8287cb2a1454743e187c20f942e48a7287cb0f6454043e1950a2a321e8c3d107c2172453843e187b229fa1e8ca8515150f261e483d10b9229ba1e8c3d914f90f265428a8886770cec1e4833d14750f2622e8a4887830fec1e0833d14710f0622e8a46873f0fe41cf833d146d0e7e22e8a4487230fdc1c8833d14690e4622e8a4286e30dc41f280b112960f421b8c17712ed0d461a883e107920f044a4435182ee25d2174c39f0af20ba41c8835106e214c2185c449006e1e1a142cb950e2e2e5a12ccb2f06162cb2069c001052a014c069825884830f5c1f583e70481025604a878e82930a0c048852082530a140bc81490251173e00086010bd6173a039c28300f201ca29ac7410e921d14187836289f70a0c054809100e50b6e3a082da890f0a1424344f98a6a1e62264c6ff0e0213ec27c446d8f0e1274264443d8506118a218c32d08790026004846c84531e441148430898b1e1c26288090829063e06c80f906bd06363c5818d0fb2063a080c101020909461288790814f0a1c05345758aea1e3a29fc53f0f150b3616687928caf00042e745ff800a17fa06fc0df0f0d130e26187868c8313143c345978b2e1e422c9c5930f21186632c8792884b1adc21246158002) (ReplayFast.packedGroup 6 0x197a030c06900da018405347ed860609a402947d595da2df43e9cb0116e22c5442688248b3b125c2ce442f8c7610ba3e3c4f10dc3110458845e7882e09fc2f38666860f0c1c3d146dd93ea085c4fb42d18f260b443e382d28d3310243cb46858d321a144fa89f713da27843f689de87f30fe437043d187f21b721cfc39f07a10dc61b889b2816302c44da46e18fa61b821f2c7d316cd0a6e14d8b0d16450f861f0876d07ca2a8a2d8c3e1153d12c61f08a9c85370a6c3ea431d964e0c7224dc0b909361e2211bc0b909621e22119c2330f1608dc2d88786895f02e425787888ecb00643b247fd90461e5a387c79307ce1c3a3d7c2430ff91e8611887ae8d971e843cc45cf8d96173a390c7210f211bce37987968e970fac3a544a78c72129a30cc61d0a8e189430c4809871e20220d3c1a70f191cf639e87908aa7154c287852d049d0d5e13683568b3719fc2cd467d8cfa1e1a429c789011e040a428c7550b59213e3a285948a4f1d642ca4339866e0ce413c41fd83fa1d7c2934271866e09c2426cb250639212e31584770859212631487590cc5211e185828c818318a43cc40b9817203043c347bf8f12040c3df810484b3096436e42b795222a62159c2b3056e1e8a421c84308821e4a030c06100ca079a071c78700fe038a3a1cb1109e31f54590829a898f269426389a6838726940e189a6822f045c278878888ff1e24027847e80e31d0c3c7406d80d601c40f3406980d201b40f345db934a269c2a185da908b006400b80110a021d92419c09308f620ca421cb0905ca2c2a420c019002e248448f8123022e1e1c3dc8788907f007c13c481d875220742c942b795720adc55d42b395760acc55c428985122ae23fbcab90fee2aea33dc67b07ed20f63d8878c90772d7c5b048118d721a7434a41938f16064c3de81908ea70c0c3c944fd8f220cac40885988227044c27e87868a9f153c23c8752907303dc13e48378f1e277c229883593d227fa36cc78711ea1b623b4c3fb0fa61da2017c02f035e06523b2c4130ec9140610285009067029c103878e8c6b18d431c827a8b8700ac14643a187ce099c2e1439b87420e6a192ca05064a277c4f444f98eaa13e2416c3510afa09fa245cb7916f60e14245457f93ea15fc4fb451187461442291c3a30a4520a605480ab04f120261c6827d0e1620222b9c3b30ae609f2412c7d316c9208e1de86f2902b12d4259827a8f9b03f43e680fe901f024c32e480d8d62197225ec7910e6e12f2191c14d028a20343c840898b6e0c8a043c0870111148e39780310a4520362d287370b25202e01880e09013000c13f480784d214aa402c5ed0cad1f263c781ff0f9207ea0d1c78d03461efc0d2412d825a200e11881e2900305f41cc47ff846e078a3fec79102ca091c3e0873c8ff31ac429347f5888a1162398c6c90eaa1cc23f8c793059e0b4c03e825d04f1018e1a7806301f91fbe5528ac515221962253c4a70ea11f963ab85f88fc3036c03480dc8a8313a42a04421884209a23efc26907460a3204dc1e30136079a3edc26305291f5e08781110f451eae1d1824a88ab1e643ab84548db303cc1d584db12111866145827e891f1e4c247861886530e9c4c9878d0f1625fc0d98329133626ba12cc2590db10fde3d5825907ed0a6e12c829a8cff0e9c33f43f58eda0fd219ec3a70eda0ba419e8aae87a31db41e843e18eda0f82353c76d0d4d0dc61d383708d030e9c194417785d20e9c0bb40b1874e02c21ecc2e90eda0e9c1ec8af887230e9c3b682e907210ff61d382e907f9103e1d382e9081d1486174876d074e14821e4c2e9074e1db41e48ad48af30ba41d3857888c70ba41d38463141d0f761d382e907b90f1e1d382e9078d0eae1d382e9075503ce1d382e901e519e6005868088930e9c3b682e90cf10a161428448853b0a1414e43fb850a0fea370c7ab0dc11b763d586dc863b096418e43f984b22cac1fc47d58f562d5a3e9c7ab16b108fe24e849f04f508a63c8823f0451012e0c5804b032108963c887d30449160624a8a028aff16042bf827e8c6318c4319827a8f431cfc3d045398f1614fc40a8538834f067c3f281a68fa31e2c01a823103110ae655c82b915751f3e3c383090056036a3e5c9f5043627da3e2c7990abe1d642fc47c18abe1e3a3ddc4730cc11ee649084f1123d05c646e88df02e2126c3c345918f22157c3c884bf0b6e20642c847b585d20e9c4c983dc8f670a8c15287a28a130214043850881c31e1c06e87c301c11ec63cb83ad02de0e620f5c07f040e07aa1f7c75507dd1ebe09c87ae8ee70f9c3b947af806a0ec40ca44ef8f220ea42cc84a908b113861428b730f361ba414e83fb07e70b1c2de846f09dd002e1d383f30f5e26443d684e100151ebe1b8800a8f5b06cc4be47ab8f2e2d4419a8b52874f250c09e894485d31eac174830b074d1eae3c583a700720ba2351c3130f0d13be5e482d889c30ca405844db9242044c48f41d389c2074c26d44ed89da13bc3d2448f9012123a020c0270082009221ec475087909c6138861486270c4c35187928f5303ec172827c8f4f028413e47a18d9218121cdc39b0f451e7e3ac879d88f619723cdcb7d16fe0dfc5b68b6e8ee702143b94795934a07044d3435193ea15ec4fb431f932614ea079c31f01e60d42092c1bb024a001a3c2ca991559))) (q (q (ReplayFast.packedGroup 6 0xcec35342c7858e0f1235bc8af0d6d235e4578aee916722bc576437186e222ca058c0b111650f0650c83c0916326c4458452584661492450c8d70f21111e2238786835b06b43c54765802e1d921d0c019002a0e821f7c3ef0f311cb647287908ab7156c366851b0e59219e43388a08ed32c043b448ef870e0e2420948b58a36022227dc07909f513ce490891f09e6048a044c78f08f60222452cb1515ea2c0237fc413069d18b604880fc88c71c341c781698c5a22d20a4c07d0291022e3c581690dfd01de045807687eb118c1fa416d82da2292476c389070e09f237ec6fd16f123ae3848b7a8f7b096458a87bc81ff1e2408b80fe80cb07dc03281fe85570aac28047d595ea2bf2113c8af0fa908963c8822704491ede25185c88a1706443db850a86530ca445848e988ba234a473cac51169239624b85b711ad238e0b28598852f0c2414b48e186060bf2468c90b01e51c0e4908119123d0476490891f11a2048a08dc91f023604722f5c5eb07e916265bc8b7b090a0e3c1c6858889e7001427945e58e06179437d48df848e03f246ec3e516e117ae46585ea88df2ae455d886908dd20263868808845325fc3c5878d132606cc11447ef916a1fdc3f748db914212544ff489d8f1600d444e48d9942e0f0246bc54d0b4e165a02bc057107123564d788b091a72b0c45a48d1851613ca155c2ab10c908a629d84a2800f08e400340ad8f2202b411448cf8fd607e237ec6fd16f51f660f287d903cd233625189d49197128c2ef48c98cb2204432d48c795362ab2462c5df1121230e56188b515d1230610b8005105922864ea89df106e27a4450461395fa1d0a1cfca13073d01de03b8612917f23cc3c3878912121ee41fe47bd909a1b8c4128b7116fa0fec14e411d823a1e8a149c2950f7a0a4a37ec38d071e09f2055c04901561bf245ec82704f6114406248bb8cb2196a45cc30905191f363e68788916f023c13e48ab957211ac55d4447888e13ac26242098412080c18388aa90b7211c26147618d7a1d82411c303100d1eee33887ba8edb157423c88228c5b0ae456145c388d216f623b86f88b0301bc13e45618406080221ec4690879027e11985a9013d085e4fa821713ed14c618385c286270a1c13f403f86261062013c027007d11be30e827e87ef17bc35e847b0eba01b21d3c5bd08dd0ba61f5873f06b502e62c080b90ac2216c1fb876d05d20e9c2988b1e89c318b427047b58ac202e43da465b8b02196a19ec5610172216c19e46b78b021ada240c581090105de05c817687b3160405c856110b60f621c8c0b90ac20e421fec0b90ac20ff2207c0b90ac2103a290c5810ac202e442d85208af302e42bc44638172158423143c781720f1a079c0b901e5128e2b084a28cf3158433c400b8ac2002c4e489dc889316042b080b910b61122163c62d058d11be316846e916b160456c48b38ac2271a458c561138922be2c08ada915b0fac1eb84e491570a5402980f90a0106b611581ad032122a62f786fa807f00fc01248a78ebe01b207fc08f01fd0c4e189828c914b00b443a43f386121d1a1e4c5610b0202e41c8865b0e4e0f2214ec62d053a0fca451c49513bd027e3c581330326027c0f448a19402272c2ef489f8e7e02143c943dd8ac202e42bc84a30f5a0f7244ec3b10315226e3cc862f109d1c9e3fb8aa48c5b2ecc3af8bb48b032b3c2c08acf0c5a2b422c0c79305822b42192c9ef0649086e1ea879907d61c9c4188594842f086c10b827c8ac326ec0e689bc839f1e3c4f089ed0b0107360e787910ac207343c7489984be0d7e1b187dd06bd225e18488848ed32c543b44895904a2dc2449c6010c0609ea2e1c039051905d618885c282e705d40b948918bd60fd2288c27d0062144201cc30b00721e2a447c269052922360188296841f27d410789f69117272c24a89d3106907ae09c81ea91130cbc1eb877083d708c40f5488788121e42442c319015e0bf2441c0b90f12242c26d83c68ea710143cb463584f618d432b46d98c7e18dc314875305f904a6098812887571404100417181720eac36c40b991ba237c0b880b90f11219e4ea89e910cd22062588ab08ed321343b44771874a1dc243fc13910b121f61ff82130f6521ee09b81e487570eac07987b912150116022805505210c1e180830690f32ae42a38aba90ef0e7c4ff8a1290232ae430c8aba8e671ccc2fc4225838a0892097c12f06b501ae166806b05a50e7e42d839e87eb216c1fa43c190b60f02352c85b0d490cee42d833a8723216c1c843c990b60f22399c81b0b5913b639984ec893312644084875817a01240124873874a0e62438c7990e8a18a4302486f8f321dac31b85f890db04dc1be83608eeb280c19284530ee90486095812106c10cd619a87968a9326942a489a690d7178c336848c90d32ae43128aba90cf12544ff44f596f22dec38684f48ec31df43b040e3800a09fa034c06901c5039603f80e481a30334068828c813b02741b1484580fe2112432c20904061e8a0a3c78f040a051c3e448638f0e042c07148618a36093a42fc7990c7e17e242ec3eb07aa17f242dca210466287a058c0b11326266a27acb7910122dea279c4f309ea09fa42cc0850462078c42bc7eb03c1074e23d81d284df09bc30a48558746097c1464827894a12a413d482388d21192036c65d104e) (ReplayFast.packedGroup 6 0x2c44eb89ed1406002c34388d907c216c435684810d8214ec25185df11222a6c0ce88b316022c541e8829d16222bf457488d3152211721f6c6bd0bde176424884cd0c8e193420c429d863a20945b886e916fa0a745c283fa869b2de45bd84850e121ddc3be4107881221a2044c23f0b2501ce0dc827c80e3059411e825080d3016c20287990c521d5440b81b704ca01a419a8345068e09342a24069880a016c40b825f0fe609943cc86290eaa06dc1de81b50252041c202805b04be1e64026853d02521d2413c80690d6a0be4044807280d3101402d8817009a097c29e812904f2102450583bd163a01a45b68071170a21cc4be86bd080a1e6402d86290eaa205c0db84090b22278402f826504be013429e807906122d7c25b8ba50efa048c1a68205040e14421a6c681141609a456f84951396132c11983a91326266c46a888b073e0fb45bc834d0696139a1f6c44115ea1a0405889d713da280c33c868711b20f842d886ad09021b0412c86e30bde0a1403682c709ae0e9c48483fb01e62df429d8b71094620942ef884d11222c5454d88fd1601041e3c4804f048e02ac41482790122041c08684130a02240421a855f048109360e684e7061208020dac1c903690806102824c8247150c2a485e68113024c2f7842a80e32db43cc86290eaa06dc03c828300be09a456f89cb0cf212543f9826516be12dc2208af5174a125c25488f5083e05c42f985ad0a8a19fc4f083eb08b202c434380a30bda275c09189ed140623641f080710612081c28840718fb225f418f888b073e16c435684810d82096435e806d00e2272c0b8867f0162275c4f68a0311b216c42208af50fb2139c4be834d0f6a2e145bc85df0dc622441428a9b011101c6269890880d310143cc86290eaa016c40b81b7009a097c29e812904f21024184826509f20fac100805b080a1e643148755102e06dc02f825f009a14f413287f3014604a413c82830e92125c254841f0be6151422c807100be028c1f683730d7a1e642f68403029e01e418487550c520ef4217809300e6089c20082f10f6624443978069019a20ca038c6bd06121d54217809300e2081c28842018d7a016c20288170f3218a43aa81b700be0994204825f009a14f409482790fe6028c184820089f320c42d686d50dde1af42b388270abe053c03c8755040201b4102809309f108062c8814f00f21d542b084cb0dda08cc21783a90126059410046ed80f213e404985d88ac3081c28844f989960804119816509dd093610385108473081c2734227847215820f8c65708b1079e3cc85930a8a127c20f41b78f32155c42741b592060e62092c1b7036a1e8a06cca99033a2acc45986a916021adc36787bc819f049413e40a990ae1ffa044c2c7033a089a02fc7990c5213e202ec7a310ca08b40f3405b880a1e641de878f0abe1d6402e876b10de0cd404484050f321e3c3ac855f00ba097c02f878910de0cd41de805b0152240c379405b80b6101402e805f06321e2202dc4050f321e3c3ac855f0c5201743b585950e7e017c1f5889b10de097c3f98789009e0cd43b583bd0daa1b5c3fe881512061ebc06c87cd00b6028a044c78709420634379405f8f321e3c3ac855f10de18a435a80890dda1e7a02ec4050f321e3c3ac855f0c5201743a288170b29017620287990f1e1d642af862903e2205c20485950e7e093412f87f30f321d642af88170b2a0fac3e28335077a1e2418c804f019e225c05786f31206017402f87bf0146104a126c7870b521a942c9849f08a907c620287990f1e1d642af8629011211ec40b84090f8a16440f88827049a1af403642518b52125c128491184fa0ffc023829e921f091c21c487382de21ca481c17f1205243604b80a1034508660a88326842b086410a827c920f0c7c3d688d4844f089c1d345b38b661662482cb8507f5018603f806081b708cc2d480da906719742488673106520d64e98835073d0c7e2cd831f116103ae2db80ea8dff107c40240d98f12033c37f40a3826e139c0518360819f033c06c829e9203081448048eb91d62de2316c78902fe05e413c85dd0c59240e0bc8278920304dc273404d809a1c9247fc5570b4a21a2418c59510621392476c7890216214a434c59310261662416c7990d9217ca355caa50d661aac55c8abb10d22ac430e84b1105a0f064ff83c0902f102c3cb41199242247c08c88168e5b03cc0b8890b0e5a23d240bc84111da046a37bc6fb102e1bda45ac78f0eba22d246dc4b111b523f60ce88b291371e643b5889a91071e1c47a888291f72b1c35b48bf91e61e1c3c48909117e1ee447cc89108a60c02410c30107fa114c44841938356064a282c1590a090d963cc855110e10b661d2813907ce0d92163c2c705b1198e33188210cc1046e08d892091ef0eb414bc035052d23c6588831c844b1e4411e822486a30d440d0450d8b622ac2127c50d049d22a63aa88a8906f20dc1cf47bb90421eea472c0f30a75236e55888af958e22ca451caf50ce921f601a830901b515fe46988e710d219642bf88908f8f19dc3e3476d9396274c2e488da8ccb2c0c58a43019396103c44888a307e90ac633886648557219415882aa842321f410887b2812b0064047809482130c0417e810905251a9624e876c844f089c1fd43e18d4a0f8219dc33b07c11a9e35286a6878b)) (q (ReplayFast.packedGroup 6 0x2b7c20c411f87461e3c201814f06ee0db410481fe819f1e643aa86290a8a170c36a8699097901763a98799102e016c02e833506621fec2f9878f062a0c2402682a70542173429e820100f218a43aa84cb0b5a03441f5890104fa023405386730bde124202ec7530f321d543a98817053a1e3c24a89cb0cf22784343840914162a441e2805b07e625f434080b113ae27b450188d909620c241d1831511720c2c1518053077a2004152804d019e2db40948401021e2e943cc811f0c52017c4458b5f073e06d40e685670ad22e14201813f06120f9c0428807080e0b54170805c827f2b7c108813f163a1ad42f7889309221a5445e86450daa20120dac44115ea1d4c40b829d0f1e12544e5867913c21a1c2048a0b15220f1425b805b07e625f434080b113ae27b450188d909621ab41de8799023e222c1cf8a99033a1adc360805f16be18a41d1831510020c240878ba50e7a21a427f8241106216ec26c85a90b56264c2eb852b170a1cd448488f509ba06d4420839107920cf44738aeb11ae2c0c57e8b1516220f4418e882509c22d842788b1d05f20a6430a42118dfa122c1168778823f18a426f85db0bde124206ccb1d01b1033e3a98817053a1e3c204840100b60ef420183a30612013440083150546017c1af837904220774067807f023e073429e886904e20bdc292411192020182067c37706f60df40ee8865049208b43bc80ce821f1d4c3cc8817095e043c19a85f30f1e04443c4804f0632091c07e86290eaa17bc04980910bf216b432e86610b9a159c2b4864b050209ec3038804812f04dc04b835883cf04e44014115826e0782088c817021e0cd43a9832d0be61e3c24a89e11396125c47a81710cfe02c44eb89ed140619e434387870812282c46c83e1095a2c7425284a916da12bc5d287990c52017c3aa81a916be16b40e6845907d6124c338864f15be04445c2804d0b9a01e42b0897d063e222c1cf85b1152204fa088cb7916f60d0c11c8808821f12bc3a98799102e016c1de81110f12013c18c810f048e017c3aa83a3100210240f3835f0f12013c18c8101022a035c209813707060e241ad83e308061f5a08ac319009e0ef414f811501f2104c1c4840108061f5a0f3c7870b52127424f81e708b2000431685be821f044425787530f32205c3c785f30dae1b5411f83a3077a1d4c3cc88170f1e100c416805b06be20043c487870eae157c18c8629020e09041748137068e035c087847f04660c241f8860b04f90d1e3a987990f1e1d5c40b855f04821e243c383bd105a013c02d829f01f2043c305891082231d4c3cc881700b6125c25484a50f0e0e6c0e6855f0ace11643c78631083e04a4000879907460c24026831504f2124c1508401080601e43aa86730402132c2d680d107d60d1c088439b894a12a43a9881703510d1e04680a684230df41ff888d0a2906a63cc841f089904fe57a844101b104461ff821110f5027604e835a821f043c0888413026e0d6c1ae83890735025e0508097035104ee1c4813f02760e1c209834704f91abe20f88608c171e24431823308ff1e24027847f11c60d3a2f6c5ef085508660b282188baf24041d18315054e0a84030459d902e017a126c5b70abe09320e2c1cd038a12f22b0c787046221f2299c4810d81149e35888930d290e761b98b6c854b0e74152831484230a841538210842b150c2a4827e842308541084511848e175a26fc68111aa264c4cd40a9846602a226cc5ef09b2135c21544dd8a86152426386af0f01134e32a865308af0c0c423845689331e642ab848f8e8a20c2030c50100c209f2226c7550a89105e32686688253071c094434989be204c26e434780fe029a1a2c2790a7a04a214ec7990be61b5c36a8699104e1642044c5a9011109362d4859c80d31e1c11f84bc80b710143cc826d077a18a402d817d0a5e01a43c4804f0eaa093419a88170f8a15143c78459065a091c19385ed100a054430586f0849b016c1de88010fe5041e3cc855f0a4d01a602d89930a5e206420287990c52110457a8ba500d2155c40f858d0b16157c22c89cb14161e3c4f084950cf21a1c25b8107066a0994134832d068a0d041a3834915be2db45bc8b5f0eaa124c2d686470c9a0a742af878f0aae093214ec8f3088e11340b88417152214cc33f8543078a25f4058899b11aa14ec4eb81cf1116128c46c839f0bbe12c454c88910d5a067422e84811166234c3608b0115d22c5457e83d116220a72217c8930931041e02d817d0ff901a640b840500b614b429787990c521d5441885450daa107c41387510c9a1af4425405b880a1e64314805b102e041c19a87550a8a10bc20288170f3218a4083833500d21d542d6840907d910be3c48247009e1d54199833504be09b418c85dd01fa024c04885cd050211644028607085d0fb63c384970f321d542d4862907da0942083c05b0a220ef4202805b00d21e1c40b805f16be09a456f88f302e219fc2d484b70f3218a457a8ba504da125c22381070aae15a42af89cb13c212542048a0b0752264c4cd890711160e7c24780690f0e205c20484050f3216a40838497075218a439183ec891f123c3388417090a150c3aa85ad083e21cc222897d098a106426784cd09a62db2288c789048e013c12f83190c5a1ff227cc23f0319134e377806c8833110447981710cfe) (q (ReplayFast.packedGroup 6 0x5161e985f8825b1dac31b86030bde1ac43aa814d028a1cdc0df878d0f161e5c0b785d5076e1e1c3c98335065e04b42fc43b78b7e0e92096c1cd0aae15f204dc2310f260fac096840701350d5e1ab874b076e1d32056c7910fce02b2239c4730ce21d6431487bb109103ee3c587370a6d03be07780fb06b1002638a80088c5b18cc2a540098d86002230ac039082915f6118877283cb0f9c0f243ed90da1fcc02d4371892a15f43c7424187ae09043cc436d81260db203ac90d00ea0d62185c371134a02c4340897f12fa1fa44d3403b8f160c2c01d409f8b4e027a061c0c307d900fe01f87868c1b052c35741f1920607c214ec29d0f2d022604487908c17055437f44b98d6212e2170c2e10f2d181e487878c85db0bb43cb41a5834a1e3208fc5a9023d181643987968bdb10243cb45d791fe1e42113c2270f1d03ae075878884a309443c844e58f3217f441584e488fb11f43cc4345868a1e5a091c165024504a6199812886930d243c445c3903a1e422d6c8690f2113ee0e484fa8b5718ac352448389062c222cec3030e3516364288798895705340ab87990eaa12aa2b0c4050f2d147e00a801100e50d8600d801700e506463c7853d0755022e3c3878b01161c7413c412d87d61d0444f812c80970d8402581908a3b04e41d8824a8a230e8c02943ff87fe1e4a285c6c910a103fe07f879889ff1d743ce44ef851617da276c73909d913a623484bc89cf20c43cc44dd8eaa199a26cc79304d210a204dc793010a0b34167809b01de0182269c3e704c20a9a268c07d0392078a261c541027d12e635f86bd0a3e0bf2251c23d02ca091c2778788892708140d5816689072c2c4218766837323d43c389090f12128c3da89a5134e150c0dc84f288ff10243c843478bc6184430e8294813f16a404f8346889b155c3a085fc8097012c3d3442d80720a3a20cc79304c61f6c07b82d0881b1e4c134870e87ff097416643f58f120c64027806287e3042c33e41e5810607921f6c26101a50f7e3f1819e87bb12bc25082fc87b30c14442439b87361e6202bc06b00ae0b4a1d5c3ab0f1d0ea63cc876b0c6e0e6e083882f0f890e4635887550bde18dc09343898746223a1c1cba507ca017c41d84e086f7020c3ec413f898a10543208087027e0b32121c1650486091c3c887c109f90d464108351112102e61ec867b01720de62208ae086ef09f4132843a81bb1e1c018810d01b90dd63e5807286db1ac422d435d901e120a15acb1309e10ab625e87868557081410382ab055a0ad413e434d86ea1f221a3c03304f906960d581a4868b0ef43d841a58286069219ec3a5025d0c36035852a85db0ef4439422b8e8218dc39840478f1a05bc1de804683d308ac0f4429d877a0a72170c3b90f610b56118850100c204cc27342a782721472152c78d077a013c28842a38cfe1e344c9899b120d0a7e4e981cf13de1dd20dcc1b90f19087611981cd043a164a14ec04510e61e2a104c78b074a04e4388816f04110a6613482d484e30f7c3b84249881610142a2423993c20fd2116c6bd08e219a2108c7890122237a104c50b0f15080619a832f0c0907fe03c81e683e321d413c41b58f12242c26d8578831717341a2413f861a1a8a039c9a5134e1e343ca80728247024c26b80fc81331e642af87e480eb01d404c81a2823f1e2c11981390315043e18187de81ff157c2fc40d98f321d544374047835e011c25c40d78bde229a068c2bd10bd033e47a87870f12242c26d83008193272c3c789e1092a2312050c6dd09e501163a98799008a205c314849880bb1cdc47f405b826e0df41ae4045821e01740228789009e205c3a987990f5e0ef40be832702a20c643aa87fd066a0cc419683330bba17bc07e86f1012618342ec404580ba1e2418c88170ea61e6408787af009e18a406487870b521d542f780cf0f1e011419a8331066615142d685dd01fa024c04885ed0cc21734303864b050207c2022c8170ea61e1c2d4805b0f121e643d7859d019e1e3c1de83a30632013c1af80450ea616741d187890632013c3cc881700b60a8415380a0808b0a5414f80d701420114176834e81431e1c2d487890f5e10241af81290b26034413e81430142069a068c7870b521e2403180ff0bba131400087f4819f1a6440e40c980ba1e2418c88170ea61e6408787af009e016c057834f00c61d541d18315117203441ff80c9026e033c3c78205099607840e68240819f1e6431485f3020e0cd4174405d8ea61e640918569102e033c19a85f30f1e12544e5805d11e605c433f80b113ae27844f68a030cf21a1454886a700b6043c3c385a9088e1fec08f832d16da2e9457a84410c52017c3aa8b5f0b5a134c56f813f0b1a1cdc5c289931416124c4cd88d90c9a191c48384b10986222c423839f05de036209fc05d019e0cd43a987990c52205c3aa85ad08120fb2091c8170ea6033c19a87990eaa151208fc589090a103402940cf8ea6205c14e878f092a278402e88f302e219fc08787870b52111c3dc89cb174a1e6402d83bd15ea18a402f875516be033c0e68569096e0e8c400840906be1c8403883a9141613644c9890913360f74483876d073e047c5b6887312fa048c2dd87550c522bd439d873509a60d3426e813e824716b420f8445098a13a426784cd090a048c216841909a22b7c32884c2827f) (ReplayFast.packedGroup 6 0x205c24c423d82ca08f439e41c18f1a07043c682470ae9055e0ab84370c1513a61d2816f0b7d10e624a8890876f2b8433b83b6885b1e640ccc791092e16420cbc17d087104063f788d281fb0ee421640558332065c07e40238046015408044e38c7e1e62270c8d311ce1c9c32c44d59122132628f8549118110363c98311081910f63c880450f1910a62b2843c863f234418f407d8f2601f4214446b883e1e62227c921123e21040898810841715ec105878e825f0ec43c98269025e0c0c2ce8407061906de3cc8629036d0f7e1ef8326889710243c840e58216039221ac035075a0c241d94425853e23621e6c75f079a17e2116c67104590f3e19a875f079e11f2211c5a30b5e1e9220ac4ef09050f2e3c584450a710f0e2f7880c87231aa4356872715610e0e0b8853a86cf266c46a434196f20d021a4c6c901b108d61f38900841b083411a84888657102c204832a80bb117402e43258bc2174431a431d93da280a166c7031181017602e857e849b1cdc12642a98a920aa214dc55f0bf903263c4815d089e032430842778afa1e6213ac6c90bc9093e28b824e84ab1c5c37d42298f32159c06c421d8e2e0c9a0eac4e30f11073e10284348373027c01f419d8f1604e444e418987d60f5c273411f87d60f54272411d862200d4380403f8c2a00fa070c41f0af9032628983c303aa09fa02ec72711a5009602e8790801b0bbc1c887930c5e0c941d1878d03961e44256876b039a03840e381c9001a09e42e683910f2600941d181c70392003413c825f052a1e44256876b0f1a0e443c980450d72073439e85b50b7618bc0e586890d36032439a846b084613542ec40c98ed60734273402585f215c42f88791095a18bc3b586b90d2a180c0e681cb09ce03243268024819306a43aa80c881c31e2c3e8816f0f0e1a74070853d050200b40c4811f0a52152c0d440e18f16073412f82cd054d032623b8668804b129c0d4400d8f1a1e441c88793008a1ae43b584ad039a1cf42da85bb0c5e0e8c0e583cb051e003434d869d0d2e1e1c392802504ee1cd42258594804b014434d868908d6108a006c3250746071c0e483910f261e343c8804507960a3413683b3051e00340f88adf1522282c24a89930616002c256876b0b22278434383c506ce073c46c84b1154a2ac43548481054605fc35c81cd0e7a16d42dd862f16be072c5d2869505f618040128b8500a210540648791095a1e4c317876b0d721a5430084e9094e12f2064c0e1019203841d98231024609d2064c97d0a7606e40ce89930a7606e447a8a0b0616002c3c884ad0ed616444f08687078a073c46c84b10f1a01145528ab10d52120435c873d0b6a16ec317873709ce1d1439a89cb0e7608a4235839f15762a645638aad1166234c5748b030d9e032422084770cb22c541a4865b07a213dc33b86e1098e0c7455d89090d722a945058791070611042538477053619341a4852109ee04743d285e30c2209542ff419d90ce08742eb839f0f9e032454c85090cb211740ce88e711662ba458186cf15ea1092216c32d0b7d109639d873508d62aec4698ae915fa2c5c1e887450a7606e406486590cb619d4370831d104a13845b084410535105639e87910f0e16a42a584bc879718bc3c884ad0ed600e401583ca87230c941d18791095a1dac13483910c5e043c1818039082a134c38d853c882b1e2c35c841502ea0f2a20ac303038e07241d187ed07ce09a413c85cd080e1eac1af871903ae04dc2f882990f5213721e5c7870d3a17d42d4846d085d0e461928391066a1eac0eb830305f213621c8c1cb0f22073406c43258d92072c3c881cd01b108a6151888b0eda08a44f041cf93260c2c15189d9064a073c4ea82298b2208a21b3c0f302e2242405588f284af183c12b86168627097c15342ff8f1a05fc024860681d71e2435e80ea859b0fac1f383d70f2618bc27342a98a860c4c03942758fc2172c39741fb91de1f5a0d5c27b0bd218d20d1c5f70006120a0c1c7990da61d042724135876a0eec3d1412d862e0bfc17e4123835604d40ca40db87d60f2c2fe40c584ce039c16540b3812611ec0fd408b8c6e1ac4301853701161e5c205869481171a2c045409b86c20ae2045c53701361e5c2f786b10c6e1024045805108a21e343c4812305f60bd43c7824706da03f204dc797013610243c8409b837e1a7c30185ef0d621d5431b82810f2e14bc06286030f2e14bc3c583ad0f1a05bc31b81bf0bde1ac42ea8537080a16fc19a857d00661d542fc8587084a11f413a83eb0b061f143c7814505f2060c34f82810aee026c09684190a021f6404385c7082a1c4413e84c90266050c0b381a306ce02cc3c440c58f161e341d6816f0baa1d4c2df8335066611f41f587d10b8a0b32059c6fb0e2613b2045c5370c06031401c87910f2e1a7c2f786b10eaa18dc14083a310aa1cbc08782a90f261c4c38a869d0d361e343c3808b008a185c1c886190b8e02cc3c885c301d602bc06d40b38f1e062c05987f901c2091408587210f110b363c98269080e0b34035807d0b9a201a091c7910eaa18dc2af832b02ca1e2434f83a30ea617e41cd8107066a0fac17d82f500c6048c40386690c8e1e4a0fbc8cf03ed0aa6307861b018a0aa42164145839a05122bec7550b1a206c2fc4537896a1e44204879687a713c41dbc8a31625))))) (q (q (q (ReplayFast.packedGroup 6 0x23d40da45d58baa22422efc3a301f915ce269842681c7150c2a480e28a4715cc29185768a072484281891e8b6b00d41d8825f117116ce54d8aad0201167e2cf85b288df056445d420b93ee082c4fa415b8036006443c415982b2056c237458f82c2058c237457f8022004c43c457d952205e22bdc79707720cb427440e381c601ca2aac3b30e2113ce1b084f2887323d41c188cb08710f0e3ae84790785154e3c5897d0a86177a02ec89100b914263cc875510e10d962708ae8867f266c2da41ef96f20d0437e833f00d5047e2c784ab0e6d008e0118793023e06fe3cc8629102e126208fc4050f2d03de4f0811f0f1d008e2d3802301ee155424e87970307205c204859681ef03dc0c187990eae1e5c2a68303004606fc24b849f0f12107c1b288170a12036c2be885f030207bc38b826907120e8c288807500d620e416941bf8f2e03dc0118817081222820c1c4050f2d03de18180230b4e01443c787970aa61e642ab8817081214242cb81bf0302125c20f8789048e12ac0c1873701ee1e2a2a9c4050f2d08ae2ab876b0455008e3cb80230aae10143cc404f8f1217740278278884f05240c543558f32107c28785b083df1e64070835503de10da1f4c1f10f110ce657088ae8643234c2bb42938fda20e414942bd8a8606820bcca9906710106020827c825f0cbc1d182bc8047205c011812f080a1e5a097c7990e821b24272411f919a182a03dc8cd0f6d015e4e9857e80471e5c1d1881700460e5c0bc817f0642127c24e875300ae0c0c134840703520f9c18640578f2e1d4c190849d093e06a43c94023902e1e5c0b285a700a21d4c20487990eaa06dc3c9830304d20e2402b8817036e1e4c181838904d21e6420483a302ca0cec03d815308ce12742a5863d0b621e3c27383e9066a14d4186809d01f20bdc1788751004501ee3c982690f32205c1d180e1083e18fc21b811f0aa60c341ca821880af1e2c07b8593037e07cc0978335072a217c213807b00ad07ce10d811f03e610da07bc8170f321d540db8793071209a41d1849f093a038420f863f023e0b4c035830d01ee1c441ca8426867315c42bd42e18f2e0ce41704619883e17ca19ec2690e360cf230acaa511b511363cc86c9089902d605a8040812b1e3c00880948bf71aec2fd409b8a2e224454888bb01360f2214cc3e70531174628a85d08047018c01145eb8f1e278424a85ea8c1b125441a460b93d213c624a887686b70d6c27840d9866a0362301c019002e004411985a50b5201843c345ff908201ca294c52913960a7a2e2c23102720e94017c16f005d13fe2e2879287ab1af43cf42bd8f260f5418182bc88bb1af427f43b7953611721adc35b076d074e3c486b5095a16dc0e9426f84f2101c13745f78f1e22dc1d5418183021e322f3c78b02de0eb401945e58f3218ec3e245e391f6148c2ba45e1892e06343c64031861200c22efc8e511951766102887a86f7081c1bd41ff87ae07fa2eac2a9119515ee457857b0a471c9c556433d84f2173419e415582a605542b4808885570aac29145d1865a0d7a2e5c3a502720d7c1ac833507d61632176c33505d91726204879682e305c4458899307050f7e1ef878c8ac31b242b08798806300c439745c78f6e21dc1cf84950b0d1716182870e8b7710dc2c645b591aa1eb407945b1886e09da112c8cb0f5a145a0b5c16b044916be1f38858856311c415845a3824e179a2cdc6bd00d90f0e31c83c28b0f277c46545838f1e278424a857f93d20f022bec557080a205c0c140f381e622c44c988e4884b19e421241778a7605da2bdcac9116515de56488d68aeb2b2435b4573958e235a1c8c5b1072115c62d88ab2896312c41c8439f94020e7a2b2c9ed14090c2e18589d6816302c44eb455d81622762005c0b10015153e3da85c88a2f1ed42ef43258f6a27520b8c1710b350ab60b8867e81e703cc2cd40c3864a09ea05bc0b7018502fe05f82ac84430cd411040e181c21e62064c15b0191031606287928357224c0d5433b86761e42274c4e90f2d03f607e87968a17142c3cc434986921e620e7c1cf0f1d1136226879887e30fc43c34149817605220abc14d02ad144e3998798885318cc214447588ea157437c424f8d9a093a013c0bd004d051619a81448677127c19142a39416264c185878f13be144c396833b0546145a2a5c63d0a9d14860948538884b1a14212833a8a2f145c46c451f8a3e264c185451f8016152c290851e8a97275c34283c5141610243cb41958ae604e40ca453b81e619fa29cc793080e1032290c4090f2d147e4e58a0b078a147c29082a3102e1cb229bc78f13c2125418e45298f1e277c229831c8a1f15340a9852d0a1e1832290c9e10f1e002c24a86868a3f002c4ec86848a2f27644f687748a27277c3c7800b0d0e1a1422989cb13ad103e2f784dc87af0fac1eb847c8047008c13e42ad8f2202bc25782ac8473103c11c4149857e0522284c409102e13f2218c71707720d52027c7890632013a0edc67103b6198a110c32d044210c227bc7fb071e1732110c22111510d7614386fc857b1e4c13482bd06190c3e31f8629061e0c321a7c34f0d7e0d7211cc8f904710e3e13481748423097c069404f8f12013c108435390821c0c1a981a086fb24341c7837d0e2e1bda025c0f100950d6e33b86e081e303c41ad44ef880a) (ReplayFast.packedGroup 6 0x10243cb456591e60ab44e582a1078a02c44be8171053e2364258890b0f121e345af84810d8209643718285058e0e9c1fd8b7d112a21343b7817909ae070c4ef844f009e18522b1c64b0cad157622587968a9f1e5c204879086bb1af431d869684e31e4c134835c82370cb43d54119823209c408d431382720a0c2b485ab04821e3c189872a8a1f2d7c3608259154a0ab44e580b102e20a7c46c8b6d12161e242be81b10ede16cc42688950dce0a1416383a707f62df45bc8b7b070a0e3438581190a1d15362b4863d0bf10c464e5878f13c2125418845438606101c17e416191e60582031c06305e201aa15ec5d3031505860e18841139623cc4be817113a61e2c2e382bd02c2038a0d0c97d11e61e1c2a981a0857b272c479897d02e2274c3c5878703860af42e34311862222420bdc17b03020942293c459035102363c7808d04f914461d185d0887b23cc156899303a10aa615485ea86e31e5c2e4843c8387272c4be817113a61e2c2a783c706e106c65af866904b22db40d88ae90ede2bf40e1437190ee1f2c4e585c710ee0dc407141e9840607a2287c2a9060113de2bf88c289af272c48580f313a627a43c488f309ae21dc1cf8005042e1c0c28b44d781e6274c479878713d221dc1cf820b03410a66203829881df1e4c07744d195d20b22237c31911c10b6e3c9859d08d103be077826705a50b265af86c504b22db416d82c908de1622253c3190f2e01143c9826911c2205c181807d01a20aec19a89030ff90f261e0856907911266314858c88d31e4c13483030a3a01f42e644158ca61052150c0b100150a561d1826505420a52230c3a30f5616fc3238131107d007e3c98303021e09a41f383a30f5616fc1868131003e101a22ec6d704510b265af86650cee070e4268743112a2d84373879b0385016e1f3805b05921762229c1e50d0906c65b68b5f16122c2c42184410d0613d457081b082a7054c2b1845486bb0c0c03e433d82720f9c19e87df030e13420f2c35d03c910be2f588e885831b143a182590581105613483030caa216a166c9cb11e60e0c46582cd0f0d102e55288d9110215f4457887704160ae21fec4a10d3a149a1ecc5b315d10f2623484a6878318bc217435188121e42160cb6105810d0e55285b311a6113c11c41e596f213d41a1820703c90b361a8815d05990266364809886c72d8c33e433b8e06140c20a42c18cfa0f9416042bf95220f220d0c1a10a2d0ad63a182b51086232433a407d8f260afc03e42cd93962244166823885bf1e643ac86290b2902de14580b685472bd41b085430572068c15142d7954a2bd416b42a3915e0a8a16bca990afa2ab4334865b04b22ba437188d3050a15fc0ac82c7082a1a7a151c6c105bd070e14282a2837b26944d381c300e606f416b41d183a205c2192c4d712110c4646585ff04490ade15b852285bb0adc2f142d785ae0b743d1408191a60564242405d80ba020431387530f321dac24c42df84b21a8a08ec56d0ade1972040c11d00ba102c31b87930ed6155c10d826906221ac43cb80d907460d8c04e8511100e020416587a9081d0b6e362866507a21a22160c2850d0d0a8e33f82c684ef17bc22e41d18f5a0d9a0bbc0f30f5a05da08ec799081604bc3cb405d8f2e017408e862909dd04763cb84050f3101763c9805d023a1e2a02ec05d0f2e19142ab85a504ee1b5436b81d1037d09de02e87970c8a102413b863d0c76205c012427788161e5c097881704ed07463cb852f102e10242d641bf8d7a1dfc230405d8ea606fc3c983050ea61e642ab805d0f12091c057879708160e8c20682c1057e0bc440b84f711da186a02ec7970f1e102440b84050c721e4c02e81d1023a1e2a02ec797080a1e3c40b86390f261e2402e83d9057e0aec481854d0eba217c19a87fc83a31e642c885d70d16129436a811e80bb1e5c202878f102e18e43c9805d023a1e2a0d8cae90cb501763cb8409102e1e3c15189930b4a17bc20286390f261e2457a890b0a76136c1828ae10f32282c229854d13be2e1458e840b16be0e8c134805d0f2e1e2405584050f1e205c31c8793074602bc3cc854d0d7e0e4c36c833309ce04c416d405d8a1e14bc191833b15221d1c1c487ed0b32167c0d881d111ea25f42dc82570c2e183c19280f30c4a0abc30f861d13d220dc2ae858905520b7c2b283c10d562a642be83fd09ca120402e86eb15d22db432d450f8f32143c1aa847908c11a8e3b786888d3f1da41d3469b8dce19ec1bf8b6c8cf32d8433c4699952212c234bc5e90f3d1a2e2d284bf094a009232dc66915fa096432d86898dc6213414288950d0f0b1c342cb7d0cff0fec1d343e587ca1b9233ec3e516e519ee41286e48cf320945b9467196062c5a334cb010d8d196e5808b168cb319e4343400b80161a12142cba505090e9e5d283a68b171dac3cc411f8b16047a2e5c8890b95186630c87988b7716ec3cc45b18b621e622cfc54d0b3d177e2ef879681b30cbc06c415582aa1e42323c2bb0e3d1916202879883ef07dc3c7416b82d61e422a7c54f064b05c419240d78d7a035a320c043069d04d618b81348817102c3cb417782ee23522b0c4810d89102e20584050f32155c3a0856109c918e63cc8759036d023604683aa8137150c04d4633902e1014226417584d205d230dc21b100d182e0ac8588836b)) (q (ReplayFast.packedGroup 6 0x1e2c3c3881708120662013c78f13c2160c24a89e90962120401383350b9a0a041a88497102e2bd401e8755163a17b450585f510ee264c21b8a9902f20e0c0a2857103ca2e1416b81b105461fdc217402787461e4c181826907ce0c34411863f01061af416582e5081d000e0318003065a1e5a001c7550f1a1e242ae802700c6000c02c8629066a019c40b8145152223cc15689cb054202c44bf8171053e1a9c4e98583096227844f4878f048e2bd40b687870f2e2e143a983310666173420485730a9a1514027809114162b7c2b38aa5039e135c24083fd08162a6458e8aad007606c2033c78d004e018c19a87890aba01642af875504921e5a02cc16d08d21e5a001c063004e15743c6878700ce01bc3aa86290f120cd41eb8817028a17bc3c7824702da1e5c3a9816f06620ccc2e6854d0bf217740488567039e0ff402c8003035e010c01083bf0d7e08842d14059827207a41d8807700b21f640f18501030e099414880f90b9501de03b827d04ca172c084840308020e041c387a280df1e342ae802700c6019c40b856e80cf1e240b684690f2d018e013878d0af62a4447982ad13960a84058806312fe05c414f86a713a61d54013851d0f261104314878d0f121e1c2ae816d15be205c0d9890b0f2e2e1427483450ea615b418985e7076a0eec5528a0b0802046446c83c70962171c2408a9902f22ab40338aa515322ab447982ad016205c414f88d902f20a8435384b10902110430c808b13262c7411c834309a1019e2f5803b15d20b2458e845d07f9018e013851d15be23cc15689cb05422a443c3878d0aba1e4c40b856d14160f14058806f0a6e236425884810f1e12544f08b6d0f1205b44858b5f0f2e2e1427483450ea604141da83bb154a100457a8b1d023205dc4e989e910ee2a640bc82d7155a06c45bc846316f5009e0138063065a1e5a031c79711e60ab44e580b112fa05c414f856d14162364548878b0aba1e340318045154a22043c38789004e205c1d183b91002090c220837f05421a9c2588b5f170a1d4c2ef817f00ce1e1c2ae878b0ada018c40b806e80cf1e3c4f0814f020a135c57a8b1d15320b743608aad04b200ec15b876f109a19ec160828515fa0b1c57483a715be0fec1f383a10fda043c411814916fa14040478461112a0e740fc40638f0e1e343c580270f2e1e4c181826907ce1e241d183b9065a046c400881710460c3409882430576101c2ee804900c5009e3cb8817004e0cbc1d1833516da2a4447982ad13960a84058897d02e20a7c353856d14162364258878b0aba1e345af87870eaa153403380450c5211040378545154a05143c789e10ace220426b83fd15320b7458e8aad00760adc362825915ea1dbc42688950dce2e1419781b1050a2b7c16387ed08a5019e3c3855d004e0cd4197881704e21734140878d06661e4c1f38331120600f458e8af50f12012454888f3055a272c15080b112fa05c414f86a70ada282c46c84b115c212041d187ed060609a43aa85dd170a019c5c28b1d152223cc15689cb054202c44be8171053e1a9c2b68a0b11b212c4570848107461e4c3f68303102e009c199878906621774197833516da15743c5890b0f1a2d7c2af885f094e264c0f7838302c20b5a033c78f13c2091c26b8a9902f206c401d8aad154a0ef41fa8295012e09f201ec7550a9a128431b86b10ff208a444981ab0b1a09cc12986950d420d5a013c0270f2d00ee485878911a604040ad844f078e0c42013ca9111e60ab44e582a1016225f40b8829f0d4e15b450588d909621e2c2ae878d00ce011455288810f0e205c03789e109ae0b7431485a9170a1d4c201840115ea009c36a86d7047e027458e8283039a116414083a3152215b4505878d0aba205c03384410f0e1e2c037878f025223cc15689cb054202c44be8171053e1a9c46c84b1008a2a9444089e109ae0b7454c8aad170a1d4c57a809d163a00ec3c7825f0a7a092a01dc35f004e1b5c36a823f08061e2412386290eaa2db42d48b5f02d2116422284c503b602041f387ed021e208c01d8095007a04ac1d783ee81032b7c0bc82d7010206c20b4c24102d2139a141c4410746282c47984e7082a264c56f850e813b1e1c037878f0c520bec1b682f50ba60412013c78d0aba1e2c2b68af50ea62e140338045154a2a444be8a0b0f0e205c03789e109ae2a6455688f3055a272c15080b102e20a7c35388d90962220416e87890f1e091c31487550746151424c854d07ae07342b383fd163a05a4140817f004e21d41cc8717086222a40a8809d04d20a2456f88af11a606c204ec35f013a0e342fb416995ea1e2c3c68045154a25f44f084d715322ab447982ad13960a840588171053e1a9c46c84b111020b743c7812908820e8c5b6878916be092c1af809d05062b7c0bc82d7036205a45bd428387461e1c2d48415084e000411f424b92fa278426b878d0f121e3c1238b6d11e60ab44e580b102e20a7c46c826904be2b7c13c856502f202445bc8b7b0362073c0b4c70d02d1041631483a30f0e16a4250869d05de13041fe828308da062c12f884680df18a43aa85ab0ea6157c2a284550daa1b5c297808880cf0e8c3c4879307ce09a4181824b10460c34187813101060aec20382cb0bba012403782e500ce04142cfc6bf081d15be19a87530be510ce21982448adb) (ReplayFast.packedGroup 6 0x1e4424e849f0aae107c2848817012e144c2fe885f0db2108403586bf0f1a008c023871700fa077c07787ab06b20e5c02085cc808f03ac134830300d61e5c1d180470bde18441868389072e0e5403a85468083243402040eb8f2e03ac01f87990eaa18cc3cb40eb88121e42070c787004a1e5c3c4849708121e4201fc4050f2d0096012879108121e5a012c79701c21e64012862909dd009607087990aae1e1c2d38797004a205c20485930f1a06042ef40258f2603843cc87550f2e00943c7803f102e102431980eb0f0e03843cc854b0aae0c8c1aa40eb8f1614743c6816d0f2e09c42e6403f81d61e32012c79301c21e643aa87970c6600943c5851d102e1e1c2d380e10f321e5c20480250f161e4c3aa82690746155c2c98181030605941818335072a034404b81a500d60a4c16940258f261e5c07087990eaa18cc13483a30aae205c3c385a70812164c0c1816506060c8c26080250b6207cc19a841f08ce00fc411830d022e0bdc178885281c310143cb40bd817a10243cb40bd8f2e205c05e840501c102f63c88797017a10143cb40bd8f320bbc17c821a808f1e5c20280470f2210243cb40478b9206b41818787017a1e2424b82690f2e0e8c3cc85570b4e1d543c683bd102e06dc22685e1097e0094139878f020a1e2c42e885f008e0694035827d027203ba05ec797081206b43cc85570f0e1d543cb830306321e341de881704e6144c42f84ab01461b641ee84bd017602f43c585cd107909ce3cb8787066a1b5c36a84f90ff906b63cc87970f2618a4277418782ee06b40c3425384421e4402e878c841f05841078239902e0b1a115c2590471086e3c985570ed608ac31b82690746036410d830c843f231c25b88c283db07b410f424b91ca01ea025c3a50272012c3b8422188121e5a070c7990c5e088404580e0847321340fc422588821992111c08b083d0276484897d11ca154c4848789119613cc04e42218f3218bc24740e18ab20382075c787004603aa08dcaa50a1a046a031c06303f106c6461815b0b1e06c42ea421d84d2173416c41f991ba1b9c0b081f9058d019646c8064841f05dc1d341f9874e076e0bb818703b61dea0afcadf03a22bf40af41ef90ee132403d41e98fa605da0f2c84d112a05da032c57d00ca102a0edc50716bd01ee03d84f10b0e0e7a0d8c15b0afe085a0d5c76f006611040d5415f95be057a08dcaa502362a443c24109954a231c08441af876e0d920afc1b102be06ba0e8caa507b106c656f87930e8614140d7caa5056906b61bf8b6d0ef50426548810883572b8446141538f32052c0a941a1855a07443c641998f1a14ec19f418796fe24120bbcb7d120905a654d857082c32e14142415991f619a2097c4810cd104ae47d86c0823715d4360411991f61b12084c4e10aed041640b849702ca088a080c2cd117d036e2938798814715343cc409d844a1e3204dc0a30005026640b83cc812f205c06d409587c21a62046c8d9084a1a62040c15104390016479897d070627844e5800480e32a9403840778f3218ec368847c80e3026c15f406f8f321d142a882de80cf05dc3c64065841e21da012c791092e0092031c57b16d900f63cc803d0bf1016e04c8798804b1e641ed85f5004a0c8c36a85b0804f050c01340598f321d54364873f0c5211f201ec82f0b2900ee3a183790cee0f4a019c7d50ce1009e0998492803f272c4be89df0a2e1e3c3c584d50601000e00187530f3100164488311000a0682001c78d004e000c2bd878a8007007c2208af511e60ab44e582a1152200ec50583c501621e34001843d053e23642588787004e1e4440b81990f1e12544e989e113d221dc54c85710bc616a424b85f5007a2c740a7899306fe2d7c3cb8b850af61d4c2ef837107460ee4196897d03021784552838300e2073455680590a461dbc42682c115fa2ba456f82690742016c3f6810f00660d7c046846106d6019201dc4090f2d007e013801f0f1900ce13483a30fda144200fc79707720cb400f4027952223cc15689cb054202c401d85370d4e1e3c24a89e1004e2db4001878d16be1e1c3cb8b850ea60e8c03381390a9e05bc24b80090812282c21e88d913a612c44f48877153201bc2b885e3006606b440b840315ea1af4314844100ee1b042078b1d0cde19ac12c806315be05e40d8876f109a22543738285058e0e9c1fd8b7d16f22dec47583850b120e2c211815909d6234c2628aad0a622a941a0829c80c71474327806280ef11741e4406f80761e3c24a878d0f2e019c2a78409141627844e58003087a274c4f48877152223cc15682a1016214dc35388d909621e1c24b8753170a009c5b68b5f06e216a45528447102e130401e8881163a0b742f787550c5208b424282d715be0c0c269833c80cf1e5c1d18753170a2a4447982ad13960a84058803b0a6e1a9c3c7849513c2009c00187870f1625f41b88171154a274c2c189e90962220440b856d0f22282c24b85a910ee264c2608a9905ba0e0c5568059056e00f458e8af50d7a18a40d8840f15be1944324826908ad00f63c3869d007a0f02031c335093101664e588d30202056c2c782a8807b1e1c3c884970ad218b42cb403b80060fdc013c7970f2609c45708b6d00062a445af88f3055a272c15080b10f0e0e8c09787ed05b61e2c4be817113a60a7c353802705b6))) (q (q (ReplayFast.packedGroup 6 0x7c3c5817d0e6e1d4c02d401f9416000c2d6878b0f2e01142e18051058a038419a899305ee007c56f80ab0f560bc40988542803f2c7401289cb11ea0ab4058897d02e20a7c46c84250006136c48581c3072211045af82f70afa158412c82cd05e2007a02dc78b0f2e011450582c5020e016c172802511ea11e400184db058a242c0e1805480b7129414a4055804a272c47a82ad016225f40b8829f011a1e5c46c878b0882000c5af8af50cc6046c32785db0c9a2b7c06784650afa0744028876f15fa2c7442683d10e8607e42ef8b6c806f0bdc16280010576031c05282c315ea1e4c56f844105a6205c17882f905d601bc58e89cb0f2e10243c88a0b0736041c02d8b5f054e0fac26d878b12fa094434080b1053e109446c8a9110aa0e8c2588037055214ac299813d050e042c03f82590a4a1e344c9804500aa1e4421f878b0f1a041c13182e50b56093439b80fb0f7e166429f826b012616e40e940558bde0b6c00fc8f512fa1e2c2208af51216070c2be876f109a007c34d816104720ba40bb837f16da07e40e581d1090a1524067401f91ea242c0e1897d0f16225433c8b6d03960744067801f134a038c04780550bbd0a762208af502f21dbc426867b02c208e417481770cf2072c46181af0f0a033c552829d13210a9e40b82e508120a9c3c8843f0481094607981711216094447a42d3858a09dc3c442518f2216dc169873704a10c361748238858b0b14271430b93261e3401289cb0615094e129802285e7008c4e588f3055a02c2177c50700050ba60ee83a683e707cc3cc40c381861e6202dc05b0f31045e08b879885cb1d643cc403f807e1e62111c2230f310b761ae879882f705ec3cc41bf837e1e6216dc3d50f3105560aa879885b3116c3cc42d7881e1e620abc1570f310b4e2148798813302643cc42cf879e1e62126c24d0f3109d613a8798812f025c3cc4145828a1e62166c4730f31002600487988117022c3cc42cb89da1e62164c4a30f31090e1218798858f13743cc42c186da1e6215bc6290f310ad6314879884a309443cc42af91521e62154c2e90f310a8e36c879885431ebc3cc429b8c621e6214ac5910f310a4e3908798852310dc3cc428d88861e62144c74f0f310a16215879885071b543cc42738e6a1e62131c73b0f3109862b48798847718bc3cc42378d921e62112c81f0f31088636b87988437159c3cc420f9326092a105c681016214dc14f8277063d05ce0b987a083fb19dc3e3822511e207e433c8b6d0d360dfc10741f38c9e167c1c9419586120e8c118816f006a048c0f5819483db10243cb40eb8b7203aa0efc05900050776202879683a710cc33141cb95ea110430941c7932606620ddc5ef0921012e001878b0462012a0d6c52d0a5e06fa04ec863013903fe00b801304be1442056c02b04f9027e2e6821080a303fc028878f013e157c2028798813f10243c8405180a212b44434051880a03fc3c480ad094212d40e6868f0d221a3411b800d0f161e642af845900021e3412381ad008a17a404f83a30156062c27d809105e6073c3e680510c2e06dc18480ef04f906de13282af062906b63c6878900021e4c0a480ab0315051e3cc841f0b19044622c879881ff03fc20287550f3103fe07f8405096a12cc34786930f32107c2fc40ff88121e42077c10d101503762b18666813b03741f6809c801b00342048790801b00343c640e5840e01fc0cf40c3839a157c0a3402f827216ba016c1cd0396139a006c00d080a1e62006c00d0f1e157c3ac802d0f12074c35a85b701dd00b60168309006a10d4118816f015e039438887a0801b00b4204802f038e07240e58799001a16d401a83e8805f205c20287990c6e030c3aa802f07ae09042b48222818700b43cc83490c6e022c22c85cf07e5027e103807f0f12091c04787650ce612340fe40398f321dac07f8798805f00b40128231035a04e41d2802f022100b600184050f321b243aa8637089611f41f580590f26008c1a481cd07521e3c1bd83030ed60344114878709421e340b783ad0116224c22c80c30002173c029828d005a0be420c81b70f0e1e4c181828d0072014c20c827d013e0a2c26141b784fa1e240a1824706da06420d6c435000503c61d2813901e21dc2033c7891216136c033419f899607841f581cd0b2900ae184827900560eca08bc6290ec1041631b879881ff18dc285409d87460dda02ec025139624240cc876300ba0e7c0d9809c81cf1e4c13180e705a5020e3c9808305ca0b3a077c78f0c6e11ec0f640eb8eb617ea070c7990eb203fa050c0a10f3103463cc86430ad217e202bc78f092a27844e5853b016214dc02b40bd853e0232050c75905350096012802280b7000c36c805a80fb02c414f831d06ea0d9a02bc0f300ad01d63c9826109fd01764848789139601ec43b857904160282023c0af01c9010603f810b01bd00fe1c188e511ea094448540038046000a012c22100ba1e42011c0230f261e5c40b8409080a1e443cc8755036d008e3c38025093602f43cb8303007e1e643aa802300821e2407583a3065a09a440b8409080610043c8849d093e155c0db841f01a217f404b806b025a14d421d836f06d207743c68043047606ec0cf40418f0e00943cb849708121e42011c7970812038407582690f2e0e8c01f87990eaa0c0c3c380250936) (ReplayFast.packedGroup 6 0xc42f78003046e106c15780810de9023e018878d048e1e5c225843f0f0e140c0018921123e044c39485ef046e106c01e85e50812023c01887970812112c00182370bca10fc3c385190a3615ac1a9823f03061cf40c6823301f5023e37a83b9029e023c01880e901da0a8a047c60707be06043c58487011101fe3c98adf02f204ba03cc1b50f0d01ce46e86e703b6026a030c99303321e2c4bf878d132606cc125402b887e1e5c40b832b03b2186200fc41b0d62162c047805080371ac42c583c300a1005e0ef807900fe01643cb83a300360ccc19885cd120602ac3c48017016a02b200dc79703be0e8c01280790f86030440b801b0056073421f826102221e3c0a380010252062c1f589031202007a015c01b102e021c06081a9005600940ef879700b21f440228817003606a407e897d00fe106c12083a3061214ac132807303da282c04384df024201e412f890301821654055818b0f1e16ac23c847513260152015c5bd0f11007e01580b500c1006e5488059102e1e5c0ef87d1008a17bc55281ed14160e8c01289cb00f21f0c03f8b5f0182106c220814b029a0a04297802d01161e24485830901fa136c05780a70a7625f402182fd016203cc37e829f017a2364440801b087e041c01b80c9048202241318903031614ac47a809d003e16fc4ef82650386145c5b685a10e2e085c44880eb1156042200dc07f0dfa2c7454880251396021456f807916be1e3c06b801b0afa04ac28a825915ea2db405940fd87461f0c03f8139006a03dc0b7812304fa09940c788f6814f029c0ef808515be01e403f80c10d7e106c18c85ef024e094c4e58aa515ea01645af84410f2e2a4418488110812282c3c680ab0b9a0bd41788b1d01fe0e8c07e40ff96da2254426876f115e220446c820b12fa16d421a871102e5029e0ef808515be01fc02c879708020c6c18b80c10d7e106c18c85ef024e0b5c33982d90126029c5528af5088205dc04d8a911022147c35985330f1a0e8c184807900fe2d7c05585cd05ea0bc458e82590dc62db407ec0fd120603fc10840a789ea01fc5bc8385091613d40fd8213014d042658e810902320964371809b02ee22544268af50edd043603f811a81232d7c33c869b030e026a021c789012204340218243069d04be22088a4825705e42b040e195ea0382090c62b1396035c03d84750b56220a08dc1390462215c0f340cf80fe033a085c0150f12091c05784130c810406220856081f71e2c099819280971e2c0b7804a81ef000c2e240ef864206aa070c12b02b2110419c40b38dc602ca06ecae115ea04ba06bc78f13c21832068c0250f1901360268538819f081c0f040c984e60a242ca40c7800600c440b805e816707a404d40078406001a052c2590dc6079404d409f86c60f940bb809b861a07740b040058046001204cc023020102460778786808301043c3408f8b16034203ec221045101be14184aa80a7087c0e84031880a1e5a016c2530f1a1af42f780c1005a030413b402d8f1e0b1c0ef87d10bb607b4505852f0f2e272c2f780c108362bd41fb859b0062205c0168195132625f426f807d01ee17ac0ef80590ce60a043cb812900ae2b7c3e885db1522005c1d1830901162c74060841b02be023c018806f08fa01e403f833504f20294029852b062a09f43ee818e811f1e5c02c812903be005c1d183090502023c03c807f013e09e2047c1df0ce60a043cb812900ae2b7c3e885db00dd01f601f832511c901be02c81df0fa207b4505852f061205343cb84011396022c58e85ef16be0304220841b07ee166c0188093102e100c01682ab032a132c185897d046614dc26f82c911b20234208857d02362db43b7822a80af0c240428298806301641d181df0612098c1f5845109520a04060841b037619b41fb878f0bde08b400486bd0fa2005c204852f0526091438982570c22061431181b70c42096c1478031062a09fc01a827d04be08bc29e860280a317bc060841b0116088c06d81470c02037200dc3a30b9a22640c54017902e006c00b82090812030402e878f0bde030420d859b00ae0734028405d81c2054c14a8283104d015e0a18025040a08d400980b280a3051402d40138f2600940288817074604dc060875f0bde02643c98051074600940a08409141617bc09b8121102e04a400b80130dfa2d7c060844115be1d7c0a186dd0036272c0e6843f04c224044f083eb07ae19640a3828304460a0458e808f004a1f44297890107c627845058045154a205c5af844102860d8400d89cb0126015c01287d1008a205c1d18137012603040a1820505161c5c1dd83b500b6073421f8261044e24040e783eb02ca091c0cd81470f12059c25484510d7a11c41a580c904fe0c1c1a34057844e073c3d882b3048e0b244be89090b521a0426f805713260c2c47a843900fa0234548805d02d204240e888bb0ac201ba047c09b048e2bd406b83ab1216024429d8279016214dc46c83e10d3214cc12c80ff011d026e06b8788813317e42ca824100b60aa404d825f0a7a0a04055846b0f1212943a886bd082d023e3c9844115be2db4371816104720ba40bb8895109a1dbc2be8877038e1d8a037c25903f9016e1d18025026e03042fc859504820aa404d825f0a7a0a04055846b08ee1e22028c0c1004a0cd416783eb1202073404c401f9326)) (q (ReplayFast.packedGroup 6 0x2bd457e804f0f1a00743c4805f0f1e091c10281430f2e112c0ed879305760c0c12e82d10002018400180b503c2205c0518403080217bc3c383370c8e0dcc02e81f70186071404980bf07ba04b435f80f50212069c1718124809f2db4039835b0e860cec15f403b8f2e00743c4878d0896076c3c981490315003e0028b1d004e21343cb801d0f12008c3c6844b03b6272c17988f3132606842048a0b084a0a7c46c805f01ae0e44570878f0afa03741fc87930292003c3cb801d0f121e3422581db00be1e3c3c9814906060a94027840704ba0e8c1f385cd00d6034a007c18b154a25f43cb801d0f12008c3c6844b0f0e1e3c4f089cb11e6264c2048a0b00c2125400180b503c2205c05184030802076c3c9830312160bbc00082bb04ba1cdc168800f0136093c04b8353057201ac548807115ea06f405c84490076027a007c797003a1e24011878d0896076c3c982bb060609741688003016a078440b80a30f1e27844e588f313261024505806100021cdc4be87870b521254201840115c2242c029827b039a0f2c0318797003a1e243c6844b03b61e4c12e800f0f1e091c0a483b9066e053c13781c10bed018e5b6820d00e60f9c1a9835b00d606f415f40058f2e0074011878d0896076c4e588f3132606842048a0b00be035c570878f092a242c0028a91035d009e3cb801d00461e34225805f0f1e272c47989930342102450580d7092a0bcc14f88d903b62b8448580630f1a00743c4805f0f1e091c3cb80230896076c3c98149139623cc4c981a10812282c06b82f3053e236457085ef000602d40f0816d02de0b8403287970f1a1e3c01189cb11e6264c0d084091416035c179829f11b2112c0ed8ae100061c1c3828027034615f457a876e80cb1bec38b81a50b82120c2be8af50edd018e002857d00662a440d740618f2e00743c4844b03b61e4c0a4878b00b31e3400e878902da1e5c170844b03b61e4c2f78003016a07842e680590c0a1c1c12a405f8f2e00743c4878d0896076c3c985ef000602d402f878b02da05bc030827106fa0162030c01d12161e5c2048a0b0046272c02f806105e623cc4c981a1053e23643c6844b03b62b842be85e709062bd43b7802313960bcc479899303421e5c2048a0b084a0a7c46c801d1216017c03083910f121e3422581db15c2205c00180b503c203ac09587930bce2bd4241853300ca1e2c0b68b1d109a0fe4031874315fa0744237834501761732032c78d00be1e2c0d9897f0f2e10245058817132600744858789004623cc1808099011e277a02fc7970896205c00180b5030e03ac0f080a30812156c034405d803a1e241b9834c80b308743cb40538f0e01bc044401d8f1a1e5c041878f0252000c40b805f0f260f9c13483a30f0e102418182710f22125c00e816f02fe0e5c481878b080e1fc438f85a9108e05ec035813f0be213ac26784cd021202dc25d401d8f1a177c3c3879708121e4424b8003102e017c13887930606020c3c7812907ce09a41d180b503c217bc029879708121e4440b8003016a07840518787092e017c3c9805905021e5c204879100121e1c24b8003102e017c3c9878d01061e3c05a81e10136041c0c286db0dbe043c09e848902ae007438b871302a20864304832702d2091c0ea405980de12f42ce878a80a7062c2e684070fe20ffc1cc871f00d6021c38b80d50df605e438387050b0a15040eb81b880a3000c05a81e100ee041c0b3403f939606c4029402b806200aa016c03107ee106c016878f0b36024c23b805904a6077c3e880450d7a014458e80c1083606ec57a85ef045a00fc20d816302ba045a01fc21503da01744f08495154a282c1d189cb15222d7c22081a901b6051c0e680010c9e06544c9830b15be25f429b84df011a1d8c299887700ca09643c2876f109a19ec0b0823905d205dc44a867916da057c0e583b9065a177c0a785eb118620040bf803f02b615fc0b28190802f00c400b40a78062029a0f3c03100590796018805c83c300c420d41dd80620ad20edc03103bd06b601881ad0f31074e01881f2838f00c411041bf80620a72072c03101c9030e01880c2807300c401c40a1806202820cfc031033d06de01882e4836b00c411140638062018a03bc03100ed00f6018803c835700c402c419b80620b72051c0310145054e018815282f700c40bd419380620b7a0c6c031037d061e01885e4830b00c42dd4155806205520c1c03105ad055e018815682fb00c41a4407d806201f20bcc03104e9025e0188096828b00c40a2417380620ea20b8c031059900260188008811700c4045416980620b2a037c03100dd059e01884e482b300c423e414d80620b020a5c031056d017e018805e828300c4273413d80620aba099c03110dd04ae018885e824700c415041218062138a08dc0310535046601886ca822700c42a2411180620a42084c0310519041e0188110820b00c414240ff80620a0a07ec03108d503ee018810481db00c413140eb806210fa074c03104c1032601880c0818f00c411d40b5806208da059c031044902b6018858a813b00c42ca409b8062086a041c03108f6000c11b841b0f2e1e1c06385ef0d7a1e4c20e8303013a0a340568791087e16dc40b8097030610b42f0878d0106039c04d40ad88121e5a04ec7970f0e125c23f409b8466179c07d827c8103) (q (ReplayFast.packedGroup 6 0x784064823102720e940b78309102e1e8401a80e50aa9002600087d0800f005c00e80210002005400f800712161af44848a0b019217bc0f083f703ce06ec08282b101ae19bc335867308ee211407e84f502b203b43c6801f002e0054004802d01660ca4263804712fa137a003c01d1416008c003800d0f1a005400f86bd0f1203ac0db8046800f005406480068047035c4c98198801b00540108001003a282c3c5897d00461e340798171001a1afc35e8789015e091c47680e3041d003600a801d004605c44be80f314161e2c064886b042a01ec4c988e48007000c3cb40078bde001a001c0250f121e34000800d002a000c05780ab00ae150c33986bf005100960138024805300540648182804f0084094878c804b000400a86bd01920e8c1c780570ce6060a00ac78d004200543cb4007804206dc093811d000d008e00e897d01e6035c2048a0a803f221c3cb401d84a6272a00ccaa5002f1e340108797002e1e2c20487910252006200bc021002e1e4c0b587970356008401280170f26205c176801d000200840b580170f260114176881700520084012816b019207841eb801f00950076064801c802f009400b401f80020cd40a281ff0b99006e2be801a801f2134007401b8076040409780a4801f00ec01f40078002008401e87910f2e001c3c9801f01d6205c39e84af001e03fc0e388270f120c141298149047e008c1f38085036e17bc3c681290316091c0f88281009209ec0888479069e198c06680c50035008e000803700e9007e00387930f16094c00bc001005e0082007c03d0f22003c40b80a0801f0004010803d000e003c3c583eb0f260c143c880eb036e205c09580d10e7a028c25780170062047a00bc0850e1e13f42cc845f04ce08cc05480df0f0604dc2c0400f804200041f5879304a621fa003c78d019200f43c8879701d606dc08c80331416205c201824902a6062419a80ff009a1cf40f284af047e001c00782330b32264c0c0873703b2000447a80250f12136c48581c3013a00c402a400f8042000401e8791102e1e5c07581b7023206241248335009a07943c4824701fe054c39e823f095e003c02082e711d9003e000800d0076008401e87910f2e03ac0db811900662a9440b80250312092419a804d03ca1cf407f8153047e23d40078a0b0f12136c4858403095e001c0e1850d12fa272c013853b016202f4123809d02522d7c07184f5002e04dc43c80e10bde09645488785037e2b7c18281d30c9e007c140804900462db40cb802a802f1e4407580250312005c0108001001a1e443cb80eb036e04640128189009a07943c4824703921fac0fa819f009e1e240538790809f040c15e80cb006e0bf200bc01703c5001e01080010f12091c01284010c0a03dc078823102721dc41da82d5019e07ec0fa87110206001c09d8134809b008400080250f16043402540338f22011440b8032807b10243cb403b801a2c7201cc4f70df900363cb800d08121e42010c02108121e5a010c00100421e2c3c6879702de08c40ce40338f221e2c07581b705da044a010c0330f2e00ec3c9802112161e443c780eb141606dc4ef88170492034401c833513961d8c43b81ef0f1a00f402681b70f2203ac40b8249132601e42d481550b86127c07e404d8a5a14bc4c9811b11ca02744be83eb01ee03c410b403d83ba00f2019c2530f1a00843c781b70f2203ac3c4803b0f261e5c0198047800205bc1d2813904620c240a580350f420464023871104ca0a5c07c818f06b20fac1004033932600ca01fc1cb03560242019c97d0042242c47280f30f2e1e4401d8793008a2a9456f8a0b13be00cc01f8a910f0900ce3c781b70f2203ac010803b0f2601344e58a0b121614ec05880bd15be14a446c857d0202003458e8033109a0fe40e58090809b052c08c403b8f2e00043c883050f1e205c04280eb036e00ec01e80c90242136201dc0010f1e205c01087890f22003405780eb0f1a02ac00185390296074c0c940399216264c0cc40279216264c0cc40238002198432f8121097100863c887970f1e16dc075819b116a06b4413832a801b00343c6401f95ea038407780a4803b000409c823103d6033c0e688ac803700041f3808507e21e0c13e85010229003e00080251396242c29d80b100ce0a7c46c840914150036000800d0f1e0be42068031003500363cb800d01d2003c00ac00107461e4c0ba801480330004022804c802b1484000400f836a00c400f400d82fa00043e88797001e031c00680ad03c201f403780d90bde1ac4045881505f60bd4036818d047a23b400a803100b50056085827c801f000417c840c801b00640be8265001a02b407d814107d61e5c1d180d90a5500361848000800b006400a82650a21000e09883330f5500060018797003a1e243c6844b000200e41f580b503c204cc0e68817001a1e2c3c384a1024605cc17a82fb00fa0be407d80a303b61e4c18185ef1126022c0a686350042073c13687f900d6039c13e40018f2e00743c4844b03b61e4c02f878f029201643cb805f0f1a00743c4878f048e205c225800300020a0417f817f0092014436d808080032c74013884d0f2e00743c480230896076c4e582f311e6264c0d084091416109414f88d900be035c1c88ae10f1e1254485857d01ba0fe44be878713c2001400783610076) (ReplayFast.packedGroup 3 0x200540d5801e80030004204879680031e5c3c680150002008400f8009000603242f781e1000e2db419683b9000a005400f8017000e2db41bf85ef102e00b2002c789015e002c18483a3000a205c400800d0062010a006c27d001a00c4009400d87da030c120400b8042000400a80c90f1202bc123884511da19cc35f8182800f007400c8015001a25f434080b10016001c0018adf141603245af8a910f0a082c46c8095001e008c00d88c30022182a011c019002a1e140018adf14162d7c00780390035003e00e801f002a00ec56f844101922bd4105853311b2096403f800e801b005401082530002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000809000000040000000000008000020084024000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000809000000040000000000008000020084024000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000809000000040000000000008000020084024000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 77, 86, 91, 101, 123, 174, 204, 207, 215, 231, 234] 0x48000809000000040000000000008000020084024000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
