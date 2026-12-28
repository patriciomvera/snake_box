import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee5d53a8)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141852))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x17e27c4b81f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10960b414)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc658523e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12f82e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee35c5b897)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d88a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d82a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10e615428)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1101e9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcdd94242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744a88d) (leaf 0x152874))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x102dfe3fa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11ae2e26e)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb9d6c236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10c611266)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021e43a839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf83ee)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba354668c5)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11762726c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc2d7e23c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfadee25c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f44087d)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x105e04262)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf05d9256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124898)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfedf63ea)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11718d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x115623444)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19626c45883) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x20238440861)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x110619268)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x103145) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e003fe)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x138840)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbcd722e2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcbd9031e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x118e2a26c)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc4581300)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba24c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be33c4f88f)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x107607262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16626c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11a804)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa25449815) (leaf 0x14a864))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b826)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10815f) (leaf 0x109e0c416)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc758723e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfe5f525e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc69873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbfd782ee)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x87)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1121ef)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc2a853)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1348b8)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1181e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc6d8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11be3026e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12c8a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ce12422)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcad8e240)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x130830)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x117e2826c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ea1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x73066)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17a2b44e88d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x106605262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x112a23)) (.fork (leaf 0x1a625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ae0e41a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x120810)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xff5f73ec)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1368bc)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e80c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf95eb25a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c440871)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107145) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb0d5a2b2)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11de34270)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbdd742e6)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e3258)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f899) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14426)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x121892)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11518f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac6d8cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1378be)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21dc39837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11f80e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfcdf225c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12781e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2dc4f897)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x113e2043e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x108e0a264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeedd63aa)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x109e0c264)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12f8ae)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19a2b44680d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c4e89b)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x114e2226a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbf57723a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101ef)) (.fork (leaf 0x15623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x63e))) (.fork (.fork (leaf 0x10a163) (leaf 0x134838)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1111e9)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1035ff260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba56d236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ce12266)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xca58d240)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e23c4580f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1288a0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668c5)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11762744c)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc357f23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x72064)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfb5ef25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023fc4087f)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105e04406)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf0dda256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10ae0e264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x106a0b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc8589310)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xff5f725e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x104169) (leaf 0x13683c)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639471863)) (.fork (leaf 0xf21d439855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc157b2f4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1962ac45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdedb624c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee1cc33863)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x105145) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc758e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbd5732e4)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf4de2258)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239464869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121812)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1025fd260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11018f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678cb)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc39867) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4d82302)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfc5f13e0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba372)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba3544e895)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1328b4)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4561234)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b8a6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10915f) (leaf 0x10a60d264)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc758730c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfedf625e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x10f18d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11562326a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc05792f0)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x4e01c)) (.fork (leaf 0x110197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x114a27)) (.fork (leaf 0x15626c45883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xf61cc2d853)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10fe18268)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63b47586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x103e00260)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728e3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11c63126e)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe618c29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbc5712e0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdb5af24a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10d613266)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be35c678c7)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc3d802fe)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3344e88d)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021f43a83d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106e06262)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16625c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb355f2bc)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb956b236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1338b6)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x120890)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x116e2626c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e88c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2444688b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e440879)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10616d) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf5de4258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10e615266)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcd593242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12223c46889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11a62d26e)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f88e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12789e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c4f897)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11462126a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24bc16e899505b10b7616e892e89d30de449744e78b9e24ca272c2370425137e34f85f109bd138e365872c89c3249c3fb854d0add137e25f888f0bfd1366148828b054d021604285111261135e495810b07ee0ed212bc7bf04ae1f12262c10b076112ae493821b00ee02ba254c21b031a083a253c2ef0b8217b42dd44a58302084a251c15f125512864938081043602ba24fc75d0eb20b3a24ec573124d126e1c8849988861072249c7cd0925125e1b08349092b0c4418982a6890f121c3d884938fa20b3a248c577124d123e221808f03a9033606580cd059912364c6864889171dec3bf82c489130d84493448792621eb413b87b086d71214182c309060a0a9a03cc92706d601e40554485852a0f3a241c2e305d20b3223fcd931b450eee1dd8c0288fb0eec600447b87762ffa23bc3bb17f911d61dd8bfa864f0c9c58f446d864e2c72230c3271635116e1938b1888b30c9c58b434186822c4222ac341161d114e1a08b0c88a30d04585444f86822c221c5c38b15e511361c58af0887f0e2c577443987162bb221bc38b15d5104e0058ae287270e4c548440f87262a3a205c393151910161c98a8a86730ce45384345868a29821f5c34514bd0da61b48a52865f0da4528432b94860cac1978a3487c30cac51843d9924a13621ebc92509ad0f5649084c484cf247c1334265923e099207ac91f01e90f4e36d893287a323842868648879f0d641a443cd924e00e405543c185da140c3c384fa877b030c49443bb97ee00045fc43b582b624aa1d7c605136a180a1d6ca6914d6021e287808712610e2e57382ef15d10d065828b07021b043449a433d95ea25bc57b433396422c8c196c13912550c9e58982f516290c965698ad1154e25a4554400b952a002c1c68393159a0c945408a911542002c1c98339159a0c945678ab5156e2a9c5548a9d151e0eb453f4325957e2af453b896714f1002e1d783b507262a4c1c68a85071629d41a28a6706820c9c1968333067a0c940058da11b3e27da005c00b14090c961928a12867b0cf450e4333866628aa196c32d14750c9e1938a4a86830d0452c43b5952a2a921d7c393071a0ce455c8abb154e2aa454a8aa115222a0c1d6ca7114d22584535432b8656287c1698a2086570cac5114393950e0bcc544438d86720e2c5394339871a0e4c19c832f065629145238a3f146628d45178a23025228821c9c36914a90e361a28a6287170e2c1b4834114ad0e2e1a28a6486d329340018a4e868b296c1768a5c86830c9c19c8a48864f0cb41938a38865b0ccc1968a2886670cf41998a1a867b0cf41a08d9f1b3a27d21a0c00b14050cf61928a1086730c9c1978a36864f0cb41938a26865b0ccc1968a1886670ccc19c8d9d1b3627ca19cc00b14010cce1928a0e865f0c9c1958a24864f0cb41938a16865b0cb41978d9b1b3227c2197c00b13fd0cb61928a0c86570c9c50a832b065a365c6ca89ec865b002c4fd432b864a2822193c327065636646cb89ee8657002c4fe432794160c964918a068017247c4fc4009801226cc005431d801226c40054319801226bc00542ff801226b400542f7801226a40054007801226440054005800a254c00342f5800a254400342f3800a253c0034003800a253400340018002252c00142ef8002252400142ed8002251c00142d38002251400142cf924a248449f42cd9246247c49e42c59242249449d42a7923e248c49c429f9232002a144c8fb00150a1e459800a850b22c40054283915a002a140c821001509fe37e800684fb1bec003427b8df2001a13cc6f7000d09de37a800684eb1bcc003425b8de2001a12bc6ef000d0956376800684a71bac00342518d8e000a127c6c30005093635f800a8497179c00342498bca001a123c5e3000d09162f080068487177c00342338bba001a102c5b50005080e2d98002840316c400141f18a72001a0f7c537000d07b629a8006838714cc00341b78a62001a0d7c52f000d06a62958006834f14a4003419b89ea000a0cac4ef000d05ee276800682ef13ac003417389d2001a0acc4e7000d055e272800682a7138c003414f89c2001a0a6c4df000d052e2528002828b128c001412f8942000a095c49d000504a624d8002824f001c24c8004823b001c24b80048237001c24a80048233001c2498004822f001c2488004822b001c24780048227000c24680008223000c2458000821f000c24480008213000c243800081f3000c242800081d7000c241800081d311fc00440e788fa002206ec477001103262288008818b113400440bb88160022053c285000902961408004814709fc00240a184fa001204fc27b0009027613c8004813709dc002409984ea001204bc253000102561288000812709240044089848e002203fc243001101ce08e800480db046c002406b822e0012034c1110009019e074800080cb039c0004063814a0012030c09f0009017e04e800480bb025c002405b812a001202cc06b0001015e033800480ab018c002405380be001201fc05d000900ee02d8004806b01640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5860b0892a85830b0449647bd876624d21dcc3b912690ede1db8934881b0bfc206415d82ba24aa2eac10d124a17522ddc2ef0b750b5e16b892e85970b2c49642c9859224b23ddc84712651ee642489328e571cac49647b5909624ca396c72d12591eb618e89148e631cc449642df85be24ba16ac2d5125d1eae004891a8f4b210449940c1818224a22c5c58b1251163e17684fa8b1b163c49445858b0a24a22c4c58d1251161e2c3892889871624494443f80121202205c933112e10d433e40398072130c4964369887e102c56d8add15a62b4419287a508162b6c1928ad115a62b742cd8abf15862ab454a83688f4b249c0688abd15862ab454a83688817102c3d287ab08162a541b48aaf152e101439083ad07d60cbc3a983e1145a255c51747ab88162aa45568a9506d11e965538aad152a0da23d1c181046208523ceccbb0bce32f23cdc3670fe60d2a3c4c6170925095649384bf04a913b627689328ea71d4c52047338e66359a3c3c7331ac9102e2058ac8875b0eb453647218e4229ea397c72f1259056e0c5815a85d731ac1758c6c82b70bb4184815a8cd72e8c3358ba48eeb32ec3e98cbc8ee720444944771800a0b323b7cbdd046a2f6a3b5cbaf17622e8c5d28b97131e2e3a3afcc6b0ebe31b2163c2c712591da605589268ebb042c1dc448989120f3226ac4950851013e02784d512511d6e444870a8eb3119c10a416382c624aa3aac34d13320d1a021c92f051a0de402145ed8f9e1f2c4a144ad8efa1e0424c40b3924e02cc4aa80ae8827078c0ee438d87f604941ed438b8e2212dc39643418bda17cc16241a383460684153433d8a4216120e3c4e7038d0cc619887d312610b6e16d892e867317d42fb82c4864f0b4c25642fb98d60bec636400b867a1d541938341068a2c0c1c5800b152a0ce454e8413064a2ac2005c413064a0e3455a8acb00162b923aac33316590cf659f8b3d0eaa0cf45974755868a2bfc22a846d089b0ccc5954345889a1d542058acb068a0e3455b475595c2102c5638abd157e2b7c569896b15a1102e1a28ab3152a0da61958a98868b0cac19c8a9e8657102c3aa8759068a0da43a9832a8eb30eb453747558e4229f23a9c7550ea624a451e84d5147d1d56497892b147e014451e4753947a013c51f474997d2001c5f5474598460014612474198621d04618829918651d06496874118620a946194741925e1c24619473d8e7a24a4673837d19d11cf6673881d19d11cee4998d37113634e2399cd63086a3582207cd83063a36121c9cd8b001236321c6c33915460e4c390838d15010ce62078733075a0ce2399c72114fd0eb653483ad124e020c53547258e4a305c60a827312691c964978c150dd2305a390ca77012229e20afcad115a616ac2d482ce82b701ec03740699256056c034815e8e370b3c17982cc8e1721f44ed88768e07141c32446fd904a1bee444887a8db71b6c37a46f98a7e12cc2564661821a024433081d48def14f429f82c486030c043af892c8deb1c5c38d83488de734741df8d1e8de324cc42389d510911bbe3d589308ddb0c0c17e82cc8dd7040c33b4043925e120c166804309d51b7e413882905891b6e382836112591b66494858903521b462ca82ce8d970de41a541838306061415346c787ba0f7c4a045758aea249a362c69f015d1b0e06682cd006602d2360c18500dd0e7e38a87190589013e027892a873b0e7c1ce82a68d7f24bc16d82df12b61aee40e89288d731db43bb82ce8d2b24c43d889d50f6506a6494858903521612347c7ad126119f642189328cef07940ee467583ce0b3232ec875105624ca32cc8870e1a21da0e3c1c712be072a322c5010add186630a86111285184e30986191285190e495892f0b020fec29682d502b6026c03482cc8c83150c3f745e78fb61f5c16745e58e1a20c443b45e392e205822f0c70d0e590b6616c892e8b5b2d6c5b84053974607ac5d24027804a014c01385ac8bbf26e42c745ad8b5a24d22eec7c9137e1f0a063c0c71251176e2e189328ba71ed449845b98f9227043e342058b2e182c3604165925605944b984a28403081410045b78bd616d62e185ba8b5f1da42d741a7834e06bc2c545b39a960bfc6a645b1845e13e22d7c599104516b6495810b045e059227ac69f09e9030e49489650185148e1a589a3068d02460488523125116966478ca28b4733c417b8cf28afb35b42be459f925208dc061459d872210722c1c9a50849160649783fb05b10c6618c8d768afb0c646ba457b8a8615c22bbc70f0e5915ce2138985083915963c089308ac724b413c827d0e550836106898304110956493869f0a8215c2129c92d04a60954395454b8d3e17c429b45398db224ca29bc601048a17fa13bc1c304ed14d62f8890d10f909de13b82ce8a6714f427d45318866061c2114277925a09dc13d872a8a5f10cc2114277838609da296c92b07f6128a295c92d0e5a276439543199ae20c646b94529934e0d3a289c5131251149e31f863d058913de3cb84f68a4b241448d45138b0a270c2c345118c7618e416244f189e2249a287c9270d3e15042b744fd8be221f227cc1990411080610085fe89ef1e54162416582ca24aa27ac6a909e7063410544f18ade270c2b641ef83de0b3a277c8e911da250a13bc277059d13b636b88db1085121e243893089d7)) (q (ReplayFast.packedGroup 6 0x634465c433083d232649886d711ce1a3a461c92d097e225c39648bf8a3a163a45cc9270ffe12fc493850d0d4a15ba1e9c17b02e61faa130c3d304c224c2441c89d110621fa161c92d07c600dc16141db83b225c40ed48b790ba1e9245ac89f0f5503960cc875281c7039407189409167236c21a8187084517ee11782148bd717bc2f582c48bf317e42fd867c915f12dc1934183854e060c457439b873624d2078c0f11163041c3f248af81e2047c3f248ad8bd616d2440c9270a12164c24e48338aaa249c3fa85090b261a7c24e42798f7209e433e482d8d36207e2f886989033086c0c0821481db0a9c0c180ec810f021c49345e39256178c25147fd8be2222444047dd852a1d12015c02b02461f5a1d4c92b02de0fc420683a902c11e5e498843300f60c7a3b7c19f033a0a9a3adc927044201dc055416d87320e5c153416982d205b41664753845e087c09082148e9317c43ad4745805a04ec3eb47418a9e163a1b7c36f100224c239dc82d105e0b12399c82d0e4b1b9c3644721992e32c238dcc71190d1c4e1f58c5a8df3311462d46bd988a3182351c7490e8118f65d48bba8c632ea45e0461d87062e4a2eccb7f1725175e5bf8b9886670ccc5b8404980922d322dbcb33169916be0248b468a672ccc5a3447588a21dbc639445187d61d1462e43eb8a660fac2288475181914ce3928c4687d713741f5881917a5137622c87dd1779116622787531755113e1c1873b17290e0e1c1872117010e0e199871316e50cce17b845916b90bde024844f1691012621b8333166900a6007800d05a6012426c8028840b1ff417b85ae800f1a8c003820486070e041c142fd86061d943b382fd0e35136e3cb84ff05da18c428e853289930bbc417863d0b6d11fe35e861c88e71af42644471903e1372225c8f50bb1102648985d68713244c26d438787120e1a136c40904d909ae225826a879711cc1e540f788e203da195c32b10650eb61958ac3075a1be456c4437865610dc23f8ac48b6716cc399473d8e7a1cca415c73d105522ae68d8d28914f346469448a39a36349a449cd191a4d22466818d0e911b340c686486f99b211ea436ccb9199921a665c8cca90c732dc6654861991e329242ccc6718f9214e6348c7c909731a463f484988c231421ddcbc70775211e5e483ba908b2e845d94843973e2eca420cba1176920ee5bc8b8a8017002c5b4483580162d9a419cac3086d0cae419832b153520ce54b8aae872735ec1c9446d9af20e4a22acd7b1afd11366bc8d7e868b0d145a843e1868a2d3a005c34500162d4a1b4c3e1166d0d16419844d08da11541b48345160120ce1f08b3a90630f8459c43939afa0e4a18ccd6f06311cce6af87329057357439947879ab61e1a40ecd590f0d16ce69a85b28e7b34cc2d946c19a5e1b0223ecd2d08f911ee672847a88ef338c23b45a399c2168c39e8cea8b47168c67a476f98b21d163928c4288c3304c230445b9822116a229cc0f08a51d0660584508e4b11d43a0874518121c9460c47458e8a309a3a0c74118690eee5ec83ba88732f5c21c440597aa10123a4cbd107d511d640c84750e922f3c3b78bde8e931d245f6481997721f765d3875397221cee5be872196de1c4e5ac8459968a113e1998b30886f2b5c1d643338df20ccc22c844f15f22b5421b433386662c9237ccac108ff2a5c555432f945e0cba207ca2d065d0e4e23f8393081e36221c9c3931b2111fe23f86f9081e361a37cc3931b1d16ce2d98d490e7634fa2d9c5b31aa51b063608d470e7634f2360c5b31aa111f623e8d450e7634ea23ec5b31a9d11ee23d873d19dd11ee2d18cf888ef11dc39e8cec88ef168c67b446188c211dc3928c2088ef1d1461744618e8230f222dc45b08c21c9460f44618e8a30b222dc7411875114e229845b0e4a307222dc7451855114e3a08c3888a3114422987251835114e3a28c2888a31d0461b43bb877611443b78be688a31d245fa443988fa10e43b78be488731d245f9440588f610143b78be2880b1d245f843eb88ee0fac3b78be087d71d245f743e187c211841b48afd08a50f861998b28875b0eb422d845108722bea1d6c333164d0cbe2028721075a0fac19783e10ea513062608039124d1aee66f836319b90e0640e892907022064497450586820e7c16284d10df113a638787130e0a13a41a3410585da023c36040ed85de04cc08280ec89f70bb428284fa863b0c7447e891480df0bb403b806e86fb1f741be86ba8fbb1f741a6482385da023c03745cf9112173c302467785a61be22dac2ef0b6903fe07f86768c8b203c40c834e8a4b0bbc098810701d9002600485248ae3249c2a28644894b0bb42994481843612921e0c5570c520f021fcc3f900120ddc22f84808923249c2b889bb0921109e105897b041d108621289a70841031e213898b0841030e06180c6834f069c49443b1876224d218fc31f12611b2600086c890430bfc45a480d908a24ca37fc0050dfd11e618e8478815f02bc493456f8ade249a2b6c56d124d1fae2b889268a770bcc29d47b38f6624c23d7c7af1261096600082588f631ec449847358e6a24b23abc757125d1f9617780ec86430c844984323864624c21c7c2f7071d17a617a85e88fb70bb403740a98152249a055c0ab124d02b60568926816302c449342c3858624b23ebc2d30051) (q (ReplayFast.packedGroup 6 0x19f24f1c24b059d0cde65d83371979034e010801f15a62b4406d80d3124e26c449448e591ca1eb23a7cc570e9e3152364c6df0d9e1b224d0c92f0ebe24b2180cc6b134231b217cc30105f224ba384c8130b531fd43f740d181a216a4493428b8a8e13fc311828a854b1734444867c85330a9414c892f0e1224b24f0c4bf0d5217fa02fc1c500be072a4d2c4bf134922be4938aa9115d25c64b889308ceb079433a49db860e10cc21443b18762027c1dc49d99266172433e49c78886061c210430d8f1a1e44162428b8f22147c2c7425d861a097414582588cdf12cc19341f18cde07c416749bd87862502139c273126926b622f8d089327264c191499b8a120b3a2acc93507ee0ee21e2c3c51269155e2ac8557058922c609988b092df139c3d249658c6e23ee47788d48a73140436782c484c3098429c892c901b01342c04087901a24ca02bc92f125601141fd82d900ae14b2041c083010d22fe42e80030599203640689c70f691f9646e88d483b307744b281d88dd3013449440fb84760ed2077c0ef01f61f9202dc3bd00b6030213dcc55125e31d463b875f18821be20b9c73502e609ec16745518aa222fa368c5930da1130e49484c3137a1622035c1c500d6072207ec0ef01fa1f92028c5cd111217fa027c051009e24ba139c6e904e624ba457c325086e25ec55e48ab8aa617bc26888ae858324b4160899b05910c7e219831e90df0bd4167440f926225bc3d7417b881e345c45589ad02f520c6207817a8e7b103c39e46bb8d7621ba23ec40f08f9168e35d85a28d4723ec41843eb909a1a8a197c8fb109a0cbc1f58c6088a72134229445991f60cbc22c8bc088b7213422d4849909a21221f0c8fb07c10da647d836880930cbc47d8048868b23ec1a2445191f6213419784508e270cbc47d884d0e25187647d832f0c39113e47d832f089d11d619788fb109a11d464345af865e23ec2d744dd91f60cbc26e491d865e23ec22c8bba866723ec197833285ef23ec19782f6886f23ec1978436864b23ec1978324870723ec1978383173120ee005883a9057103c41545b3881e16ca360c40f0d81224648e8890911b247444644778d7611da23dc6bb19b611ea4e9c91d19fd117e48e8d0087e715142a482c4847f111c1f9837b047e117c21f49d1826204d415349cf926a04fe08581dc827b04f409f82a6939b014c5d7438f93320e3c4a047b18f5e27443d849c187ee041c1da46078c0e271c30042fd98d60bf463649718fea25c24dfc92d05d200cc16449bb85260a5c15349b38a321f0a4d8cad30b362b424d7c46b0909036627385cd0399035e06c80d70d8d261639d8985058926b66928d111a2526a625989a58d4a17fa4d1cd1d10ba347a4cfc231041d267619788fb16860cca4ccc2e505ce25024afc80f0fdd02c6241826f05bd02b649380ad12be02c24cac2eb18be30fc62449918436119c213498d878e24d24c4c88710fd261649988db106b1b3c33e400b91f620d44c48b41127a2614005498987c2002a49ec171165d247667d839b19f923ee57a84e715ed103e49a88fb12550cbe19784c1081d213648e893d12591aee66f8cdd130e1aec426892c930f0db4493498586d20d121fac3f507b5217642e885b059d260e09b813910ed25f649485510a361632201c40307ee21fa4bdcad301a22b424bcc90b104a23524bac2c5068217040ac412b825604a42c2425b8b16053c2c2425784b6095a4b9c5970b32250a4b8c50d0d1d25be4dd85d28db324a416784cf0db125b649485930a2a162a4b5c3f707b5129628d84a4913304dc445c2370419202644c89328e5f12fc44783410a6d0c76445831c84eb1cbc13a872c900b24ac025892b0802042c09a83b484b309c412c436d900a20241b6892c900b20144984969805e1f5a4b3c9290a42144a4b1c23712511b4e496849f0da60b3a178c2f105992586221842880e3022c038491b845e246a004c8ed0011256e47785210f7d255e5aa817d16ad19be5d1866f17490eb65a185328657326c6578cc2864b0cac19283ac92ab00e425f80aa92a7312462f460f96aa183c5ab45c78b8e0f4635283d092a3347442e8d1e807f02bc01f80aa82e32d540b88b56929f1f4428b87c4929b341c689494b889a11b2339cb7b170516f61a085bc83e32e8c3398ba4836f07c40db87b08013227c0044949911e21da0e1c5d303861a3a4a3c933104a251636b888711a524fe201892a83170a8c14e82a6831306240c582a6808301040ae493d980a14e46034937889224d2426ccdd06de337a331c6d7109916f62de85ba81c3198c49b4085810a143405540db95a62b4406d80e1059924ee2dd82c4927324a411b80c0926f19a44a149259966331a038c0710fb5248e1bc8928923b30141308c06923704dc104491986c20d2414b82930345245e11884f8922b0d741a446d38da61cc20acc5ff02b21812489c34110ed23fe68a8d2286630cc416648fb9a82100c6a1417b90561b0418c881d089a15f4236415782ae05ec2c348f98cce0b3a47bc239128123d61a6899d069123c65c18b9691bf1cbc4e8873084ff140c2c7425784fe1f1a0f7c9290a421f1412b81ef0b151f2624982cf0dca1f22469c67d048e1ed225ec20912f2083a0cac4bd0e5e065430048d18b1a26fc26141738e5a05cc39a48cf9252164c28b858a919b) (ReplayFast.packedGroup 6 0x24fc1974459952a063c22c4861861621822d2c30b0b49012654a80488e272a540c787128c3b2a540c7861c889f2a540c7844e8b5f2a542d744dd952a063c26e491d952a063c48e4333952a063c19942f7952a0bda192ca95064916b60c785ac8707063c54a83829077063c41d400b831e002c5bc8b8c8633112418c457d889215f2542c30b19152a0e0c78b769503063c5ba4a7f86163232464c7ff1191257e38b895e8bbf177c2c5403d807a1f5a270c4e1068d29f64948379068d29ee1bc834691f3199447c402f805e28fa4afc7f5122215344af4a799222153434c44759252150440b88cf0db10b0e4968361058511460c7830b152a114438d892308e929de4c682f310b929d644485f110ed18c6318840494e7139c1ca4a7182da10a243ec88910f929be443882510ed01ce03982cc94db1ac430f882c94af1b5c52b492398aa0c0462b4449926a35a42248d6a861732041858c810f02320a185c9310616320a3b5cb9d0ed52036406892e83fb1504491852283f307f40fc82cc831f2dac0c78b6c939b2e3c5cd89cc94d70d841a4436f86de24b2534c055059929266898cc314910d3e1b0834e94cf26b468a463d8c7a0faa532c1350929298e1bc834a869f0de41a74a61862a0d1a16ac92f07f60a3c16a48af952a24a455e89b105ed077e33a81de886f2a5421b88ae93c72e145cb89e294bf190c6314a5d92621ffc28686ee94b71a445db47118e1a1c441624a598c4e18a416241f5890607d44cc4437886e0c944d88abe94af24c43f985d293bb04dc2fd487d90fa277443d45399262103c29c869494ab00bc26086068417119c105452582da1492529c5f50b752946099813b0929293e1b98357069529361c889c6930b0d544c246ed98d61bb46364a4b880a2eb45df47b198d61ec4636406d80da0b32524c5a31a0d291e0c08212880b24fc20243eb927e0faa21cc93f0871211e49f8846877724fc1dd4451927e1142389c93f0e2511d649f8474948b235c4b947098a861c22521c705125a0c1c1ac86f4948308bc1044a3f808e1f5a47dc78f11f528f610c85fa9477249c3ff84bf0add28e6494804d127128de2a0869d0d3128d641489fc8ce72ebc3b5866b0ce528ce4148748931b0f144c682cc94630bec3784a2f96aa185c5ab4a2d8dca1f342dc476798d61d9c63649e380a62eb245fcd051a0d20264c688be88f305644f1860487cb10c423c42fb87ca202449642f198d631b417d82f0929f253c3e4499b933624c2515c005059d22fe1e288be9337266c243498f92621f344c741e383d2078c4a041e5827216c2081c1e502060762514cc6b0d7231b2513c92f0802013416a40cb924e086c49380cb13d90b6e24182da9447288c49a4a25880224ba511c401098928864448932936b24ac117813709ad15d64938575136a220249fcbcd044e2f2a1a2c34516862d2a49dc93f12691cee39d893a922b0c1c48a4a1f886a236c19145a78b42169c1674a1d8dce1344162462d8a42096a2cec62b0c5a110c18384630b39286e34d8050898b24d422184c49433153c2a982c482df05bc0b589408a4f209429388d4942f14042c747c18f7e277c3e047e98fd20a641a449c990fe272443a4a1588d604dc10a4035806a01540ae4a0186c624b22fdc1810bf527de35885410b15207e48686b10a82207a4e7c5410d31262e25c898a9383172430241cb90220e041a5405f8396017c0368482937b02040e2498f8daa103a4c5c1530c0d19de084867689a7134c26882d8930b0d7c4a0420b8436082a2bac575124d259e0d78a008aeb14242c98574926f24a440b89668cef0d0433b49138e3a1c7c28848459112244a420c84510822e8c5d28b9b131e2e3a490c93311ba19f2448c71f10ed06be3f581af0add223610d884d831a085223dc43511b6271a22fc47b08bd114e23d888c880b101422943e187c22d8a1a2c34516c9117e22f889088c3117c685445b88b621342308c528d53116c627464388b6313223bccd708ed089e11386a9124d015e02b86428d930444364491f930a24ca48cc46b043604dc2fd48df8efa27da458c8ef126e273a437c13313811d164c5891881cb119c07247338f2a1cca08fc6290a061d02078c11f01e10a6e14d874487170e2c496475d926a110c3ae44a1924e0d74250425d872e09722a8c7910aa11ec63b286ed0ece21ba379cd1d1a3e1bcc4de4395872a22c21d9c7b11261002640a8008814f237c496409b926a026c05383b2917711a421a88bb08450996130826484c7098448f82628dbb098449086dc8b6f1a8c2db4a138e3e1c741624a118dae221c3964a0f8dae24b2506ccd508ed282e09a8a0980961f5a503c21d042e2502502c92d111e12fc3964a038efa23bc3e24a0184ea0b3a4ffc4b300a127f62e285ba93f7119c21149f9833225824fbc8e113eb189447d42a5854a24ca257c4af064d128e1bc8350880f24ac0268407094605fc0bc894093e71b5c46146bb8d7622324f8cc4118910cde19b87751261013e027892a93df1fd449849ed924e01f405949eb8e3e1c743d4426784c2099a4e9ccc30b47274c66885a2811b008400c8675011a076a4f4c17f128127965aa817f16ad0ac6158858080c724a4026859e80c3018403181c8893b249c24e89b50ae91e265aa8b570c1e1e223d4c6350c660b123d3c7a70f52)))) (q (q (ReplayFast.packedGroup 6 0x1c0a1ecc64315dd0dc61b883d88b7f17442df873a8b97045c2e5846c9617221c382887a8977249c25d85950fd529763bf877b14ba122a57cc33910521b7c52ec9290d622be24efc9df14b92c2663c8860960f2afc17b466b8c7a19ac5434a0f8ebe310217dc2fb07c61d8e507872c8e6f1b5c39b47618ec21d8a1abc35706ea0d32574c5210f892b2e4978c5705d62b2a1c9c5090a490c161828ae884b30a7412c431986320e4a43cc70f122221e24ebc7c513ae1f0a582c69d14f12c0e488855515692c060d1821e959f061c4ed4aab91ce2aaa202c631159e101257fc43908b52aae2858aaa82e7070c0b985d288ef330c23b4a47845e291a57ec6a918c52b5656a8a2895b7142456d47b78a121f443db419d833a126a161c92d052a0b0a236c61f11f21922226c44d08d91a3e280868e95f713ec0554af99252148440b812b156d26ce4eb89b28a77142c28c853a95ef1c4c4d5852e95eb26ac20f4af3851a128a56cc02b092d2076413881c843f087c0908ad895e30c942994aef98c62bb663c89f695d70c1c574c35906912b9e24a84988a5f0c1c2974ae591ce24fa557c43301020722209c43b155d08a6114841294a720a431985bf0ba2294a51bc61f146d08460908210933b04844ce46f9987e1be2512cb7b1706175c5124a85996a331a3d5c8f30f551be635e8ac5150a1d7c62b86f89547110c0c389c7036a0762543cb7b089e014c31e448f805e0a9c0cfc19f091d22d647988b495071f443e341f5887610b421041f383ea07cc4cc4a818bea2a1c19c448f8476123a53fc4930d2929f608d81151335193e327864894c7151453e49799a3a202468f484791de25e203cc25d00f20a9a2c6c90b122623ea29cc5ed0a71096618882588a4b0b3c249853a895f152407584ae86c71fd41b141a18b1a24a2009c1a10026149240fc69f103d082e0c6820a88b7211c22d43bb8776116a424c847109111561dd884886330c6422a444d86321132430ca7f10c127de53f8c9e87c30f845414345868a2a0a21ccbc5087124665b08a808a4f243429346c5844e1b12455caa3124d20763bd881c83fb15340fe46e9901e24bc1c088110dd20b62437c9f7125119de07586768d93042436443e9830224621d0c39b0741088e1f482229037206c49847078e0e22aa411c86f125503d627380f487af013c1eb40db80ee208a002cad315a2001406d4a3d89ce2b7a48ec30706ba23d2060c08f018100be14b802e91cb01ec082451f833a067c4dd427f8a3e09fa401c80311c90fae0908a3c869f24741f54123851a0d841a789a714c500be091802e835b061c0d681dc95c7187c34c452983aa01740ee436386c614a44644459975a18c2195c32b13c50f3e18383ce880b11642024ae1833208c43ac4adf9266221c36b867c948f08645234211843206341084ab590222ad256ec5170a752b6e3e887b2917f16b42eb4641851a1b2a2d9c90b0e1e2044320447d8d8211f42d946e18fea150c45f40e381c6162a239c4730dc12a1663b8a8486572b3c5d6417b998e317c5068c7508be0cac0bd40d595a603545684ac395a62b4456180da95b308dc10a4ad7942e0b1256ac2f505e12b3e3358b8e800b00142d3432b950a0cac2d14acd92221c5c43a476788c234521ecc04f07b11d966358c6d0ece1d92261c4cf09850c06146892e84f72a14180827a9597317c5624a2580a62eb24c4c90d127620944c48705144908b6116841295932f0c21c445782da15ca1afcd1d131a347a111c45706be088a512ca2512552b1e5af8a8090eb21e44f38874958b31d45424ac385ea169a4c0c19103260a9a43fc635094921ee43d89cb10fd075e4c081d690db21b466386bb141a1c6a560c5ad17091e1e2d685d88b1b14542c6457d88fa1e1c2be4abb9896317a0fccc75150a326a0f8c1f9000a07c24accbbf080923fe47f892c87cb24b4146898513320b22111c22307c923fe16589590591137626e83ea8e37224c4d688ff0e35267610c818d13392ae668e8a771a3d1ff648688250ff90a6e023829a956f286416284d1064d0dc61c484c6844b08941b883e48f47086c3d14ab58fe61c3c3f74ab3858a047e28e811e95630bac61f443d887a2abe2168424955b188431182c495571f441d940c3819a030a552c929102e14842c54aa3897216542484a9f953e0b12550c5010681207e31b881e953f0b4c2824a9d897e223c29b494f902e253a54dc38110220d1a54cc22b042e084254bc6d109212a5636b86ee93671f444d94a7d8c6a29f2549c5c30a092a4621a8424951f0dd41aa834a951b0bbc1cf8a8b8a920fcc245881c95130db43fa8348950f0e7c3924a7d8a3e285a4cec2370eb125c624985090d29257e2a0854d14f91ea63198635073e1ea436f881c91930db43fa834a8e4b1b3c4138724903b1b3c392481b8a1a23222d9c5b30f0e20723d5c81b0f55252e3bc895e8db325b436c44a58a02129249fc98f1335232e367868e8b1b047408d86d10b1a26e44b641f9974607e45d248bf9426133640887ee895f133419c84af05891c4e18388ca85e70bcc16747098e2e1c2201ec02700790c2e389830a90631b3c4b847658eca0b3a3b1c6670cca03843b182ce903b0c642be894a889320742be417b8892118445f817a831f063c54a899c8e371124418430b86161c6a197c18f152a) (ReplayFast.packedGroup 6 0x7ec18b856306ca021a2c3c1fb059d143e0b4816689db1de458144478c1e28bc167443d8d361734302440f8a1619220f9c22b11ed01f603e81f287eb142c23643e5809a1dca1cec2730d7d06560ca892c871b1de447187cf14ad0d1e4a88971134507de499892d0dae07da17dc0290739030e48880c3072224d2061c34705f6030c3c2892885f724d417d8927054211a4435887107f629441ed80c312520de4026834b119224cc1c682bd056628fc275849505de2a2a17dc927054211a4061892906f20d2c4648933124e1a7c1508469062221ac43883fb14a20f6c183831510ce17c41bc804d05f60e3440482bd056628fc27584950e4a0bbc4c0839514e60fd42e782c50496140453f43cb925a1ffc1c6c9f312590d1e15080c3125211a41bc834685f7249c15784b9071a21c417d40c3921a030c1c8893487931e843cf850e85ab0a843ee849681870fa423483cb079221c443583fb054224cc44489270d3e20242f88187087a1c4c207831114a20c4c1ed83df07ba030c1fd82a114a20f6c1ee83df030e1c4c21e89331112249c34f8541115620242f882d507ca24d2061c49501da0bbc27385ff0966030c162887f07ca24d2207c187093624d2061c0c30d910f960c38933124e1a7c2a088ab005611ec221813b02162c3c4c7822d0dae0fe426083e485ab0fec1508a5107b6298c29086b1126622242a0869f101217c4169804b081e0e0440b82d50b0209cc15b86c9058a0bbc3eb8494881f0b4c499840f0b92170c24982c50f8a1b3c2228a91161d103e49985ff0de213045888a3f12d90fe649385410d3e14dc18b43f58de2139c1ca8934877324d41ca810709ce173c5188159049629dc24983b7077209cc51040fd81fa0fbe13782cc879724b449986d707d2249c3ff887111850f2623483150ae6110c49a43bf93520b12165c9990d8e0b2a1dec4790f7101fe083882300fe058218bc9270d3e2a5a0fbc927125a07dc25f8490857716244e2858685631ffc25f852a85371a7c4e7427d9266225c2e1882f09d90306494823b009a0fec1bc80c1077a016c534816684d704dc23583da814b05d41664099814a0262132c04505b1098e06b80df1319094e49981c79112209433e40c587be0f74363823d03c603140e387a4847b0f0c1df8940813302643de41fb926617243d2824b0c1107de49684bf0ffe24cc46d8897010e2764395827d0da1064627782530bb904ee223823d07f1030e1398a228177122c55940a182762c3203ec1fb03ee0b32015c2a108c60994050807d0056030c49a80bb125201341c88a5107ea252c15840c3814200ac49a826514a20e441fa82bb0695028605d8379125101f60158265126602ec061846307f624a402680a1126a249c4948123072217c444488090722249c14d8a51067612540c880fd072a139c03e40c381760de449440958722104a015c93304c224b444b8095097e1ffc396870f04ca02ec4948933125a225c13080950ffe12fc2958317009a0de4395831515b6160435c85c90d3e118c01585f10ae218241c586df04961eea04ac463124e0994499892d112e02ec494804d04c20fec01587f3012a249c015833f04c9025605089350722249c4968a5106761c3c39684c1147e02b424a80cd032203f2015c265062e0254131826b07de24cc4968897017624a4026826107f629441bc83c907b600ac49a819101fa030a1e4c391126903c60c880f086370eb449e8ac684cb118c132407d924e033405684c1006617fc166807d0d890abe25c849102ee181a132c2a104ca02ec49482af1266099405d892904c224b43ff84e911850be609b83da855f0be44a58379101a0abc25142f986f20d1a132c265124d064e0c9806e84d3110421d86c684cb02ec3c2892881770be418b8315012a0fa449385410d3e22ac18d8a5101760e4449a40bb830e118c1fd82a107b610f44998261126a1d7423d80a50176103c13287d1092609a442e82f507960f22539c2d30966125453985fe9623095c16785c908f11e6e4888a130fdd0be617c839112690fb62e486d085f324d418d8463088615ca015c49500961f5c01584c105f10d961c586de85f324b41a5879b06ca14ac39583ed05f20b62510c4450bb927f62e1840a8b0b013c02685849067110c08581d4827f110c09f480987c60e32112c3df04490eb62db83ad12311ed62e1867c867b1ac419e478588ca27f2061c9290186028604c80a105c10c6e18d839112690c6e13088331266236c41288890f6a209446d892907d2249c18d87f50f0a243c13083fb030e1edc4b289350eba110c0468808818324a409d813301820a9a419c3e9124e0c6c2a6869f04c20fec41988ab1266236c41288890f6a21743ae431b86360e4449a441b86f20d1a20ac9330236049c2e484790f490c6e1f4892704c20fec486831b060e0c5420d8415144224a449988db104a103c04389650fa20234404875c8637118c18d82a106f20d1a18dc92907d2249c150846312be1a7c13088ab1266236c444882513b20c6a510ca2107d2249c34f82610a8222ac49988db104a2c3e20789d909252c3609982a695df24b425f888f0e221cb218dc18704c21df4249840f0636258449a47dd80961f724fec137046e2232086c8e70b8a27f4286869d021a12340ee4439975a10e2327c8e70b8a193c51a473b8cce)) (q (ReplayFast.packedGroup 6 0x1f0216bc92f0802013416b8a268793209453a43c39266173446e82788773173446e87b884df09bc511439d8be225221cac89b12650e3e10d8433031a26f2035c18d086601aa123c24b048e0eba1b3c7c5073a1f0a1a7c7d50fb2250a195c44511de1072193c32b14490c861318958863b203c2dc41db81221234324865103b50c6e31587e4862f020c03542fb844226f20f0c10b0476078217cc5cd12410b5e4cb82d685d324b436b892d110e15da170c9330e3e284c16ac6df0f690b4615384d90597274450442c39262264c19042c18d4624ac5a18b4b06350afe5c189cd173a19ca15ec32d10f905d60ba892a85730a643878522856f0e04408834c85672004500426b873e2ada134c0f90b7d098e21b86a316962b1c5c283830656044212cc35d09450896444887683fb24a41bc8a3883f724a44b9886e83ef113c20241e3971e0d3a0dfc9270ffe15c20dcc39b15bd06be1b38986833b204457440a596aa2d5c4958957014905de3fb878f0b6504ee35088d9063904ce10d8181133d044621b86a316962b1c29985ad144a2dec22780530c61010e00c801b003a010a07ec38106f2233a014c2a1005103be49688970ec5038e49387ff097e15b206bc4bf0c0103163bc84cc8187125420d40c18d622b8a03fc55514d901f636785f880ab1694431402988c600a2015c895100500a6014802b125208ec0c383fb126a0e440858443098a0ec407f8271018100ae49981af00fe01540148927030e00ac1fd8935072217c409d84ad088611ec4448809098a276c4c782d107f2130425f82c705820f7c1ee835503c608bc09f40578a02127202ac055072224d202ac1af00520fec13583dd07be08bc0c38935098a04fc137813b00fa19d40f1804506e61602014c07f124e06bc499802908c6252c02a8391126901561fd818d00aa202444485f10d3e030c358829b126a015c1bc875514c229cc3d440578c6a18cc1cf86b1126e297426887a880ab24a4026837900ae08d409b852d07b61b2c15982bd0eaa167c02d82e1147e0c4c1888055054e03f449a405786f2202444485f100ae1a7c06186990eaa29843d48a73126900a62318029072224d202bc3fb0a821534494895f06f2294418983110696015c1c8893480af150449485490a8a0f6c36f82bd147e2a341534029835e01fc49380c501ae00a411a86b1026e24a4026837900b6015a06bc3fb035e038c358892901ae09aa071c0c300fe249c34f81af018a0fec2f8818d12662224404869904d618dc31a80d71252197c071838101de01140258935093612b453984950dbe0ee2077c26b0b020acc1a540e3925214843e08273144500a63bc8a6307f61a7c17c87f5018617c40c68699026e18cc370879b12520e04374804d046e0acc15b802900b6128c24180ef0929035e1bc86cb05662032062c3fb0a821534494804d06f2257c2c0834b14a20c4c15982b505f60f6a054c361092a128a03fc07f0f0a24a203ec2e305d201f2050c241087d01fe03f8391126901fe01581af015224cc03f818d0a3a1dfc1768361137e118c11287dd07f624d412c82a70142041c1ed83dd01ae1dfc08880eb11b6149c22283b1045e031206bc09502ee204406b854f08c61ac431a887f043613ec3c2888d015e08e407140d7898a110c09d819d04e603f4116833f0f8e035c099417788c60bb449a8259014202540bb41338fa60e3a062c675116102a61fd81af06c200ac03f89bf0fba24cc49a8259130202a4062813311b607ec31b88468267031401581af00fe24d405487dd04b226041fd846306c226fc0618095037e0bbc09983950dc20f6c262813b138e03f40dc81f683f724d4262826f0cea08bc09f41f781ae27b20dfc4630fba09644c084950935031601581af00fe24d43ee825913020fec23185f1126622241b089bf0586048c0fe82ef02660e541ed84e7037e236c412891f0aa603120dfc02b00fe06bc49a87dd04b226040fe8463026602540bbc463044a0d844468a4f045608e416540c5926a0e54273810702660bbc4998a310cfa1b3c162875d14ee12c4265860302ee185c0b1823511a102a62318361062a1de41a4407f80fe0e4449a407f88c606bc40483fb03ee24cc44b86d7044a1f741b0802b126a09644c084ed03fa01fc0998107072a047c28e83db09ce0afc26f82690eba110c09d847b045a25bc12980c50786098c52681bf037202a203fc93507f6118c2f88933112e1b5c03f847b126501fe03f846312660b5417783951432139c4138ade80ff07f41778133020e0e541ed84e712de1c4415c8adf0dbe12dc19381fb009e134c2ac807f06e60ddc11e42698a9e18d410d8afa83fb118c16a41fb85720fec25b8327009e134c03f837304d107be12d81ee83ef06bc1b08463062a1de41a441af87d206bc0fb8391126907de1f48927062e150434f893303f620940fb41fb924e118c2f88541031a1a7c49687ff1266225c36b84bf0e560f4c38981fb08f624d20fdc933131e07ec4cd41af925224b449387ff1266225c36b84bf0a561cac1e4869f0ae20de4231880d0be206bc35c85c90c12092c1b286f0835f249c0d781fd15b50f2649387ff0d3e12fc2b88933112e1b5c3c0877b0bd60de4231880d09c21db43bb85090f42161a18bc92d07d2249c3ff869f097e150449988970dae15c43bd83c90bd6) (q (ReplayFast.packedGroup 6 0x1c7a17dc28d05f6119c24b821b12560c2609885fa81530c241b78611125e0bec10d892f031a08c4054461192522af419283ad06d20d145c4844f1092273415f84f316f502a62338759015204c449544f3922201fa1a1c66703990c261b78369068a24bc17d8bb708aa113c1d68325157a0c24497828d064a2af4495812302620c9455e81330686036c15386c912690dbe1b7892a89032e3c00580531085113e0058b8910810dbe0728b2e861308c424042fb801a0a44008892a84430864279417d889e05f2059c30911c902be49380b306de02ba0f1c6110c2a17b20cbc39d125905f633581e281e70bec11080f3059a03343bb40d581a603543b8815e80eb01d40458309032e1f6a020c92b02fa01023d8c92b045e066409b87b0808324ac11d80409007239c54a4801807200dc2ff47e58a4220443df43c59a3a347c42d83c505e509ee0b8892a84972b2c13d8ac4848b091412586f08f271c5c3c9830713de1fba3eec54d04111f662198463072210a221fc36109450dfe1bf83fd87fa10fa07dc92b009a100407d4271926a09c451144a58c7612923eac92b046e08323e9c8dd0b0d0f6e14a846307b51f3e08480eb112e12dc2c047b1925624d41fb809e81a32b4c56880d301a21ec23e1c93b07ee21d23ddc889075d07f604881fc8f6b0c543be841e8f5b119c1f54405880a0ed23d5c44308d2061c29747a9872209923d0cc57125e1cac42c8ab10c851e7606d89ba8f2f28444964777806202d20c4c18900dd139609084e48ee7209438546c9925e0de4364476d857e2b222f0c8870d9a17823b1c18103d6077239bc9d114811cd60d788f487db1dbc24c41bf925a249c25f869f079606fc3884255924e17741f68254813f24ac49a875d098a027c01d473192620c3c3cb40f1873203c2396c43312661624498472b9096214c4918c628e5310dc29945918a42205c2c846a782161a9a2bbc69d0a1a239c2bb40fb9256042c07d45a98ef216a22a3cb4b158d015e49387f50a8e015a393c30713f51c9622189348af7249c368857a832b24b4387892d111e065238fcb9b175d1c5642888571285035e44780d68e271b7c11246f9833209920cac927125a1fdc25f8a9d032a259a355c89d0d56250a374c3390e2229ba179ca2f05e50f2648683c889bb2dec02984dc8dc31ab42c546cb8a66001229ac50d0af113f653a89eb0c410fee44484fc80db222429a405d92760fec29a403b821600ec09f883300ba01b226bc10b009e18c426b88748d9324bc1388a268d4f1a9c49546bf8d3e17c453c45618ace158434a46b99256041c353c40107691a864868a6e8b2722242f8869f13810996221838c80bf10d402f40b1925e120c2008265016107362848592839307240e68435147919ce44484b30b01197e0b5816f128205fc1d7438987120f5a2e5c2e30b95194648788850d421fe446c87ac8c9f24a42cc880b0b1518c6027893b076918262e686088c3b1874029863084bf097c47f4093812627a2310c5f10535138e3ff84e28c2f17ac2fcc8970b9a26922a8c7290e4e17fa27fc4ff0aa1177625f85fe8b27164c3e88adc8ba324a41c0852110dd092612282490c91172e12f82c88b8324a440b833c8b7f0b2c49a45bd86ba2552158c2b11259038e49388b90d4a14344e180e281df12dc077453b91f2124c29d82ce8b670a6438787050d9624ba008c02d00210cc6494852110221ac42aa858a85e7183c17980a481bb06344c840c98be20cb4520892a80071e7400183308113022406480dd128101b6036810105990c7649985cd1112167c1a083bc8553124c3728779063901ae040806a807b0aa401e40e1913a227c07041a38346161a235c46b07d5167e49985cd111209e2058c0b10599075e4e885b083ab075c0ea42f985f224ca28cc5190fa223bc3be89b31405162638a881c8b0f2bd4211434f8bda0d3c16145838ffe12fc44b87368b0317ac2ff4393843221320bcc92d02f21cd208dc11d022a046c1c943e187c22d541a28369165e25fc5ab4141865a05021eac92700720f52086c627021909d613a892c888b209c57c43378c42193a0fbc1f7022102a614680a886671de437042cb87220cda135c33904d5043e087844484c70ccc131401180220b2a190c33306410d1e1a3893086cb279c1b24577824e172a2b1c779156915663c78846895f0424257435b82260d6a1dcc3b9126504ee403813a867b0cf4494452d851e202213fc77f04fd14ae55589308a3b1ac451b44fb823a29f2276c93b11410e362c1841c85770e344984185857624a2015c6a70055036e0c280da89c31adc3d5411f8efe298a009c77f023d003e007801286fb06bc1be4331866232ea26cc463052a2baa00ec01d0032029200fc023003e0292269c1b90eb9133601c80aa89971be449642df91b229120b1c5c9075d01b60b1803b00d90b7649782dd12ba0b7a25ac2270d3e083a258ca9313c1126e44784bf0a950d6e1a0888f09350d4e1ad835302dd0cde2318443159d0cc665e8337066100165548927157a24a42d6818f16aa2d5c3078175000909d649382c50e221bdc25a82750da21faa24ec6a500a1126e2e089a4888b17442de4179936e1cc20b5c16b02f20eba0b4c2cd02d205f41d7441b8ef22c0a116c187045909be13789348077058c01d83b4880b25dc0ae43d38a32) (ReplayFast.packedGroup 6 0xc7a321c5f510ed031e21580c68a6b1a7429a462d93022bda311c4670b15187609b896a8c2f312c35e4615846a1ac410443b7926a1ef44d583b68b97172c4964611925220442aa86b10c5901a620080688bc310d43e945df8d9a1cca2ecc3e307b517465148765125a0bac49742f185e21bb44d043cd961217441e645d795da0f842e8c92318bd16f61128932825b04b410c82148b6f24c43c5868e8317249c2a08574802f24bc00b801503161b220cbc299051a065a1adc35b12322d0c39445a1870219144d3834a8b1708dc10440ab837a0704055442393a2086c2fd440588ce01ba121c4051255036e2d0858a81971e1c22c406f8b6e0a54146892f00de084c499406f8a3e0a542db8935088626ec14b849505da0a344978361084610744998435073622243a48911069a0e04037807701b60244494872d0b7a170c13c87b90ba219fc33c867b0d8a032c45682430b4d1746499888901922004344821b0b3516f6494826b058a1a24095459b925202ac05a85410b36032a2dbc0dd125516ce20e893307361bea2d6c5f11435168e04085bc8af322fc0298a4a8007168c0018cc280d324ac026823700d1157e4948abd136216ba299cac7127a0c921b4c787127a0da228dc121148d138e28b8a8289af225c33144b79262239c3d740ef81de24b2257c3dd140d0f961f28584894b0dbc4e644818886061c3ec4455902e1f02227c76111f1112e5c78053172e10e2192c32512322d0c578443f87da24c221bc93314360a9425b86de84f70d9c560827b165d0fb636b88e713be206a099c83b02650bee005836f1082273417d40498cce01221f0cc7b13ed0f3663d886087771aa439543ad8d5231921c1c6430e550d161a28b8686df0d145c4400b868a002a0c7c18f0bad0da60c785d886cf063c5c2435b886e16da193c4370d450c9619285b685f3135c49542c181d619ca01dc03b1255098e131861c83ef098c0fb42af93ae0d9a134c63904d10ab6157892685570a0c11984ed0baa112c45242a9900624c2148c28d087d09fe271892c83a70de42e8406d904a01b20aac127055100461488010821f044c087415181f212ba065c5df125102a62f0892c810b1e2c252407f8a3618d43a040058c4609fa000c00112220014000892b0c21001603f8b2f06d20d1455e832505822e242278b430a6624a400084690d2e1a0449580cb125e0d8417c80a91882086c1f485fb0612074c09a8b8f139a125c57f82ab055a26ec4f1873100ee00140428955016a1ffc2cd857881970d8447a83110626274410d85fa80ff24ac0724001925603944958001155210dc351834505f202a46208b2f075a113c03f8929157e25ec0c783cd15fe0c9c3c280cb02a217c44478aa9086e2cbc1d6897b031e2e143878879126a0e7449d844302160e6c1d880a516860e0a0a8c1230f3a24ba05fc811061a1fba03fc001155210dc3518345165e0eb45c4844f125602a46208b430a6602fc49582f902a224ac0548c410f0a29b4447807f0be2153c2a98123125e1c2c36f893282a308bc10d835b03a601fc497828d06c2119c40c83490612299205fcb8f139a2bfc4f1836f0b5a25ec5aa818f0196029423387850be2223c3d180bf02a205543878877126a0e6c22183b086b7086c23289dc81831f3437185b880030eec1ad89290a82000434e85f101821ec21ddc001072224d21adc001031a24ac11b821b1429000617c80a9188224ac000836108ce1f6c2d984670332039426f839d09ce0e6c49a800f15cd000649480a912560004620835b0e1e1fdc40887ef0f1a1e44072861712650d6e23380a918820d6c18a8307103624ca1adca6b05320be423380a9188229ac14b829306b6119c1f6893486b70e6c1ce4001988224ac2a685411252119c2af85450d261f6c00087db08ce0bbc1ad84950e8a087a000c3f300022c0450d893285f30be41f4892a85f30eec48680a91882223c17c882512650be61ce872305f10eee49580dc86df2aa421b86ca8267210409942fb95920eea099c76d077502a60548b4307c102a6054800b0ee202a417d813307d224aa17dc48108aa21245db836f17120bec30a4771970e210422a8849176e0afc3b8466b8e3219aa3b8c7710c2a201c1b7881f157e0c941d6892b133a2cba403cabd064a0eb449580e5165d1f6e0168135052e28fa3b8caa9086e0eb44958b2f01c9199e19286a28c2b060433384670c2a0c9455e879d12550bee17d821312651d6636f8748817f0d8455f8abd046e223409a8131092a125c1a689bb017e064a1e6cb890ee104ce5bd813308aa2edc05483cd026611545db80a90eb21e7449543cd879a084c49943cd9256074e49484f306c21ac42f881810d36086c23380e50bf60c2409a8495092e26ec17680770326074c20e89fb12660e6c21a872d00a21d2418e83cd0d2e06823cec6110302086c2338ae1061204d424a86db126629d43bbc93507362b9a308c21b08d224443084771970a1daa3acc213126519de4e885fa84272434412874882672dec22781330c3e086c49582c1064a10dc55f8abd15521ac431084f308d21842099c21308ce04ca109c18104362af419283ad12562cbc1178121042519ae26886768ccf0fa44954615875a24ac3a98b2e8c2317ec1848135092e12543ce42fb87d224aa054c92f01520bea1b7cb8f00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x221c34d85f1025a105421b84930a0612da063caf71261030e2c4816a813304942ec407d833224cc061892d0a0e221c49a810b00fa15042a4854512521b7c11d8099087e0c1c274846b10f501f649a810b1266030c496850700fa031c11780990242221c221861f0d3a013c21f8107060e0ed43d482650e4e24bc1cd842b080213fc47a887b02ce0ae41bb83528187066449a810b02921504494823b028e1504494823b126615142a486df0a9a24d4085807d009e243446e89f511be053c3cc84f71262026401782ef0bea0d641b588750dea030a0a3c147005e090c189831102da060a121c5411252110c20e858702da023c0da81e0829f187c34e83bd0b9a1cea0a4c07d018e08bc499869d020e1eb40a3c93300fa187c49a869d0be217343dd8051131627fc57b89310cfe1434473848b0c92194c51a41078c3e243447788dd104a1a6408388d48133013c49d824280fb24d40cc829f00fa02640a3893311ce191c0dc41478c56051c499409981320a7c49a804f126216740a78932828f09941f64099925e01f449a804f1266141c117853480fb0a7c3138935021624b41448099028e0e5c1cc893311ce01f4247892909a2175a0a3c09905120a7c314862b0d3a066449a810b088610741898311062a24cc2c48a8114b20b4c0c189fe81330a24496829f033224d40858443009e24bc200828d1266239c03e8121045e08540b383db0292051c04d8099058d0f6e294850e80fb18a4313869d0be222242e6805113fe10f41df86df00f90f5e488833285130a7c49a804f12621674499814f051101be0378348877b24cc2f888890b9a167c1de414f8c52189c08586910d1608bc0a74289926a066414f862b1262110c1c6859d125a042c49783d7126a066414f862b126224b44978443071a0e6c49986290c4e1a4414482f887af18a431386910d160be4509851e853f24d4252829f076a0f6c498429f926a0f6c49684a5126a110c085822f12620c1c4998533079e121414f863107ad0ed61178199126a042c221804f1266141c0908631076a0e343d4839b161502261f8808887b71a7411783db12650a7e49a8933045e048414f4533818e1afa252c4a512661eb428344a58d3a24bc27f8935125a0be449884a51265147e32e822f0c6113fe1178935018e013c58281390d4d13b60178494894b08bc1ed43b5821608bc4da8989076911c63fb873488532d2c299421583320852201cb8f0cc50fee1b3893d158108d633384a5046a05c4597836708950cde47c833681a3034456243e384c20c7a17cc28d08ce0f3a144c137142629d210ac22f042908d6560844a818f1a14063414f873e0be43e18242818f119c343814f018e24c41f68932829f053c49a8235060e0e44466414f8d12031c0a78933110e1c1411a830710ee0e6c4664235846a031c0a7893307c60a24092839287c71c1435043378e060b3a144c0c70a0e24ca0a7c14f125e08d402785351269053e06385071265041e0a285f509ed031e233893305121ac449480c7126a2674498850d046a1a742f888890b9a0cdc4c5805113fe0ebc245867e818724bc200828d005e090c08380c2818f031c499814f060e24b45758293052e0a344978935042610cc0d143d7851a24bc2f8821307ad0a7e14f82130f550a26344828887b7239c28685cd091a061c09f43d78532147c2d94289846a031c49982890f5a0a7e34e85f1111217343a48213131601441d7839b033224d437c867f0aca1262144c933051224c4473850d046a1a742e6848d030e04fc49a4289925a24bc0a7828d079d053e4998289018e0a2c0a7829f12220be4090823507250c3646e8558814311041bd80a085f322242e687491466209c1df414f8a9a24c447387790fea15dc4c7814f13350a7e496892f05121ac43398928851324442a68933018e24b411a804f07c60f6c1cd829f02420f5c38b880f110624d408582f9072e0e6412181450bea100c18688850fde123c3f889290d6a1ab42bf84ff143a250c3df82890f8d0f5e14f804f046a24bc29a8934853f0f8c1ed839b122224cc063869d0be222242e6874907f6262c4ff83af053e0a0c1eb8471115213b21f1c54d126608d434e804f1262239c4a587790fea263c497814f133619ec2c9853512690f6e183819908661c9421443c395fa0f820afc60f02bd0ee63068820849331241e1416b89a202ea0b2c06f092d031e23180c6825b054c0a68600818f04dc0968931060e24cc49682350d3a013c2e685f1111224d41fb839102ca1ec40b586b112520a541ac83db06a20f8c1ee83df06ea0dec4c5894108760ee4063412d926624b4347829511ce143411a869d009e17342f8818d025a08541e7898b00a21eec0dd81bd098209243eb8679072224d233cc7b50cf22a24188831301d91a3e4a58029125d198e56086628cff1734498867b0a1a239c2b3848d0492263c29d8187027d0efe2f583be8cf724c433c850d11ce092233ccae51261175e2c480ba8a6b042c20082428a0f173426f42a18542065a207c9af04250f0e1d685d6877324cc44485f10d3a237441283b9078611b42838478829f053c0a6853487130e2426341b7926206dc20745df8e02177a339c30706b22bca001c0031a0d0f86576899507c1198e5cb8053149519165bd85788877110421d89408997092c265431f8102) (ReplayFast.packedGroup 6 0x11343608152830b341c0c2419798aa24bc42c8a0f07050656373895a831f11844514185935a345a0b5ccb51991002e005884082ab355c41541539aae1122041c0830b1d05460d7846f0fc20d3201dc4010075051e08482c0814311740504145863e24c2034c069125504be08982688253152409441258156063a08cc11902a90046006801082471c640a840cf88de1fa205bc3c3018502ae1ad836680fb1ac42a081528093012456340018002039203cc5a510d100de49a839704e1000623380b711ce24d42f88a1b007222242e68443000200dc1cd8825104e20a42ab819903b6109424c83bf067602aa01bc3e90002244405b877900f2239c2f888890d36173444882250fbe1c7452c81b70779000649a810b07d201e464880b70eea239c0a284011a2217c450d88890d3617340ac8b2f1a56333c0928037073620944138829019e07643ae84c504de355c0b58ca7171e24b462082730f020004175812312522af400980bb064a0efc0978aa910ea341403e82f315862d0c13182f7046a0eec12481470b4a32cc3a7886d09c6268a01bc125016e239c1f485f1143622242e68225025e07041f488890d3617342f88159028a24d420080b700f204940d28199006e239c49a85cd037212b40ca4037925a0d840cb803711ce06141a541c194b21b3c33e4125926a042c22180b7028a17c450d88890b9a2434092816b062207b41cd88271052076449681231252004c05d83bf05a61dbc21281bd038212220f6c0b7121a05ac3c08935006e01e44738145080217c4444869b0b9a05640d2819503da1a0c346892d051a0d8434d834b070206a41de41ed828a222434d85cd0be2056449a8401016e01e40b58781032a24b41468361034a00dc47381850695076641488270736173434d87cf01762a8c49441858d360e040c283bc832b239c2e684d30a5606520d2c8e7126a10042e68123125a087c269819590ba135a0b5c935088602dc47381450b9a23d41b0892d037215ca092c079016e239c0a288890d3617342f88159040e0ef4067c5f11436209c41480cf125a0d84091828d12520d2c29086b101760e0409540cf91ce222434d85cd0be2056409240b79262119c03cc3e9060e0d7449a81450be2286c01c8889016e110c067816b033205240cb82251122128c387871d125a172c117807882d724740a240cf9222247205bc3e9060e0d740a284010be2286c01c8889087a187c48e830d09e624a41bc804d15e609640508063127224b414e82a3019e02dc283887903460654215842f080d05161f4892f03da0e6c3a4891108de222434d85cd0be2056449a839913560694473858903720ef4496850b040e0d8401b810b02d610140a2841704820b4c52c848d03b206120d2c1ed073624c41ae830704860fa40f68935125e0e6c3a4891108de24c448a8307072e084c2f88a1b034a1782121c931111217341f1867c834b18b40d282970b4624b20f6c92f08ce0fa41098935088615cc189831108450616494850b0a2e19240f6818480fb1b5442d87a4806f01f401b4241901e168210fc7d10a1614ac15487810e69081e08e83f483bf1104120837e833f042c0cf4183926a05b413882a680f324a444485cd0d36204452c84430802097401d89d1040e01e4176814909fe060a03cc1ff026a04c403c419583fe02043b4403b8d4e00ec025876e8117022c0ef41838bd60b142c085bb0ad219840c2417b8d6600220a9c4cf0b2a16420a7c92d06b2097a096c9270a9a17c40ca41298bde19ba093c60d0bd102963078a2f0149045e4138658818731544978afd0185008e6258c5f04950086011802105e1041e08a81170ba1031e08e81270ba1030e5768a0f0491029651580a4806f063401b40ad921a1dca028ca0d1aae1c6a01bc14f018e041c4968935006e1a6c2e688890be201440ac860502520f540bd84c7081202b400980c30dbe189c25382330ba902b64dc85f10d3617344938889100205641b0812d0186294c05580ad0b0e0c5451685a70a7505161b0849500dd00de0278145006e24d4083892d124e03c4497828d15b100de4938107125a031c0a2814f006e0d8402780c305de2b643ad89ba829f249c0838929043e1a6c2e688890be205640c1414d8e721cfc43a4145828a054c0a6814e828b031c4738107009e2444121817b0d3617342f88051126a04a40a285550886076c36f89b50e91076e34d89110c52140c1e081db10590a2624a858684871d4c4934183828a17fa0bdc5f102f6286a0a7c889029d05ee094838907a9031e063814d0b5a1d4c493414582520dc41ea40c79262051418380c7125e24d4083892d081e2bda0b5c39900dd02661fb8098828b013c4988935018e24bc38b8911088605244da8a7481330e4404c40c79262041c49682f9111224d40b5891102f605144488825018d05ee083893502d624d449883070bc224440bd818301ca249a0c1c69b0b9a17c453a82a50b3e17fc38e86dd08e60f520bdc443029105ae02789b4820f041c49a416787f62e5a0a7c69b0be21822083c14f0dae239c1528443073605240a784ad124e0394083414f888624c40a483070bc2249c1ae82a504c20c7a0a4c39b104a0e32092c7cf0dbe140c09287cd08d9051e62488590b4a297c1f08863196605ea096c90d104a237a092c5030efe0eca083c6d711ce)) (q (ReplayFast.packedGroup 6 0xc4468281b1007a24d40cf893505a6003c153403d8132046c188893507ee2944076803d00e5046e69582331052080c0ac87bb0f7217fc12284790926158408d4233924e1a7c498877519220fcc16282ad0a0228ec18f8c41053d02662f8869f126202644c78889126220a42ed82330f72142423c4233911224c441485db0b6a05643dd85ff0466124c2b08524866f073458343258916026218fc98f1262347c4a88347092614943d78567107e17fa04cc3f315ad00be04c802f063e084c22b4321833224d4495823b027e249c498850d0d3a03ec497893311ce16241908927126a24ac11d813f12660c9449888e70a1a1a7431585cd09190c96085819f004200bc0b68aa2864309dc2e68a59091903ee49a892b033e00dc07d4305926211ec256893e81670c1405989ba8617189433285c6840308042da42e9954e249c185845105d2315a152c28d06aa0a92174cc4105bb236c3be87ff0dae251c3db82718e0a09c2165c9270d4a09043d38881063906de5bd892b154e0c9c5a181b717062af414e81808553162454f42778d4a09da07dc0fb12550966444825880930124495427f924e347468f89511346216c13f42a1924e24a44d88abd176e2d0c4958aa7078a05f428d8b2e834b24bc62a81a4833724ac5a1819a84ff12e42bd42778be627fa0dcc8150371044e6248c5f158a000c49940bf851624440698113051624442a680d3021202fa0c5c27305b906063228171031500860c0802084eb1c541dc42658b86137a07dc9d101f5097e35285cd091909562a189630fb906860d08928837f34741af83a70a51066e5db83210a362cba0c8c587126904f6273800e827720a432140d386721472010c933004224b40698927027a034c09d892a827b17e423384bd045e24aa09dc46703c9035e0b6826481a724ac0108927125a24cc11785070242119c1c9402188ce00841f5892a815304bc162402188ce02a44968933124e24d401084df0b862bdc0df89308043249c0108933125a225c25f80d3126209fc06b892d01a6249c499893107961ffc25f82e904be24bc14c8a7b061a24aa06bc9290a7a1bdc1a085c313c2109c49540d3926a02a457b4021926a02a4499892700421a7c06b819a804302a461f8aa7064e2dec15c8345165e0d6c15f8849126624b449384bf176e2b241c1813b1262324412f87ff05d2035c2d28c57199e329c3ba8863004202a44938933027624c449a80d7072212641898311027a13d2010cd2b032224a455e88af1362034c6248c5f0042000a0cdcaf7126106464938231096904ee49a80a915ed04b649589d10fa900865978b430041035e493892d097e225c13f87ff0ade2a84493892d0ffe1b5c44b84bf0ade177428085c315dd02a62338933125a249c25f80a90d3e0a84054893301ae24cc054812d04ea24bc10982cb1269035e154892712521504499892d09be170c34f85f101ae04ec486849b104a0c1c44b84bf03220b2c49a419180da196437482830c7e1884356847109e21fac25d825504ee066c2cc8190855324bc2df8212854324c41e587ff0ae209f43884275921a209415082a8815324cc4968927064a0cdc499892d112e249c219830706760c1c2198337126624b444b8927097e24d44b0839708e20324054892b045e1cdc21384b505da27843978274867724bc49589350bbe25841cb87370192109c00682ed09610c96498827d064909d62e18274866f24cc4968927066e24a40598917125604d41318934866f24c413e8325925a24c41e586d70ffe236c2db8710863f03c4276430d86220c4c4e88622832b2a9c55e829d06d1057e49385410d3e22aa068cb2f157e24a40688020823b205c3ca819481a72a9c0c580d316f62a9c597835b170615e40af811d0149057e5bd8aa7165e0d6c5c189270316057c2bc42f982420882058c541016106862ca84c281631ac40d0401b864e2dec1a28b2f06b60afc5c182c70872029406981248033006400d80b085af042c11784430a510a8e10b82a28117022c1664175820205d20cec78f11de067202dc92f1252013416b805b07dd04b6493869f0259012e090828d009625a20c5cb7b165e049417c40fd924e150407e818a85f3014c5254021958a132c01080c705e62a1a13fc92d0e1a09fa0bac17502b90b1e5bd82c685ef086427242c7917e09a2160c46511310ae61a2800a8563063457b42a986f2148a152c373069503f607e88c8854708744cc429f87b2014214ecaa70abe249a138c49f0b0509be4b882ce84d3014c21c4229830208a202bc97300ad098e2198443060e29c212fc92d0dae225c158414f96f60f143c380530c79026e04d814e834b2bf40d2425986821c2a0e3c2611266173446e81c6835f299c69581ae836f06dc1ad424b9a561b020f3c40303ce0292121c6af0d6e250a120c933104e20d210fcd051299081e08782ce8007329c05b8925141a117c64d800283db241c0edc89f09c107661cd85bc8383056419b4073926a042c221875d076201ca0d2cb09079a1d7c4f840039a0a000a0b5ca131089000e6538d11195e05ac5068a67114e000c0d2400180020372001cd11126a348c6928d1d1a3e254468983c700050006000893283731acc45a409d813a0eda0dbc93d0a8d06960aa81a480930c9449e804880a3218c49286bb00a106be0aa8d23034b) (q (ReplayFast.packedGroup 6 0x3414028408996f62a9c1938abd124e24a44d8804906de2d0c2d7827b0ed624ac497800b0112027c5db807d016201a205fc93316f6005c15040b3994e1dd44948d2b00fa02c44d18d0500a1027e22d819681132b24099819680d30b1c00e817103e2006a017c933031a119c0178af71269017e33586df04b1010e45f893d024900be0c6802f124e24c43fa892f0e2e005c494892b017e010c02d402f88ce24ac017891100be0c44189873680bf24c449387f5002e24a42a18935125e24ac0178911008615d4597881303421de41a389b1176e06dc6488aa7064e2af4024836f168616bc13d876b1592030c5bd8133032e06943ba886908ce34ac62a8d110042161c21a8d05131e111c0be802319362a14229889302aa11340a986c11a46299c23b8ca7195d010e2338121044100be00b8929124e150c49788130e2e16a44984017802e00bc49a8307090100be010801708ce19cc4978017060e017c2338935004224ac0cf823b033204fc0218467005e24d400b8a43121606642218acf01920762021c0430eaa0e64098837b06ea27e404f80890429017e2338017004219cc02f40638bce0b0a02fc02f00be0084233801715d60a5c49789331256018c26c821280c7222c09880b280bf24bc38b802f1216119c4938933125620940c6878f101e22244c182550b161fbc32886370ffa1afc0bd87f10d56011e46b88e911a9010e4dd8aea805f119c00b8935031a2bda00bc927002e00bc4988043061623843be86a50a1a119c023892f00420de414688c9090e12e4278856d0b56018c495405b851624c43bc87f50d4a143447382771112017c4c786df09f62ab41628975040d010e23380470042010c49a805b1255010e0108047125e0a341bc8043124e005c4988467005e232403489330be224c428688e70aee127425c848680d31de4530405f9262239c46540439256267200bc467008e24bc0178931004224cc0218017011a242c1bc875506220c4c096404d94be2bb46538d111572341402840178042011c497828d06f2010c23389351256013400b84eb00b6244402f405b831a24bc146837903be0134213830d09d6161c21682a28087249c49a8931008e119c495899d046e0634497804d0802077c499802f0042010c1bc828d002e12d416c88c905ce0b9402f805b05820824107830d026a04c409c821d042e0a8c21d842d0346135441288db0b1a076202fc28d125608dc0268a7b0c820c4c15a89d10d720b4202dc5f1125608dc497804d080224cc4988021124e1de42a682ad0152016c17a810100d205d449f815d03fe173c02f40a98be2047c1eb86b10c660a6a023c933008e24aa04ac9310fea04643bc808f84de24c2023c889008e06340178931126a249c11b82f708ce12d41068139026a0254186808f0efa236c463898f0152173418581c08153011c0c6892712620bdc5978aa7005e08dc233820d027203b4010830d0eaa24d46888c91176e329c3ba82c11a560d6c193836f084e04d4667837906f6085c10e83750de6023c3be8b430e52236c4c78519088e31545bd8b83057e04cc56481970b4a218c2bc80c3124a283422f88930b121dd40108aa7124e341416e8a671882348c624847d18be34846898d0713a632bc64d8ac501a2174433580850151023e0c6808e81db02540238237124e119c1068139031a12d417b89071202242c4988779124e1fd4444818d126a0c343f68587055a10d449f85c9048e14dc3dd87b90966182c30688290a710256023823708ce083409a8139031a0b0444489350e160c34412808e808f24cc49589310b12249c017811f133a03b44938931005e17c408f8589012a1a4434f8889121a11a44ce818d126a0084047849905a6011c09a82970fae0e6c16284c1040103b644485f1124e1a7c49a802106220c4c4e880d5058a0bbc2e18495137617fc02384c10fad03561698147027a125204ac02f126202540468932812b24cc4938931129624d4010818d08ce03b414a8095151e035449540ed924e24c40178467031a047c2f8869f126a1d24519892b0eb20e6c1cf899d05a6048c0a3812910ea139c2e48839106e05343a3874d001e124c37f8495059e0cac1e940d5852a0e44233818d046e0fdc30e8a15014212ba04cc93111ce1e0c418408f8b0e12640b68443020a023c0d981e0811b1df441288db121a2592039c493129e07f44eb4041921206e2017c467005d00f64bc8115068d00be0178199046224d422184f9041e24ac0cf813f026204d40d5816d09a900be233802101f624bc4958935033e0c844998443030e0234085823b027e249c498894b199e16240f581d50122329c08182f1171e2a9c1938b7b068a014c38f82b918aa1dd46488d11005e2cbc1ad8b83172e112c22d81970b4a218c01e839b072205b43a48d051a56084c169804114b6292c05b8003004601440a7895112f2035419b40418be208ec49a810b12621dd46488d11064a176c13287bb1882297c57680511a3a06fc1d28040807b24ac49a8321194e24c464880fb171e2a9c1938b7b068a014c38f82b90042110c497819f1266249c4a58187011a042c116823b027e00bc597835b1706112c22d81970b4a22242f8869f199e16240f481eb03aa024408182f118aa344423d84ad131e00f449a8213047e008414a8a8f0d8e187201ec4990842) (ReplayFast.packedGroup 6 0x2aec0a980bf0155003e00c8bb708ce249c00b892901da24d406880a9004224c40c68ca71112333c495840105d6010429e82a5084e089c10e82170056315c00d85cd037a06ec20f8425001e0c4c188843b05a212544e884c1004a17f40bf85e280832a9c1938927002e24a44d88abd00920dbc0768b2f00de002c00c8bb71592116c23380d101520084498818d194e1dd4667892b19220bac688800718ae006c3d0843f06861a9402a8c411156297c4d18aed124a283422f8893011211340a980ab1a0a299a015c58900bd006e5538327124e005c49489b1157a01241b78b2f00de002c564845b12621dd45a18c911a2224d45bd81b70776015405b8925141a117c06989d3195e07e44a98abb188205f43ff860f145e0c12003c02b111224a429081db0b12205c0d0805f0efe285c516801b0cae23ac326864f126e2a9436c8973000e1d443a18274803724a440b852101c61f1403986af0c9619543e585ed0b921c54093401988ce249c00b892901da24d406880a900420a344988ca7154e0c9c4d88abd00920dbc597806f0eea333c64882eb00163444358854114da047c2f8862102be03f45bd8633134601041548c57003200bc68287111882212442c80550d76224c044844d02a602ac5338a0d124a2bb41348a5e8033249c00b8929126203b408f86b10c4218cc01080d1051a119c07e815f0d3e17c449a802b1112148449580f1062a0354162871304a200641c081d301821f042dc8597059e23cc32d864d0bda17241238126803324c4054877508ce249c00b892901da24d40688021051a06346538c91023e1ac431086330552315c1758aa7064e26c455e804906de2cbc037800b0be21a7c495854101fa29b407880d5058a045c620884910b201540af8ccf16860a7468888c9003207c400d8a5f15da2494506845f01a6274c65781f912a60444307830481e324d40c6849881db02a44958121002e24a429084670442119c0688017125224d401089270a82012a071c9290a4224dc3a58454809724ac02580f1092a06342c3842d0446048420086b10eaa0a941c9838106ee08ac0f9858502de26641f3840d02c20ea41d5841c815324cc4938931002e24a43bc870918ae008406882eb154e0c9c4d88abd00920dbc0718b2f00de002c2a185631882212442c8775192202a45db8ac914be2bb403c87f50aea24ac2338d1100b606dc0c68953084e07e41138a8504fe329c657847708be224c044844d02a602ac6828a6681c724ac499802101a2249c00b804b08ce24d449881210ef203c40c684950b0e10d44c782210ef224a440887f50a860cc408f879b14a61b42070c6b109f9034e3b388a701120c64058c153043e02c2068c0171252000c495818d08c604dc30a89350006249c00b892f126e013c4da40c79252205c1ca8931124e150c08c87170fea1de40d085a9011e21cc43585c9048e28c2061c893124a0224506844d14ce02ac0a940bb83ee05f4625832e816724ac33384288163349412540ab9a46092a050cc4b0759027e695857c811334ac0aa40859a561cf203ecb0910c501be055876a80d313344934063830e098a01dc03b125501461b0806e8027004c0c0404d809208d2021c195125500be1c881d8803b0ffc0504013809209ea001c003125624bc4998013042624ca009c927002e007c009801d004624a408e866b08660c1c0c684670a42205c47780211486109c1e78227052600bc46287c500860bb40eb404391120d04162812f05de170c4dd815900f6018a017c82501920892011c929023a19ac288881711de20942a1890b0e2e1e3c0f6819d0fca23ec4e4805f11061fbc023828111b20b7c3a3824312f9007623381210441004e49380171252148440b88ef104a1df40428589002619ac154888900be0d04288810f0b8623f4482801d075d007e49380171252148440b88ef104a24c43be80850b12004c33582a91112017c1a08511021e170c47e8905075e0076501851903c61f22009c46705f1000e011802f124e005c494800308ce333c5538327157a26c4024836f168616bc13d876b1a563154497800b126a00840c6801315ee2edc0cd893119222b2400e801f145e183c3ba809f01c60bf42d2893318820132020c049168616bc13d80431255008e4998935005e000c49380171252004c5538327157a26c4024836f168616bc13d876b176e2b24005809f034a119c0c68af712621dd464880c310d214346678d2b18aa24bc21f858911ce31040898107018e23e433586a50b9a2ab4324401388ce063457b8933125224bc2a085c109a21484358864f008224c4009861f00fa1a7428688170b12239c2bb80bb01a611d424985c512061b9436a898f0c921bbc18a844f01c20db406787568007000c49a8467031a2bda001c017011224cc0178ccf154e0c9c55e8927125226c4024836f168616bc13d876b125631544978d11126232442c484670b4a000c0db8bb70cd6057c058811f00d20b1452985d104e2310452f8aed0165000e4938017125224bc01789311266119c6488ccf154e0c9c55e89b100920dbc5a185af04f61dac4958d1100062edc03e80b100d2030c0594003924e005c494892f005e24c449984670eea32446678aa7064e2af44d8804906de2d0c2d7827b0ed634ac62a8d1100422b240618869194e000c01180b3017e)))) (q (q (ReplayFast.packedGroup 6 0xc1c24040039256003c0018021126a09742338019002e24a41838359056e001414683cf0f1e256c139893306a20ddc0ce89270a8623bc20c84110736100440f8023002624cc44489290f1e256c48588ef0a4218ec45e8639122605ac4c1824f0c2a234c0f740138ab2236400f86150026274419a807b143d007e4948521051a07bc1f2873700ea0bd416d4019926a003c1838467086627e2009c6af0d6e0a341ac8351084e18541b989d1140e01ec17f834e801f24cc4958927002e24a4002800f08c6207c0c6891a801f249c00b892912620014495808d0efa003c41288df11fa24141a188db131e119c493850d000a189400b8929031a109c11382191112173418583d1059e19a425c85fd09e21fec30c400f804a2cbc5538327124e005c49489b1157a01241b78b7b057e24c40028021000624ac0468bb7159204cc00f87a10eea32445a1829d0026315c05b8079031a236c4128019199e1df44c788ef0a4224d4233800f051a10041758d11084e0a9410e8217194e00ac3798925141a117c44980288033242c2a1801880570bcc3c482e3055d00a6193804906de2dec15f8bb7159202dc4928a0d16862a1c55d81f9195e274c3b380ab010a113404f8d211a0a2532012c931000a24ac04684670242088200cc7f50b1a0312002c93508ce0ac42338935003200141c8893101a200840c681f5051e24ac01481370c3a003c54c83df07ba0a944a04019926a006423382b08033005c49488110a420014010846701a224d41c8892b0a5a249c2a1828f126200a409b861d12660f7c1ee80c7001e06342098a99004a26644a0832b06e6062c3e04005926a001423382b0801f08e4220837707f9001e16a848a800b24cc4958c911262119c0688aa7064e249c00b892913622af4024836f0016003c597806f0eea329c00c8bb7031a2b2422d80050056109c113821d042e001c23380d10042249c1528017125214fc29e86df138624c40c6828d0a42222449589350b120aa41a082ef0b860ebc2ff81590de209142ad84c10aba0a142498a0b0d2a1254530858706ee10d4216865f047a09e416785250ce219b442f861b08fe2192003cc570f420154003831306221cda003cccf154e0c9c4938017125226c455e804906de01bc5648b43125600841758d11126a161c3aa88f5085a06f41bb8985036e2794003402b800a24c40078019031a2edc6538775165e24ac23380d1126a00ac1cb8d05084e085c02583130e6d001e5438006809724c400b8929044e22ac6678aa7064e249c4d88abd00920dbc037800b1592116c010828d168624ac64882eb1a2224d42c38a890eaa23d421681bd0aea0ddc4c281b7134627941dd8a8700aa0284020c6bb15da030a015c18d00820c4c188802a8083119c24c89348057006449589d1031a119c5204005954e0c9c4938017125226c455e804906de003c597806f001600645db8ac908b624c40c68ca70eea00145a1892b1922119c01080d105d634442a187e30fea2404483805b0aea2dec0db83bb00aa00ac1cd8d05084e089c455827f0082222449889270b1202542e482450de20ebc428885700ae0d02020cc57016e24942298893011211340a980ab14ce11dc65781f91576254c0be8c4116aa2d5c3c4844705760814309402b924e005c49480190a86063449584670042034449a81f5005624c43ba8ca719222a9c1938927002e24a44d88abd00920dbc0078b2f00de002c00c8bb71592116c02d81b7077601542a187f50aea00143f387e31112034449a892b08022d0c233802105d6344408c81a1088e023c6828347150e17240508aed124a114c4498089089a054c0558a6708ee32bc0fc861718821b5c23d88b70eb900ae24c8025831a0a34290831306220cfc4e884270412185411c83e5054613aa00dccaf112611dc0d74019802e24a449389310a42003c44480051256034449a80210a82272c48489030d3e057c348801907360e644d58397004a0c4c18a80d5092a0b4400d84c114aa238c4ea854b092217fc1fc89730926170c41e828705060c9437f825110f5009601080d1002e24a44938931051a119c35880fd139606340af890312122444290888911761d541c080250daa021c42a884f03f500961fc82cf0966294c245801a80330014348892701a2003c34f89cb125624d400c831501aa006c498847b1269006e49880171252057c0108927051a1484444898f00360fe41b1856703a5006e498811f0dbe24fc52988d30d9e0c9200cc935031a119c24c400f9256119c00c8021002e24a4493892b000a003c290846701a224d42a0804a80330484110400781422bb44928a0d08be2aec0fc8caf13a6001a007c9110242119c11040078ece229c04480b1089900164998927002e24a40768aa7064e26c455e804906de2cbc037893101521dd4667892b1922119c0058889031a329c00c8bb71592116c007839b1a0a109c11380050a7a00ac62b87a100aa1aec00d88e7068617340124005803203b44988927002e24a40c684671256003c0548427044e34141cd8aa7064e26c455e804906de2cbc037800b176e2b2422d80d1194e22243ba8ccf1922001c62b87a100aa1aec00d88e706861734002802584820c7200dcbb708ce008406882eb124e005c49489b11a2206dc05b8925141a034c53389d3114e32bc04481f9089a) (ReplayFast.packedGroup 6 0x410d893100d60634219830706ba02041918061002e028c16680df155e119c009839b012e24cc0148037007224ac011822f0bf61c9c4e8888900ba064c0e780348073000c06e892a806f000c1ae830708ce24bc37a802b01ba24aa015c01d122229d2014c003000224c41838017071e24cc04b806706ba10cc04083230146063400e801b08ce245448e834d053200a4393802b070a09b4028826680570c0c07483c9095100a64d580e707420c0c1c383a2802724c40c684670026276a011c0030002063410d8aaf08ce17ec0e8815b13a10086494851501b5007600183e91255006e00184670002086c0c6801b12660074498801708660e3c1ae808100d6098419184e700c2028c07986c3019a24b4250888909d2281426f81790ad6082c1968550803b008c499801b031a119c49580dd003a24b427483c9005624d400d8467125603740118681003a2674499892d09d20f2436b8237111a04d42f88889031a086c2c382b1086a105401b8933125a1b5c44482ed00ee064c010817306ca03bc0148ade806f05b424c402b873a0e6c24c89348053170c245401d925624d40858467003624cc011892b111203742f88291125e02b40c68029126a161c2168431003a24ec36d802b06c224ac2338237111a04c406e899d0be224cc444801b031a086c488868106ae0d3453589bb00ee064c05e80b902ba02d400a803901b2024c303402b805e1262014c46700360a44497892b046e22340988933004603742f88135159a0592012c7f30e6900860a880b90041008e3c2892a80431ffc057401b86220c4c00d89d11255007e4988ad505e21f440e187b3086a0c5a00dc4670f4500561b0821b0d8a200405a400d92520054358821b001a062403b80910b35005e498835d0289004e221893480030004495400f8072180a004c91101c100166678a0d08be063c044844d02a602ac6828184800724d4001800507221ec2002c9331256003c23380050012000c49383eb1262239c2868199126a24ac117810b0886077413b88890b9a097c1208a58801324d423381990012110c29740098012119c007830700420d6447a8213125d00160108009001e119c0018199126a24ac1178ca705ae333c5538017157a249c49489b1171e2d0c14e80050216110c193804906de27340058d1116f6014c3b180ff07d6010c21c845905e22cbc22d83bb002624c46488775039a057c02a8979014a006c498846712560fac2f88889104a1df446d898f059e172412387b8803713740508d050081004e1e78af705320f22007c00f0006066449a892b0216110c1178467035a083a007c00f12621dd46488003154e249c00b892913622af40248327176e0bec1b789cd15920024233892b033224d416b822f199e042c5a18443171e34445bd81b700a61d8c07f821100860eec31e81cd05e22cbc68280a112f2029457680bb00f207e435d8a851126283453380ab010a11340a9809f05d234843908a48801f003c004802106b20c1c0018199126a24ac11788330122119c22180171252249c219853113b6084448288fd118223141cb8737019223d415b80cf001a0bb402c86fd125e1f143df889d0dce1d1c1a785050a26170c12687ba801f002449a892b0042119c2218199029216c444483cf0532260a004c93308ce000c0cc8935125608bc085844303ba005c004800f124e004c497801b122224d422189290a86204400f401b8332006c18983110e6d006e0cc81b50b0d004e0018199126a24ac11788330122003c22180171252249c00989310132006c1e0891106720ccc414810c803724d40018443125600240cc800f124e004c21f89310ef2239c3fa8aa7064e005c49489b1157a01241b789cd00162d0c14e804d08b631041c184fb021608bc0ee8bb703ce006a009c935125608bc40280130013119c4998017001e249c001800911ba005c494892709b6242c49a80031256042c22180230042005c49489270a860d6441288dd09b605dc4958003126a08bc402828d004a24ac1178037126a100408584430242026c01d40259112071c2e682cb0e62018a011c9310a1a0ccc0cc822f0b8a18bc0ee86a509190026485878f125220442a1892f0e2e1fbc3f887f9104a220c4958935033208bc4198091004618ac18d8009008e13bc4b986e0804724bc38b892b03ca0892007c4670006003c5538327124e005c49489b1157a01241b789cd001624ac5c78b43053a0014029843908b62dec0218459077624cc40881870a8624d4495810b088608bc0ee801b125e007c48884270b6206ac09881350511007e38b87930b5214c4498401b9256061c49a82d7088608bc07f82f10216077468285431a2200dc4028ca7002624c464887f50eea1de401e80550032244439b8427062606ac2c340198eea158c0628c410e2e092462b892512a6114c0fc801a8027061c2218531061e035a007c00f08cd002635a8008801f242c0c3892b126a003c2198013126a000c495822f100a1004221818701fe0b5c4938017125205dc49988251216042c010835900c60a3417683eb111212d406488771426170c2ff84c10b96022c0b4804502b9004e49783070e2e27e4064802e801f061c117878f1266209449380171252150c49888db0fea263c1f58889096a0324455808f048a058a002c04902cd000e0018935001e)) (q (ReplayFast.packedGroup 5 0x21c14c8a9b0061003e0048933125a221c00986d700460234003818d08ce0d94013800f086a10cc20581730b861c42003c0130efe1df418a8023003624a4004892d12661b5c443818d08ce001c1b2838b0916170c20585871269001e3bf86d7110e00943cf892f0e0e001a007c5871269003649486b1125a221c3cb80a7004a055c497826b088a294c09d8b0b0da61a5c39f81a8801324cc0118013003a000c00d846706c2003c00c8009062a1de43bf877b091600a401983490dbe0ce4497800d0532222400882248013006c49489330046004c00e8009125e162400a86971466286200ac023001e24cc0098015126a023400d892908ce000c00b892b031a0cf4027802115ce00744998013001224bc2c48019002a24d400d800f08ce000c1b08023092a05b436d82ed001a2a041628889002204ea010c297005a04d43eb40118b861a044004009802a24d400e8023002624cc007808d003624a435884670006005c1b0892b031a0a340088497092a155448886110b0e10d4015839b02da0bb444485f1044a002450982e10956294c36a8021059d00ae23389350046004c499800f011a000c0c68015125600445734019802a24d401180131266003c0468467031a0b4c573802308ce000c1b0801505a6125407c8109003624a4075800f0a42005c358812b04d624bc47a89110aa60cf40a585f7005e24d200ac92b0006119c10d8308801f000c1b080010436119c49583090bf604d424a840506a20594015892f06e60ddc17580130eea00546488ca716f6006c55e8667068a2d0c05982bf00a62e3c47884390016116c011801d1252106c620838300aa1de4488855501ca2cbc5788933111204e4117818d126a34440c182d70216110c09f82ed045222cc37581e90906006441283c900da224438e8a1305c2149c26485c304c223b4155800f0591006624a8d0500a62b9c2c3802f08621f7c4a086f313ca032c00c402b8006086c233892b061217ec09a84951266008c00e818d0db600ac1098776802b24ac001821b08ce00541848404802b119c1e789350026000c000838f09ce02040c6821b155e10cc183846706c224ac4998023003a0ac441288db011a0b5c11785fb021604e415e888904a624ec00a86f104c200d44c68329013a19d2019c0130006119c18a8779091629ac17789ba8063096c12b81a7059d00a618a877911e9005e1b08016804f24cc4a284350321008e00180dd1255005e40b83010395004e00e80030002063410d8931060e10cc1c7835d010201ac00b84e70646018405182cd007e004c05a80330062009c49684df041603740328141028603dc07a40138006) (q (ReplayFast.packedGroup 4 0x45bd821b031a0d14005801d0026008c653893312562d0c05982bf001230fc4248007001a2e3c02980e50bf60c244788b2f026a04e421c8af1092a0e0c002800f08ce000c000821b1256003400d8929031a00740098023194e24cc0048007171e2dec55e8b43016623c407285fb026a04e43338345057e014c21c8b2f15e20c2424a8c3f001621241c180050305003e4978213002224d2002c053125a106c66786d7110e30fc3ba8b7b05da01dc0c98071000a1b5c2c482130e0e24d416286df13fa161a002c92f18ae247439a8a5f19220d9400f807d15da072449281d11166174c0e1878912f21e1c22c895303f232bc4e98005121a179413e86e8801b004c011801d003624a4004892d083624cc001821b08ce148400782b30ffe00541768077062601a4012837d069224bc14c85890019005600980231266023449a80119256000c0c6821b08ce17ec1848677026a0e5c573400f8006119c10d892b001e0c4c1888676801f24cc0098023011a119c007839b0ae6110c49a400f800e006c49485210046003c31a854f0106004c499808d001224b40018001031a086c23381c9002206c42c389348023119c0018001031a004c0118933011a00244968027000e006c4948521001e18d42a7808300fe1ac436b888704360e3c0e2843502e6) (ReplayFast.packedGroup 0 0x467003624a455e86670006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008000000000600000000000000800100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008000000000600000000000000800100840000008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008000000000600000000000000800100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 115, 173, 174, 215, 230, 235] 0x840008000000000600000000000000800100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
