import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c69893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe45c124e)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcad8e240)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba15422815) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe619c31823) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf15db256)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c43786d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd8daa248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xba16c2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x109e0c264)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x103e003fe)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda19422825) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc357f2fc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1a224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf95eb25a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21d42a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b724c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea35462895)) (.fork (leaf 0x10815d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xced96242)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x101dfc260)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f636c6985b)) (.fork (leaf 0xea19431845) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf55e3258)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d893) (leaf 0x153876))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c23646a859)) (.fork (leaf 0xd619431843) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb6d66234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623445883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeddd43a6)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd55a3344)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c27847)) (.fork (leaf 0x1722844c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x106e06262)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc758723e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1341680d)) (.fork (leaf 0x16625449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfc5f125c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12781e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11161b268)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1742a84d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe65c5250)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac2582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x121892)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xffdf83ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xea1a432863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbdd742e6)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12c8a8)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12589a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ae0e264)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe619c32863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb4d62234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x19226444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04262)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11f80e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfb5ef25c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e638c59873)) (.fork (leaf 0xea1942a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe05b924c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xbe16c2b84f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1298a2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21b435865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x102dfe3fa)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1a432825) (leaf 0x126645274))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e80c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf75e725a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc32835) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b324a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10d613424)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b23544c859)) (.fork (leaf 0xe619431823) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb8d6a236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x1962ac45883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12b826)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x124818)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e2744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1328b4)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12f82e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe35bf24e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1622bc568ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13583a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba35469855)) (.fork (leaf 0x1ba1742d81d) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x146685286))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1b43582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcbd9031e)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2744c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xff5f73ec)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63746d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbcd722e2)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd9dac248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10a60d264)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x11a804)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a473869)) (.fork (leaf 0x1da1b435865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x123816)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4581300)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12222408809)) (.fork (leaf 0x16224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12e8ac)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb824c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc6d8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611421803) (leaf 0x122814)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1b434865) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x15e27c4888f) (leaf 0x149862))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12d82a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ce12422)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23646a899)) (.fork (leaf 0x1c61ac32863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb7d68236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee5d53a8)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3345686d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd5da4346)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x107607262)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc7d8830e)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe2dbe24e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x111e1c268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544a855)) (.fork (leaf 0x1ba1742a84d) (leaf 0x115623444))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021f42e83d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c718c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcdd94242)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2744a815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x130830)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xd219431825) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11d88a)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x133836)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xce19431823) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb5d64234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x11e23445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xed5d33a4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c64869)) (.fork (leaf 0xda1942682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2342)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xda19426845)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x106605262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc658523e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfbdf025c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba24c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe17c2d84f) (leaf 0x118629450))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe9dcc252)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21b43582d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1035ff3fc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1b432845) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc2d7e23c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf85e925a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10de14426)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xd619c31843) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4f01e)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf05d9256)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd7da8248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde1ac2784b)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10960b264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a432849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe3dc024e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11361f26a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235469895)) (.fork (leaf 0xfa1742d81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x128820)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x202384688a1)) (.fork (leaf 0x1d21a432829) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10613f) (leaf 0xcb58f240)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xff5f725e)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbc5712e0)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5b036)) (.fork (leaf 0x19a2b44688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf1ddc256)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021c428831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd95ab248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x109e0c416)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021842e859) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd2d9e33a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc3d802fe)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x14224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12e82c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdf5b736c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xc217c2d857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc73877)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce38c63867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xcf597242)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b634c4d85b)) (.fork (leaf 0xca18c22825) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2444788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf5de4258)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10ce12266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 59] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235464859)) (.fork (leaf 0xd619431823) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11b806)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f470881)) (.fork (leaf 0x13623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d5254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x140850))) (.fork (.fork (leaf 0x107145) (leaf 0xd5da4246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c27847)) (.fork (leaf 0x1b22844c889) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x106e0640a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10813d) (leaf 0xc758730c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe25bd24e)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11161b434)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3646a895)) (.fork (leaf 0xba1542681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba354668c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe65c5388)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1005f93f0)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219431845) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdb5af24a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0xce19431843) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5563234)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1b43284d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x105e04406)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11f88e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19222424809)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e634c59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b9370)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe95cb252)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21b43584d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff260)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219422825) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e88c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf7de825a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdd5b3364)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10de14266)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0xe61ac33863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12b8a6)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124898)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x108e0a264)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21c434865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee15c1b817)) (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f8ae)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2844f897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1358ba)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa34c62895)) (.fork (leaf 0xc21742a84d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x121812)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xffdf825e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1c61cc35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbd5732e4)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c828)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc31833) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12581a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd619c32863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb4561234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x123896)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722644b889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x105603262)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc4d82302)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfadee25c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xc217c2b84f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x122894)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f636c6585b)) (.fork (leaf 0xda1a432845) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x15e27c4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12d8aa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10d613266)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23646a859)) (.fork (leaf 0xe619431843) (leaf 0x11e635270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb8569236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x19623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeedd63aa)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd65a5348)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba16c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10760740c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746689d)) (.fork (leaf 0xd219c32829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a2540e815)) (.fork (leaf 0x1a62cc49883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe2dbe37a)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c578a7)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c668cb)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe75c7250)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1308b0)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xda19431845) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbf57723a)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x102151) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xde1ac33863)) (.fork (leaf 0x17627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1338b6)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23646a899)) (.fork (leaf 0xe61ac32863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb6565234)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd55a3246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x106605408)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc6d8623e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110e1a432)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 24 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18628c41803) (leaf 0x1458da))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea5cd252)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c336)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x103e00260)) (leaf 0x19a32462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1b432825) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf8dea25a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x142854))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdedb624c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10e615266)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xd619c31823) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5602c)) (.fork (leaf 0x15a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf0dda256)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c4688b1)) (.fork (leaf 0x108a0f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd85a9248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10960b414)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc037e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2026a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3a185cd8308f23612183cdc909d6372a181c1a109a90c066ec81cd1bb504b609681330d0d0bfe37886ef03510bd6488864d0e150b5e3fe82d685cf1d0c504874885c71d5c2de85ea85bf270c1f242cd90ce0b3216bc7fb035105e60bc894085ab22d44a6842f09190b4e35189f90d490b4643c886707cd0b3e49f868913f21a1a165c94f03420b2a166c87110f2252c1ae83e4832306440d842998eae0a6213dc27b12950b2e26c84d085931dd43a142c792861b9c488870a858b1ffc0d442bf92920adc4d98324856f0ca44a442ad8dce253a07ac0f512990a96266894e8533219c2e585ea852f0b7c16c81a6852b250408184b503ed0a1e17382868527240c4774291878a0f040d5428f82e62502146c887111206a2144c82505110a2e1b98375034d09ee13d881b051320a40d8428785c6069a142c9410d5a27dc353428389f21322140c4c904ff0dc41b781a684fb10d44a6427b9296205c0c8881a84f30d7c1ad81a684ef0d941b181a684eb0cbc19a81aa84bf37ec70541fd83fa312a12ec1fd1891096e0fe8c4684b307f4622425783fa310a0e8c1d116a509560e88b5084a707445a7425183a22d32127c1d1169507860f08b44849b07845a1424b83c22d02124c1e1167d091e0f08b3c83c7078c591424583c62c82121c1e3163d09060f18b1c847f078c58d423d80162c4a11dc215158508e610a8ac0846f085455f4235842a2af2119c0ef153907e60fc8a8c846307e454541fb83f629fa10cc1fb14f90796537821903ca2982117c21914b908b6156894c84570fdc1f2422986d6069a113c6430d5508964a484b305860c82111c6af0c7a1a3a10fcc5f18c2085e162894883fb30fc0008c4083ef05bc4a041f3928e0c3c028831683db2a5454b808d8b1a02344a5409b8b42026c4a141e3962e06ec58c41e196722cec082c64f12820414328894283bf2c944c38b2683a32d1c0e38b4881f72c14581898315b9002e0058af11601002e10f80fb042a2b140f78ab703fa2a8c0fc8a9303c2077c0f181ed03e607440058e091c0e288a005c00b146107460e88a3e83e707cc52441ed83da295a0f1c1e314cd077e0ef8a7683c307dc54240fb842a07bc07781f903f62b6456d8ac915862acc55a8aa7153e2a3453f821703ca078452f8a6114b6293c07d8a4c842f29bc10b8a6a843f08540f780ef15da2bbc56e821b15aa2b0c55a8a9d152a25dc54b421b95ba2b1c4c08ac88433086452581b3149908660f08a4e842f180c49e4215957206f455d41ef81de07f455040ef842a085c0f781e503c229c45398a6b14be298452d8a4f01de293210bc1fb150108560fc8a8e83fb07f40fd81f7150507f60fc8a9083f729e40018a7a83f32a1c0da8a8883ef077c0f78a7483bf078c0ef8a6483c707b40f18a5483db07cc0f68a4683e707cc0fb8e071c0a28820fbc00b145d07ce0e88a3c83df077c0f28a6283bf078c0ef8a5283c707b40f18a4483db07b40f78e051c06287a0f7c00b145907b60e88a3a83cb077c0f08a5083bf078c0ef8a4283c7078c0f28e031c0228720f2c00b1455078e0e88a3883c3077c52081e103c637fc6fe8a1883c7002c51341e183a228d20efc1df03c238046ff8a1a83c3002c51441df946e074649c8a32801724d451240098012275c00541cf8012275400541cd8012274c00541cb8012274400541c9801227240054007801226a40054005800a25ac00341c7800a25a400341bd800a259c0034003800a259400340018002258c00141bb8002258400141b58002257c00141b38002257400141b1927624dc4ab41ab927224d44aa41a9926e24ec4a941a7926a24e44a841a5917a002a0cdc7b9000d065e3db8006832b1ed400341918f66001a0bbc7b1000d05b63d7800682d71eac00341618f52001a0afc791000505263c58002828f1e1400541458cca001a0a1c663000d050633080068277197c00341398cb6001a09bc659000d04ce32a8006825b194c003412b8c66000a094c631000504962d78006823f16ac003411d8b52001a08dc5a7000d04662d28006822f168c00341158aea000a089c573000504462b88002821f15b4003410d8ad2001a085c563000d04262af8006820f14dc00140fb8a5e000a077c52d0005037e003852b0009037600385290009036e00385270009036600385250009035600385230009033e00385210009031e001851f00010306001851b000102fe0018519000102f60018515000102ee2868008816f130c00440b385ae0012057c2d5000902b6168800481570b3c00240a9859a0012053c2cb00090296163800481470a6400040a1852e000204fc295000102761498000812b0a44000409385160022048c11d0009023e08d800480ff045c002407b8222001203ac10f000901ce086800480e30364000406f815e0012036c0ad000901ae055800480d302a40024067814e0012032c0a30009018e050800480af01d4000405580e60002029c071000901460378004806301b4002402f80d20012016c067000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x162c2f7451d8d960a2228dc941026a03f40fb416b8a9605aa28cc92d07c5145e5c686b7171d145621981a68a23250435782268267250414281330d6606c2266c4cd14d907ee0fd8af8825704ac6e7450d825637320f6c1ed15310b1e1638aa88a17049c09782288a131f2c4a3450783b226240ee450581e202440ed44fb99660cdc65a44f397c61c845f244ef9a1220ac68544e1928e0c3c054831089bf1b0c0cc81b1000a06aa26dcc25042a308a267cbf117e62f8c5f28bd7134a2f3a25dc83112b51056385894287e30f8c4bf83ec86270c4c4a343e98eea1cfa1e1c5d70e7d0efe3a98740868f12ec4a4432792960a444a5835107ee0e52122c35107d108f64a682ab09d2119211cc4ff03fd08ce1f8841507d9086e25c8123092d08564a287791279066e0cd894e83df2504326830683c70c9c4a441e1836614ea0efc7ef0fd606a20e8c3c3077e2562077ccb3068e32d2005c1df048a07440f081f9166e078c11c8233001603bc0f7821516262c5410d823d15922c142f08a96847b2a7455a823d15922c1455385f7127908f65618aaf15822b5c5748af115f908ce1198ad1047a03ec5724239847a03ec11c8ae915fe002c58a424582622d820efcb7716ea09145b181df16c909160fc8b33049a095411bc13116bd07e6122823703f62bfc0fc823915d508de58881fb15e22be20fdc1f915ce2b9410d81e5159907e60f2823315a5079611b84cf09b607e40fd84cd03c9136e0f68a9a899f0b1c55544cd9292133449e8a6b0ab229a2266c94114d6018453440079862001c61944c398da001463744c1929231ec1788c7c86af34f41ab8d3e88fb25346cf84a51b4104ae4a6812b1b9611f46e4412b8256253a257cdeb039e37b211dcdf3001237d211cc23315ae08ec16381ef156508ce11c84af03da08ca257c2c7155d04c65aa813116aa251433a8b56826324fc0988b5683ff07fc4a142c7954a026c553417396062c143158625036105be4a1864d0ee20b1a039c94102de01cc0b944ab837a06aa24dc94710ce251c2a587bd0f9110b615d82eb0535100620083f7085a17ba23dcd8308f6361224cc5fb0bdd12264a5848914262072244c815129504ce4a0830702661a9a03ac94300ea025c0d544879a12342c1d28837129512160cc814a88ff253c4768a1311e908a61b38228841308244a1447d89b6253223cc4cf129d11de3ba860a814f0ec405383b688eb1a2c49f446f8cea251208cc93d0c1e0464233c61903610c5e0ce819f034d01fe4a3831703e625342368465015e01fc0d5445f8eb609a449f445b8952049c2464459841a03b40ee4457833e01da22ac94d094610c4232444788ea11dc0d5443d888a110c0d3440f8fae1f840d84119927a183c08c860a881309d418843a9902e252a1c9c4d7085e135203ac1ff040a01d41b0c20f03550d2e419883903610c960eb897503b50c1e35189408607124c4de848c85ab13e4181427d84fa1232168c6c90d9a256a167c07303550b1640082c4859b251433886ef0e8105863de81a882bf37442818dd2807325143ab8038825737246e58307120a252a088c4b3081d01464a287730dce1d1201dc7570e8100e64a2866b0b7a1dd4173403789d20e3201ac8a1114e256a015c037127e00e44a3803500a200ec00180290056009401381b3081224f41d4894f05aa0e4c1b08949056e0afc19288bb042e044409c866b128904464a382d1127e253c1c982cd087a0b54167834b0362065409581110c9a250c0d0815f128e0b444a787970f921ef41b483e282bf06a42c0894b09ba111c44f84fb06aa133a088c111128e05843cb815f0f9104460d481110b72101a1b0c94100560094204805106c1111e4a7844709f2134221ec6170b0e17b44a585bf06fd10b62c3894a88230c944a443a98056102420880350076009c49e8039128e00dc49f83a90eea25121d4c2d1085a27b41d489450cd60b9a216c16b12890d3e440834e88472e4c5d4442197c6084c5f244178c3618741a6441192821024028802b004a0d82207c2c30659102620c8948880f25143358748880b10ec259848a879b207c4a5412b8c9204ac1e68160825322ec1d74111822204a40d443e1885e0b2a1a4c42906910f5e4a1877b0b321bb417a43cd91760ebc4a643c789be076a1e0c47f12b10d3e3c0834e873b1f4c1ce43af8916272c24743ad9b66072c6da43a98eae25121d3c7a711290e9668483c71a150e8e6c18d85115a22bc0d8439d8c3a22121c9c75712890e3e0d8879d103d0e164788a0911ed0dfe1f389c107c5026e04d893c86f7336c67843799a9207246a543599baa0d621b9c36907c50d9638a8942827710bc265412d827604b444d4363928a172c496874486c3252425c832482c305840ca889a86030c046ef43598602377218fc31f12950d5e2108948869f249c498434d9216241c4ad432988520ca21a5c77512890d2626b84d28337134c4cf84c8832b251c0ca819b0f8d05ae3ab85bd0bd905864a3816102d61f1a157c2af129904e649f868b02721a2209dc13b127d0d1644b8a17113506460928191036104b6096893e85eb0bd44a143418b7215e209dc14302761a1a166c2cd05c62512199c4dd032f06842674191928e06440cb87c6866313742674329929e13dc165431f872226bc1c94191824a0642147c9410972)) (q (ReplayFast.packedGroup 6 0x197e0bd817f03551976044838c8cb7251c15584ad061d0d3e04c807d069d13ae275894c8cb309a4028465784fa12844a6403f807e04f401946558b9e14ca329c2f705f2069a328c65110c610344a5465190d2251a116c22d0f42251a327cd171a320e9467e8cdf19d1192e4a5885f075119264a2866b0ea614f2323c9450cf2177c121463f89420b74248463b9aca35d212ccd591a6a096231ccd0f1a4117166728cfe8b67339467c45b19972333a2d7c007194516b66478ca28983323c654425784ae13022d5cbe917fd16a65f48c048b4f093c5e945a5977a2f4a2d1cbbd17b1091e1238ba8826304c45c245a196d22e1226fc13116fd136e5b48b7e899b130c2d98d22898709242d88d10849309242d78cfa849309242d68ce6849308c42d58cd08463087c26d8cba843f001c2618ca4800f087c1188249000e315210fc21f192108c625f82310b52305a25fc4af0b4e3002257c3bf0b4a2faa1dfc24f0b462f52127c24f0b422efa127c247099a2eaa123c23f049e2e5211fc131048e2e02098c23f02622daa1cec945024604fc1df893e839321b40e4839c88fb1af40c984de875b251433c87750ba61cfa1a0c7fd0afe06d4370859b06810ace25f82b283cb07942e2421983ca2bd410c84af161508fe0f2823f08fa2bda095c3ad025516e61d685b88b6b16d42dc46379b02364231acd7f1b2118ce6c08d8e8c6335fc6c7462f9abe35c2316cd5f1add1896696825c8c47341c68e46159a0a3472309cd071a3518466828d1a8c1f336c679460d99ba33c2305ccaf1989180e6588cc48bff32c466345f984a6326a0fecc0b03f917de60681fc8bcb2f845fa45e397be2fd22f0cbe117ed176e5da8bc88017002c5d045cd80162e7a2e2caf5047d07962e281e5159d17165658ae28477378c11d42559bc208ea126cde31bcd08de6f08de683f307e45c4422f83f22e1a005c1f900162e2a0fdc22f16d907e62e2823704aa09340fd81f9166917161178b728b7708bc5b7423b9bca08ea180cdd7060104ae6e3812a8b733714095450d9b8614322dbcdc10a190eb66ce83ac8b6b366c1d644359b3210d21bccd9708690b1e6ca82c684bb34ec12e425b9a72096a1abcd3706f20d5c6a1437986f2353a2d9cd0d0b6333dc2d7cce30b5b33342d5ccb709b73284261c21f1919094e62d825284a33164128424b98ae092a260cc530491087e00384c10986314410f8c628987130c63844c1898231fa0fecc1f03f9090660d8240846b306411a4257982a08c2003c5a904ae001c60984db184d001e0038c348b532ff42d3cbe70b4b2f442d1cbbb0b432e9c266cb91049f2df4123c13116cd08fe5848218826312bc098824f048e2ca4583823e826304c45ac44af95e611f65658ade83db296c0f6425f94b207b211dc25f047612bc6f8423b847637e212fc25f08fa12bc6f7447d847637da1d6c3ad1b6211f46d343ad875a36ea21ac4351b5e11f46d24435875a36e2163c2c71b5a11f46d142c7875a36da12ec25d06ae351a12ec3791aa5096e12d83571a89096e1bc8d5084b309641ab8d4084b30de46a6425384a6096410f8c6a84b3130c63c42538982321a128c25104a6087c6344253898631da128c4c11909092e1258251043e319a128c4c318e9092e2608c8284930924125821f18c9092e2618c728493130464041fd83fa092426d8c2e8493001c61e424184ba090426d8c2c8483001c61d423584b608d426d8c2a846b001c61c423184b208c426d8c288463001c61b422f845e094c0fd8b2f049508be0988b5c84330864128824904822caa10cc13116b507b611a82c703da08c410c822f09990a0621a894c837736a41a38daa81fb253c27a828081c306ec09a80fd01c112ee6848d0b090e12ea03bc1b500fa01da2c7c9450eea0f0a216c0010859115e4a2892d07850d3e0da8456801300241a74513836a0d02111c223127d11a6582861f1605107625b8009083a144a0a8c5ed13c617ca057c94d015202bc234414f927e053c4c2815085cf0b9c4a240b1837a02c22c6c6ad12811346268894e899313244a744d389a6253a2bec713128515e638689428aef1aac4a045758d2224fa1c6c38d1295143e0008794839b073448f41cf839e143a2b9c745128915c63a089448adf20644a5429b80020a6a2b6c81b129515ae0e4888488cb11944a64569837603821c5c38b12950e461c8894a872b0e544a54425839210922b3c1c70ccd0c3e1878946806706cc019417582ea2502186c30d128d11b6236894c88c7118c4a6456588d22532235c46b129913160e584c482e305c44a0415582aa24fa0a5c14b127d158e0a8893e82a7054c49f42038406250a102c205128508061008942840f081c4a143238646252218ac315128d0c4618889468ac31f1c4a3455f8d1224fa2aec7c9128d156e0e7892e86570cac4a44553864225222a8c8f1129d152600489308a7f23b44a7453d8e8e251229dc8f7129d14e6479894e8a6f23bc4a744cb8996253a29ac611127914ce0da85788a63185449e452f8c1624f2296c749128914ae307893c8a531d0c4a242438e7e2512026c0090a25012e026804b128e154449f41fb848607ec5868b03160a187c49e41fb95e207ea293c9450e8227f43a24525928a1d5c166414d829a24fa291c2eb05e6069a290c94f12221b9c23f451f8eaa) (q (ReplayFast.packedGroup 6 0x149a0ddc94d03761d9a357c5bd0a59097e0dd879f04be330c66b8cbd0d5d1c3e0dd870e8c4b1e7c312425984be1e7c12c42c783760b1a1abc79f06ad16ee07a85ba84af1cb412b400781ea1cb40f680071951092e396824a895f03d40f684af1809094639682508bf31cb42fc422f81ea08ba0fdc0f503f504c60f680f5026107e607a81f8843f03d439681ed043d16be0f680f50e5a16ba2d3c0f503da169a1dfc0f503da0efa124c1ed0e5a03d4124423183da03d43968231199d137e0f680f509bd12fe07a81ed097d1f8e0f680f5095e2ffa123c0f503da091a11fc0f503da08fa07dc0f503da03ea127c0f503da093c5ec45db8016176a2dac1bb0b6904ae0dd812a8b7306ec2dc4435837610d21bcc1bb06f118be12f862e8c5b097c316425b8f3e096a12ec79f1a5e09723f0c25f1ab50abe12f8d5c845b08b4157894a820304042b44031829a00c40a943e987d225123eec94b03521f343cd83a88fb310845f847d7927a03642aa81188fa310641f147cf8ade282c2b647cd8fe61fd40d447cb879202ac0d547c982e226540bc47c7927e01241328660863f252c1a88291063d1f0e25c813d09150f465f1822117c90f261e483d112b11f064a5808909d20e2a280c50109fe1b9c4a1424587f609120cbc94f09f2065a3ddc943122219342be47b9960a187c58147b7958e17045644219929633841d282188e7f2514373894500a21dcc4fd873e8abf1d8c2af47b583da03d411f8423048e145c5bd47b3891a273c2474389845a0e2404683a88117022404583a88f63020c10781dc8ebf13a43af47af993e25246608cc30f5b13ec65387ab9912324a3d4c25f0f3e358c4a68c9f129232546538cc319ae33b46808d171a52096c6ae8d6b0d2a359c6ad83571a4a344c67e8ce919a61e8665e8cbf09f632242d64695837635f43b286370b720de42e6c3010b6e0d643cc45798af227fc20a42df85ca0ffc16f83e6801703d42e687a116f21cbc34a800a8f4308bc005472f83062d8a12fcd550502355a07acb2501ea2c9a0f6c72f03da153412f472f927e1cbc0f6854f04bd1cbe4a3825f009e07b2396c72d0e5e252a3cfcd33081a34c23cccde904751a560fd81f88ba317442cc85328bab17542ab86948f2f145c5b24795927e00f4251805b81e60532015c05b005600ca1a4c94f09ea0d220f0c5d50aae07823c9c05d088d1e463cb87a30a1d05b60b6889c8f1f0fec1f7478d807a00ca3c5c6190a8e1c1c4f085ec8f13186c30e895a8f0f252c116858b07511e164f183cc8f0702342c5831e80b300ac02c80328f03166428944a5894a2532284c2a3057905de28481770ab90af615e829a881b1e0443c840d128d1e0643a894a8eff010401942d385a625020b6c16d11291df6251848c8ef30bb43b7c41907e11c5604781aa8d5f334c6778d010e2915d62cf871689ef0cf40d544d589ee1352111c93f0d5e18f411189dd0ae91dae35781b08ecf35f431b870f0ecb362c6c6830b1ae635da3b0c7990a1d1d7e0448738831f2e340c78b8e8eb72f8c3938be48e93145c5bd84da843333a40f2ccfd1a2503ee0f280fb04311d1e65e87459926329a363cb8d0d8e2e3a0c1cb8d03062e3a1eacd0907aa342a0a1c9410c8622740a185768e87359c6bb42b1929608b449a82b08e8308dc12a4109928207bc32681088e7b2e343618b8e8e772ee45e041419282250c320857d028215da39cc0f303a91cde26c84d48e532f8c3948be4869734241a58d0a8e6b047408b856c8e6703cc2354731971a1af45c7472f989a0abc627472d989a08b46274109821215da38ac6230c9e1894694862d04b61c5238fc7190e3d13160c684c48e5711bc49f471f8e3e256a392cd011a2d1c8e25984948e43017c33a471d87f60f9238ac6311aba1c3c389cd6b0e2335ec6c5470f8b6a0de418085b7046e0d6412a470d8e3a06c2385cbc117ad150e2a181a88e1315fc29941459286190438d857c826f051409b857c8b1314c44f4852a871f252c13d82890b120e3a383c5470c3217c2382c4a30605165649e86170b2a14d2381c4dd09951c06251821a8df721c42a586f98b161d8c2f546f78972122a368c7570da113b6276894c88030ffc30b84008deb1d4c20346f3899213e44a146eb816a02e40d34205928e12a4024830e8407080c4c582048dc306a435181e08a0313d4280853e8dbf1d4c368c66b0e951b361a3848e89d7135c27546c985021a7235ac94f09f2066a358c67b04851ab64a784f9066512662c084990a251aae12189fb0ae51aa60d781ad0ca51a9e2a081e088bf117c2b946a59286083407c82068d4719e433b81a88d3b198c4a0869b8cf6123234cc127034d1a5e339867103511a562a181e0869f0dac05a834e862b0c444d683148d23250c107809704051a3e2c386170bdd1a36091893f0ea611bc296468b8942198a0c5c4f90a0614fa0c2c18503160a42344c123127e11bc01d4687842a15ca104c93f02fe011c0a742079286081c4bd820889d713ac29b403f85ca02e401f4663891a265424a451588621452042c94b0cc6197c042831e8cfb1db43a782e68ceb00f405c812100650d261a4894e8cdf253c26e81af08f10cce199894e8cd306e40db81a68ccf251c020865a8ccb0a8c14d466382f605fc148426f84de15ca330c93f095a03cc0a5898d0299) (ReplayFast.packedGroup 6 0x252c42f83cc90671d5c29445d58f7e1752396c4a9091d1a9e44d8a0d11390a2e09a813d05150ff6097812705150fce1f983fc838f0f3c41981c6805b24fc021802d029517262e486a6898725143aa8526872b251436d852686af08d45f68c0280d70e34035839483db252c2c588ec81eb18bc1ab80f50e5a07b42618d26846b18bc11a42538c5e094a12bc62f04ad090631782408bef18bc2fb41fd8c5e07f210fc62f043d16be31785ae846318bc11848ed9296240c1d448e98b7e219c42d41c7838e06aa15ac2b5053506ee26681bb1ac6359a473c9450cee163a472c4a3092111ce081847283d307d40f4850691c321c42a585ea91bb253c48187e70aa1236e176871389720eba306cc93195a23642ff8cd70c1a33b43088d010ab2345c31888730e261c3a46cccad0f5d0a4e4a787ed0525235e4a7892d0fee14fa3cccce91a06188c2ac86310b6a0c043cc83590b6e0de46c58d7b107a21cc68b864f09de33d239dcbf1099e13cc39d48d589d2075245fc557117d1b2e5c686cb171d233e2108bec8deb19ac467869c8c931b3c4a287710c9227cc37a48d38ef6193438b463b9b12358c31d481f82ee1aca27bcd831b0a22bc40f443b996632d407784f6880b10ec4c884048b1b16342bb8061068e154a3a7c74f0eb2256a328c65110be081213dc27b129520de00281b08dbf24b436d86de84f720dc13d4703928a1b9c38148298aae20a2467c4a9127d231e108820b12b1189e659840f196917c62f889d90d1d18863108627074518be6088269181d07e631781f9118a2e0a0fcc1f9173523165c68b8f16f626645bc48c199960db4664481f9b06207c6c248bf8b8e1a9a45ec69b128922ee3bd893c887f0d1c245409383aa024c0eb4101833a10fc08047239336074a0aac93f009609940aa4703928a1dc433d82428b9f253c13b8702887710ec39143e187c2253a036c5cf0ba606a2033c5810a65018e033806d00c602c245ac94707ee0aac0f9484186a2106442048a996ca168449f8b971732060c5bc84da90830b6c4204549922e1522287c79b03be143a453c5bd0e9522666898d1509de33d42d9406180c224f21fec3fd12b121061fb83ec905325043bd81ee8be3161c30b85f0831b076c4bc81dc830f061c0c682908fc32f8c10e8be48faf1dcc12145e5929e136426845e18bca17845f18be517b62f3c4d28bcc8ed3217c3f6885a823f17b408f85ea8c5b004400b8229057610641d842af996632d427d87df128d097612e82ae849709743164235846a092a117c22f173518be0fc8b9c855f0abc31744cd855e35b212cc3571a1e349a129c2590e5a07b407a84cc84a30944396825319391bce1288c988d83094464b435786ae1f8212dcd2b04b51afe1d2894b06961b0435f84ba8b83170449e426984d21da449f45d98bb224f215fc2bf10510c864a4889d113222ec10b83208d5f148c0d38515108119764a584e90cb919b64a287750d5d175633685d48dbb03543eb467d8dea2512332c6db129e1b7436786f2885719f44a242c188560b04332468b85ca1a2a40fc483103d10b62188353054610b23e7c7cf12951f263e489408d571aac4a24315862a251a2d0c5bb0b4115e62bc89429147243c29d488b920614e2442c94f087a132a441c1d301e624fa43cc5cb0ee21b9c3684877850e21d6250848c90e734a412d486d8a961534187462582da06c2289c5810a2510e621b8439034d1566312862c80cb08fc123842303062de2030c0610ab22502031c06300ca0762434cd130ed71f84692835685a32e341688b8e8407080c4a1406d80d601bc0ec406780ce01b40ec46b38d661daa28ecb8d171e1b1c28e48658f7224f231cc63904b105863df816090c7358c6b344d1929e132c4e284d090b3251412189ef0a790bc6178894880d3075403481da90ab250c5e684f310972f5c5f6455f927e152c2af484986f21c4e15787129087362c1bc417f808605fc0ab4361841a0d822eec945125a06a417f85dd0485133e5f984cf179a2f5a208c35509f20e4a0f1c94903c626c4208484185760d4c332483f8ec611ea3adc75b0e5206c223dc8670a9617b2164c2c912890f066c18d8508f60f02188c947062626ac18847fd851a1ff240fc481035622b440f483d855e35aa41bc5870361209e044808d0c95177e4a285df104d1ade35b8284876b0edc4d883b4859f054c01882ce8077251434b803a904f02fc05e8827128920d63b98414905f227c4fb889890571d542c585ea904324fc25488209053104415b8347042e2252413c7530d2e15c2412c003079e06aa410c049029910264a382dd0811207e00181b080ff251c4a682ab00fd2076073881b84ca075240cc9470816081240bc46f092109b613681d4902b19ac16446498c922512403c5d712790a662a582988ffb243c47c46498ee219223fcc9110a7d0666438840d12960d441f64193971a2e3c0c981990355119e30b84668fe30aac4a647eb928e0aac250830e8dbf1dd436f413b929e135c09d406180c225223f2c94f0fd611143f2843c8fd7253c26e84d109a606b413b47e584ee19ba3cfcaf101f5135626c84d48e3b09e438e438b92961e7c1c547c1929602243e084e90f3f26fc1c642c98bae0b220e3c1c703611e1e436887712b51e164a589030f0d15be4a587850add1d9e4a285cb125a)))) (q (q (ReplayFast.packedGroup 6 0x20f46b38d7b1aee362c6c38379058e1d021acc37906b115e64a189190b3e1dec326857883cb079412d456382a625b42b148a9915224e24a8ccbf12a126ee2de8773134126e616d876e936f26dc5f648ef87fe0c6215ec4ff0586106415e82e911dd14364208cde86b304ac16383010a1a09341ac823a8faf01b43eb49b789e62f3a4d7c9af04ad12ae6c18d850746120c24084aa92d321cc3b5825d099a18c44b448cf919e250a1e1c773078526ce2668d7a936316f449e45eb861e013c2f549af8fb616aa4d6cc8b128e252464f84fb12b9042e08585ea93572d9449f894116f6060c4c949a9994e26724d3c5d90485269646a842117d90f4e6848d0b07970f2c1e989589347301c12049a18d9e1d542b9490981e624224cfcb9712711d6e39e875a91df08a447742bd858608a415e88ee8ba311f45c745838b0617424ceccbd12a126661b081ab0106074a4c9c4db084525ee0d681af034d1b4e360823502bd174636985d08d87358c3d7841319da33d468086230ab235cc36187a912a2342468583d512f620e427b498f9336080244cc8991b0926164398d13131d07660eb898503b1080e2118bc2814f080c0538360931f1dac0dd47db88461692157ccb3196a0abc3ed895a931723545f6842307a2064a0e3cd091a160f540e3490d921a16c20e3c839038d262665e895119d10cf6659833d1969261e361895093070874002875a93032e345c78193037a040246acbc311a925fe020814c92fb08d45e18c0311ab2f3442a8bd711a925ee67a8cef12e125e6601823492ef251c0238335062525ce56e893d15e21ee42d349719a02188c327855912df21cc4b5c631107a25a66bd8d8b06f216e24b3cd010ed6188c327887304ba06ea4b2c94f082e1e2447d853a85370aec14d459d8b3a2542312c94d09b203cc256843908c912fe25f82568287050c31249638c6220f4388c7110c5d2266240848303551ede6758cfd11321edc689473784fe1cda4b0c77507d2280429445af8b5e08c42d8895f89f63222499c9331299100e20181ce92bb16b42d847b5928e0ffc18747a38f6a25323c0c94f06ba23c23a3c7a50e8d1d8635280748ad3241c29d40eb81d615a22a2c5450c3205422aac7a30ec111b6236894c826714444a081b10aaa04ca3a3c8ad112d0a0e1b482828dcb119c0a840678dca019a353c643115e1a9a2f7cb790f022502085c10b0bdd167664f8949128e322c27d874682c701043bf81630ac5019e2ce806692af09a4296478189be1e02412c5bd127910d621a85b8818b16042cd8654818703140614741825614343a047a187aa06ac1e7cd09079e342a3c0c4230f2e0192361cc9f1292325465387a08187030c0a646bd9a12342c1ea8825069503de2c0878081c703dc07141018d7a1b0c0d840e781ce040210ecbe3043a2f9236ec4670dba1554298c9e90a6125560de81b08f6b03cc3da4935924e24d42f747d186da1fb43e849538b5e16c2460c8a51156256a3ecc8ad03611ede1d28cde8e830c041ac87408c7735cc6bb863a8b6f16dc1ac47b589da1192306c3690ef1057e460815f0c191e660af87988377057c0dd40658fb21edc03240f591821f643db80f484a723043db87d904a51a560af869484bf23040af825e8f53057c46087a88e1f1f643db87b48c5f057c38745b1918216c2003c7d90f6e18bc00344af8f6e1f64257460f9182183a1bdc8c106f504c63db8130843f1edc3ec821e8b5f1edc3ec85ae8b4f1edc3ec85a6877f1edc3ec83be849323043ec87b70c5e092226fc7b709bd12fe3db87d9097d1f8e3db87d90fc5091e3db87d9048d03ee3db80fa88471f64211424f8fb21edc12745db8fb2176a005c7d900162ed45e5430182be0c021acc15f06b125464608cd292771f645d849398fb22eb2209c8c119ad0fce1f9895908260fb20bec26102fa054a2a7c8710a9e17aa49bc94f09a6268c265470d8e361c3249ac40d061d03a60748568926703cc26c84648b9b03dc2b44205928e0ffc10242318fb223043db8c9f046116e60af85b90b9924c62108bcc925f253c0cd81ad04fd23565f78bb90b49222e3ec87b709be108c39782468b5316a411a40b381d62352048c0b3012206aa275c2750629107e20f804c81c7038c2b4430d928e12b418644cf929e1fb444541d181e623520afc15f1ba2246c6e9415f82be250a0c3cbdd099d06160c2818703a1135e26b894f09da13ac50b8538924f17bc4ed85f2917b16f449e421d844208740d547d99746068c5d246e992862f3c5ed87d88347251437481a31285226e14088bc88f3253c1b484f908f115964a7835d0275132644d85e488f3253c23c84c888db11b44c4856492430d84283491f89f21b6248ec7751279245e0238335062124560238408922720f46bd4699825e1a62486c5ad077716ac12b404f8a9a013c49f43b9877225ec1dd484b977210845e0884a921313640ed47b181e61ec2482c42f09b21cca3d8c2650f612406217868a9067172c41940e181d6038247cc94909720bb42a948f790ce10341f6423f8f6e24f457887b9047d1e7e3cf87b78f6e24f247acbc317ae233a479c6c1195523c626b842f0276268c2694733929a128c399433389f20d5419948ef834e02641d846d9885e0da439b4479939a11e236bc6d70db206a2476c42f0bc9226e3748944879b) (ReplayFast.packedGroup 6 0x12e41a7809500ba017c0d3829d06c2286c0b3409581c212e41968553012a1bac4f381a7092200ac230845d143102963ab85bd10de21c42a581510be2239450f805d014a152c252846108ba04e450e85b8814b12440b28207014a0d8250fc9470a9621c411681e31402262a50ec4af08cd262e4a381391315286e230845d064928661b0832482cf12440b38a0d82ca081a3ebc4b913ea1f5a4ccc32d141a01cc0d3802b13312856487847e81c306740704473858611ca065c0cb03a5229e0d3831701c11f5e087875713b500fe1a7803f034d1cfe4a785211112221c036873e881f12e44fa840f127918de1b589e6881f0dc44a789430dce043c2908889110e1f5a182c757114d043e1b8894f045a12e449689f50f86122c24a8419024604d425282290ede14641f685d9060a10343ab82e7128e08542a5813908ea158408f810f081e06c449e81e3065600143b9805d02ca02544a18361062e081a06bc36101ae231a2dcc32503ae0234470425b84b620f46bd86371b1616e46c98378852b279c0d3805f0529125e2de8689092d06260c481aa90df0854507455b90de156a509c5d710fe05843b44a11909625e44b6cc9311b232b448d85ff1a02104c311896c84db1c8c136437d86fa0e0c15186eb07d5156e49188ff0ab5283e3ab85bd05cd283604a855294171bac1ff83ee91cb048c4724a0788de0eba502c58b053127fe2eb89fe940711bc46d4a01894a12524ffc6cf0ee61a324f3c13d13cd27f6252849092d333a46808cfd1a2e344c4b449fb815227e6397899e93d3364c1bc437186e224f203bc1af00ed0dc625c89e9129a27dc04f842f0bca0dc436b89ee93ef136421785bd0eae24dc26589430dae1dcc3a4846f09151d260d1852c8737017c0fb40638106018a152c1a109f20a921ccc3990736154a396c1230e591b5e0d681af0a45086e3a986d70ae103fe254821a815316844cf8749122d029605280a9065503ae09a81ad01fe03aa196c0a501520cb24f2c20d13c927d6237848a93df12e43e189e7091501d64f58074914b22946c149eb80ba0cd40f149e993d210bc4a649e9927a0bb43ab84b9091611bc41282e7129a1dcc3f7894293cf04d40d349e581e20c9201fc05f007d278e20c83ee93c31b6c3a989da93bf1fb41b6876e93bb14e450b853693b715c44f8853c93b31d542e5857093af2fb4120497399be1e624b5cd130496096c4b54805995617fc1bd8c9302be329c1ea843b04bd17ae4a38809100a0fdc2f545c78a8e18642f645418b8e1502267c94f125a133a4b3ccc10825254656e893d15e225cc3dc84f3877613cc287421f8462087c4a88966905320a44a049d5885e1c12410c93f04ca208209bc415026e15f2174c2e905350bd64a189111282193417a87bb021204de08d813693a71ca44e8c3d106e5273e21d81bd0c4d1c2e4018d0a874f19e4351828d074d183e5dc8bcd1286245c385860e8adf2604118427b8ade09ea06cc0d9036126a64a48c9f09f626a24e6c6e70aa115be3ce856e80b7099402d4137913a05b409b81b093930bdc218848c83db21c40f6440385ca1bd2126c4e5080508ee126823a8c971e6c32549c7928a1d542e5836490ef06e40db8876828b250c3b886cf028927162cc852e91df12a402488ee93871a6424649c181aa03624ddcd1304b52696048825a860f25043ba83068c831bcc65541459286190438d81448a9324ac440854881cf049c07349a189ba0d5416a498b881e15824b8cc9f129232542d68ca7191213ec4ce4967923e02444b34205928e0b94102414392821dd44a1816f0c9a0424488859302850956326816c846f08dc12a4961928a1b6c3aa876690ab190c44b4365928a1b3c3b8852c81fb13d449780fc828b0d944f581448d7721544bc46b98d721aec4ad454190e21504415493b8eaa19b249cc0fb09b51d6e660891a86630d74198460f934a262c5f68423000a1d6a2fbcc890b59174648f89708b872ee45e085a3134910966818d1687eb0fd421245ad8982254464f85ac8a1f2ee41df83bb12621f8a033c5c300cd0dce2e88b8c82032e340808b8e82c710641b94121927e04840b140c78f7a031c287419990ce0662128c5f704a107f60fe82508bf317dc2fc430183fa17e2126c301049908de18082368827104c307491f882633ba48dc41319d908be117893a83f307e449d42419812090248bcb991271241648d850312851b4e36989428faf1f5c4a248f5934225121e1c3c3128923c64b0894491ab245c4a3417d82fa24fa45fc8f1129d0cce199894e8fdf068448f47b78cf222fa36fc5d70dbd0ef61e284ff06a2106404b82c3077909c613482708c9326ec4a245838fde160a2e4c7bf0b9114c6482894c86a719244a242c186a60b0210cc53111a902463db821880df01bc04845a791ea235212bc5a704ad26fe2e28d128f5315643d4498599d2340c68b85c513091b4e5e786e911ea301c60182410da523064608d84906b250c2cf88348b6316b42d88cea936f136426547e38fc6095a4b7c0870161226644c8d82914b22946c2496d8ab2345c4b746dd97da16a2298c9b711e9036649e80d90db912be0028360846b12bc11a450d9a0614346744119927a119c29881188e73136439c47118c621c423a0c4230b4516ae2d289810845169e2d384210b550c1e2ab8306858f)) (q (ReplayFast.packedGroup 6 0x2de4bd85ce816311144f740a986c20cfc46340a78eb2156a051c6eb07c9024e15c832a80e726744b8833d01de08741dd402b89720bb4015807301460dac4f383af129901ce01582ed09721f0c24581350451017e134826c805701cc4a78a091252248c49680b1012624f414082ed104a1d5c56e879f0b7607e40058d931a3e36f44a780050a8a1ee44a68a0311b610c421389cb027a048c4f38d7317f2283c5b18af10ee602a43878943179e2f1c2d385e10dd209044bc82510de6017c27d8603005613ec5fc87b915ba1c3c4a78a0f0ee62f3c2d38979128600e45bd88250eae151468f8dbd09de1f9c4878d6311ba15445dc88fb084216941dd8c9511b2104c0648cdf1236184c2ac841907da103420083a30c6218bc6c58d7b107a21cc68b850d133a13040038c8b05a218740b5402b8832210404c83e307da337c02b840d08020dec1d180a70eae151420083a309f6180c4208cdf06f6103467a8a03141e1dcc5e7894316c62fe42138d7313961ee456e8d1f05da00142108d6301962ee401586f919161534068815e814f358c05b89030df61be42a8854d120a0c4c19a80a6816f2f3c4a18bb90842032a02fc94f141e1dcc5e789430f722b74387821500722dec5fc87571b7a251c64486fb11c2152c438816b19262ee430e88d9195a108418b85a50bfe0eec20985ad0982247c02f8dbd129e13bc3f3890f0c26358c2a8855911f6204c16880b680bf33d410f8b8d031e1b1c0ac80bb00bd03461898335038d032e67a870f0b4a0eec64a8cad04be327c65340c99026203c1fb886d05c502ee2578206816f337c207409385da02c4412875700e6253c50489291246001425c89f501261f0c245852d02462534345894711c2152c4388587027211d40a88147021a06440d8879d032a262c2b087d30faa256c47d834d039a24f410a87731286084c17481e3062e2832058c073129e24b4176876e8143240c1c7407380e610bc4a6407380e60bb425c848b05161f0c4968005129a0ba404ac97b136d01ce039893c8127129424a407385da01cc0b185d9012610bc4a640938eae282417684b913ea14b43b989430fde253203cc5bd0eae04e402f407389720da44fb894c80bf1d5c372400585da001449e4033929e1b6c49682928057277c3e885d90df500164a684b9045a0dc404a8281000a113c015803300be0a9c17e894f0fda0594229845101421d5c4a184b9140e21bc4ed81a30d4a123c4f389eb06c206ac03c81d680bf16f43ab894f128e11ec01f87bd0f7e0bfc344848e807f251c2a58861129e1fb4474855d110222cc45889648067253468f803305fa250c210802b000a00fc1558cdf05fa2f3c56e879f0b7607e41b88095084e05945dc8bc517b62fc400585e317f2268c12884fb1286253c01c8b7b170627ec42589790de6180c1bd8d1f0f72358c2258d831ae636f4578888b0b4a0eec64a88d91236364c4d48798807f0dc44a787f50fe61a5c3f3894d00660aac66f84fb05fa2f3c4a1842100562b743cf85bb03f2002c2f187b9012a109c0028dbd17f200e44f08b7b17722e0c5e289fb0dd2212c4d1897915e20944379888b0c0616941bd83bb192a32b41558cdf1b261b0a019c2fd179e250c210802b15ba1e7c2dd81f90016178c2de8757012a25346b1844b1b06109c6b9800505020dc46de894f128e322437d88e117722f145ed8bf10bf200fc3f38809100633d466f8d0b006500fe5788c890f3e16ec0fc800b0bc62ee45e28bdb17e217e43dc8dbd129e2fe401c89a316f61b045c18d9313f6212c4bc8c9311b232b42ff8413111616941dd85ad123e17443cc8cf519be243c409853a806732242dd8bf90072268c5bd86c11706364c4fd8a10805702544a6845308a210cc002841905fa250c2108bcf01420a041b88dbd129e12e41a7803f0dd62fe428a89e71912017c33a802b00660cb45b1836103f607e400585e3060202ec0b28bb9064a2f140d18bdb031611fc5f8890f134633d436080930f3e02a442589790196175c35582150eea0a3c20e899903ee01cc131897504d603240fa81ab01620f2405b81e2819712e420c8c89086602843758d630896360c2138d731a3e0df41f58cdf1b2625b41cc8d0881771fb43fa87f306da1a5c1f589e101270344065400588320bf44a18421179e025405083711b7a253c25c892d1a3e364c4a6842708661144227844b08a6281c46d8d831ac604f409189e704520c5c5fc8b63069e14641f681fb15ba176402a8af1070610340fc87570f7221bc01c879f0e1e337c2f8800b0a8a1a945bd80a90b4e178c5e386e9048225e412886f3000a1ba45e785a7048225e4379838319be35cc3f38cf501260c246458c9f1009024e4a38c8911c21c2c36940058f0a2ee404981d503ae169405d820f04220eec138843b192a09cc30188d905660dec48d800502ce0a9c1b084c5083e0fca002c79f01521c3c2d389790b4a0eec64a8cdf19120ac42d68005079e06c430986c70ab2103a20fc4fd083d103e118898485fb1dcc1b8894f097225345038a0e85f7279c46d416785fa0bec247863707d905964a786db021f240c4ee406386c2018c0d54095927a12e44fa80950d162532052c4ff08e502561b8810f081e1cfc4a787d70db6068c20c84b9128e2534052840f06e2253c3eb86db01c2068c087873f0832) (q (ReplayFast.packedGroup 6 0x24fc132879481271e7c2dd8b83133e136c21185c317720efc11a89310b5102460d186aa80571764173400585da057c4a780050db61d4c01581650fe61fd434b857102be253c002802b02ca17643e840798d2e278203ac8710a9617a201fc2ff0315001649e894d0972281c20c815f129e04b40d1802b007e0a0429089430126251c25c886f000a140c03a400580f200ac0af803f05021484103894f0126251c002894d032a1d5c2a289cb0122109c6b98dbd097214ec6b188ff11f6032466f8d9317f200e41738b7b0eee322c4a1842117722b743cf85bb03f22f145e78bdb17e2268c3608b8313f6212c4bc8c9311b2246c2ed85e10bf2251c27d860306f615143dc89eb1352071c67486131a06031467a80a715e2137a03cc15f129e00ac01f82810a42250c2108bb9040e2b743cf85bb03f22f145e78bdb17e2176c2f08093191617e44a384fb000a25340ca87570a8a272c04884271ae61ee46de84b90fda17ac3f38d1f19be33d4578813113f6212c12086c10c060dec5fc803912f22dec649888b11b2169448d83bb1a021304311899d0c9e21cc12e863100f104b6015815f007e0a04290894308422ee4103879f0b7607e45e28bcf17b62fc42ed85e10126322c2fc894709f600144a681950eae15144e58091084e35cc6de894f097207dc23f8b7b121e2e0c67a89fb109609043608603025a19cc33887cd1b2627745fc8d63019225e466f8c9306f6236448d8d010c460312096c02b0eae276a062c9eb1352071c674864f19fa25aa049c94d0972281c0af894f01261bbc015803f050214844a184211772081c56e879f0b7607e45e28bcf17b62fc42ed85e10f7225343ab81950a9605444708af1026227ec425824104a215142c383a30b02109c6b98dbd1b2603142108bb90f3e16ec0fc8bc517b62fc42ed85e10f7204c44fd884b048209443f687e71012200c68f8cf519be342c64f8bf9007225e45bd86f3111632ac2d285ff0f5e0eec1bd891b12e218446808ce90c9e33f44398d1304ba1dac0dd40c5993e2fe401c82e712f22dec30086f31116097c65585a51a3e17fc3d783bb082625c448f80c5121e33d46b185d0818b36f429d8d63102625ca049c02b007e06544a686890972272c247403f929a00fc345894680eb1a940498074814f251c27d8c8b09de029c30984230b4a0eec260899d19d2340c68b824b04b626b44df40a7928e1474168886b10fa18742f6856b0a9a0cdc1894091928e12ac1d1840103e501e64a389eb135a071c04885b30c721dac6b4863b099a35f43b28434807f057c4a780c50de21bbc20c800500561cfc4a184211772081c56e879f0b7607e45e28bcf17b62fc44a680e10bb617840ca87570a8a1ee425c88e10a9621c42c3815107462bc409889fb109609041288211193e00fc50b8d9311ca2d8c5fc870f12f2169437983bb195625c42ff87af082601e4237869713fa18fc3cd80a70ac2157420b81a502921f543ef81b106560b0c096407982be253c01c890f19ea00ac39f89430eae151447085870746152c0a88005021a25340708dbd10de14a4300824d1ae6097c68f8d630ba100fe0af894f018a00140158bb9032a081c56e873f12862f3c4a680e108421d5c470854b02a215142c383a30f3e1ee42dd8af1026227ec4258211193e07e45e28bdb17e2176c2f0824104a21bc437781a3083236f425c8d631b2623945b18bf90e1e25e42d286f3077632ac4b885ff0f5e247c209803f0056057c6b187570a8a23842c383a30a96054420c8005021a253439f894301c236f44a784b91426347c10f8887051a1a5c0d9886f0a52069c30085fb013208e46b9879919be203441187a5140201e201fccf5007e221c1468697036614a415e85fd1ae6172468f85d0807f00ac0af8d630eae253c4a684b90a76087c4088d1f02c223a401f86010942205c173425f82c223a2126c2bd001a0a5211cc943020608e210fc9431b7a253c25c853b1026337c3cc8d730206140405282250d221e4a108c79f0b7607e45e28bdb17e2176c2f0824104a22bc44a786ef0f7236f43f687e7100620243e68d1f19ea342c66f81b3057a327c6b98bf9007225e45bd86f3111632ac2d285ff0f5e0eec6c9837b123625c43088968818b253401584b9049a057c4a7802b097225340ca82070eae1a2406288870c7e00ec1088946818b11fc483890b0e7e250c2108bb915ba1e7c2dd81f9178a2f3c5ed8bf10bb617840fb8b7b170627ec425824104a2031467a87b91b7a23842a589fd0b020544053861b0c3a0b441578af1111616942d486f30c06087c4ee8d631026202c4088cdf1a160dec30889db0d2e364c472863f09362d8c64f8d1f097e32ac3d4424d928e128424b421f8fe600ea108c58111c103164a7890f0fce11fc06288870075081e015815f040e0a042908943129a0d3c21889e7139612e4247420782be00ac39f8943000a04341a789ee80c7279403141f78eea1b420fac49f04d609320e6c0f3103506562de893c8323253c1468a1482cf0ddc3f682a482bf253446d8135027a09fc4a6815f09b2068c21784cb0dce1fbc4a1415f929a00ac501893d060a1dcc3f7894282b3172c34441478ee61b9c182413985fe14da086c36705d1024e197809281df0dec30840d1887a1ad2065c41906d2282a05dc8b70e9d02c600980170161) (ReplayFast.packedGroup 6 0x26ac4a28499127e071433d89490e0a25320e2c945127a1d542de81c4893b12e424e44bd8f3e136a257c00f002e25ea24cc42f129911c64678978838b06841b28942837f06fc0e2814c88cf2e0c4cf445f927a01b44e281a887b706845fc897c87b320544a243b7928a1dd4203438d97b62fc21a4c94f06aa0d221c5c6cb07190cae1a8832a864f162c2fa430f874a252a0c0c46703010ad6176815c852b12e416e872c850f0a041a38471113d086e3c385c684130a0c4a741e18f7e07820c0c755030108060d8870d0b2e1c5a0e1c7730ae907064a786ef0189067e49e861d10fa14d20c8c2810189062e2c4893c830b06143e441818b0a249a0bec747036105ee4a3840b0092196a027c04f126905e64a186e71069057620c819882b70a7415a40e581ca17320acc347072d03fe16e86f5128212e407f89f5127d053e1cb872b091505260ac89448243251c25482dd11a901e63ff8801128a1a5c10d406b929613b43f8838a809b12e4247404185ba1c4a014c07912890096012894b095e25044a2892d0346251c02083d902b200a4002894880532534250819d033e0a1c49f802901e60c5c09083ae808300944a587ed128e253425084af128206740cf8287133606844a285d7125a068c02084af12822514012894b000a2522020c93f0f8e048c079820902fa2184014831703660104330817b061e13840a7815f0cb2117c13381ab03021a1c24c8191051a062c04b820102ba056c026877f0f960f6c1ef83b68053253449f81a30542129414a4025928e12bc4a08945004a0fdc014894d128e06740cf828706ee199c18b4029927e00144a44025929a13a44a382ab094212bc4a0819d033e0a1c4a285d7125a068c0e186ab042a052445a83f700d600a401281c1064e118c07c808f02f1070e4a68947033a067c143893f06ee0fac18b417b927e12a40bd814e838307040e1838a895f06740cf8947128a24b40d1858f0cd624fc25485d70a4e09a433d82870d3a253449f84a90a2a03cc4bf44398872069c13f829b85420a6a08dc57d0236105203ac6fb0ec6162c4f68074894b13b427484d912961fb41be449f915e215224ec52309150e3636389550311058e4a583fb063d03a6176816280ff069c28a80e880d725344a3894b055609e41c6806b0102145403f41ff931e07fa24bc1a3092d126e1a8878e892f131c29f449583461b6c1124491812e25ba169c2d3068e124223fc771080d0f86482891907c2250a23dc2f30f8511de3968475800a24fa239c26905cd11ae172872c88c3239c162445d928e0b9445a404f8be6249c027894688b313e40c582c5129d013620d804c844b09943af40c7842e221c06341b7836e06e429141d783ae0892174c79f05d1021e274808680cb1c3c032893e88ab26dc4a7445388421ca44a1444f885e2532225c1a90aae1b82117c22f171a07e40fd8b6516c6265c5c740cb85b6032a13dc94b10e209ea123c1a109a9024e123809280e701cc4a44095812a253a07ec0fd129d1106251894c834b1d540d2415f8eae057a052c4bd014907de2de81f6854b0a944a74435941e2512211c9d9128903ae22080ea883f24ec4a240ff85ba03fa20bc9eb1291103e3bb854886630cc44a7440185ca23ba0f6c1ed12950e161c2894e81c310cc07042ef85de1c821f9c9db1289019e3f48066818f02fc06343eb928e0fdc33343d19146253a1e4c01d0032062200fc023003e06221dcc8010e110e664038686807f24b4162803e86570a441dc403188d600c40a9402f865600bc2a941d980aa015c0ec423d929a03cc11e41938af6064a11ec4ad04790e5e245899109290e3e218868a825b04b44a742e98bde0ba209cc139129d0e0e05c843c86fb27744a741c9905a21f40e44377929a13a44a682a305290dc6217870086d702040cf81d486b303cc274872303a10ce61078338869b0624287433f927a155c2e98476867b048c49f403180621c520ebc2ed1291021e04381d68673021c0e9431189520c4219bc1a30dce1b6c22c89428437251449686db0bbe086a196c4a1085e198a191c94f12222732189c92d10810c266de84cd10c61a52112c949083208920a8c1510be617b4046840d07190c164a285bd09850bf633d894485d32de44a0893f16c6145c4c94093812625e2171c3d103110b4668a876a858700144a442bd84d21d5c040869900610ade4a384a90032006c48a42b38672231a0c7c053031d0ac609186b112810abe25c88e4854f2514351858e83b709840ed424f8972093a14ac94d01e61152149cd731ad235dc31d8d8d06b1059e3f68167129d0a2e496893684e72f043748bdd0e7509c62e083e2849f0014472893e846b24fc25180f30cbe048c11a421985560e5a049c79f0b762e0c4cf8bc3049e0864049426d8246128c4e44223927e19ac111426b8eda0b9a08bc117023a1f3a12dc25b1299098e24e848e84b724fc4a0812311b62522126c34f040d09065e787e2847323046c142358ac624fa10fc281085e1542108c07d0399081e28a88a683e72324461889e83271644299418f92920c8c4de82b683132e345c78193127e145c4a0818f031106ee3aa84e9010e06961348757110506564a786e70ff1057e49f826901e605320a4c94707ee1faa096c6e70a7d03260d186db03b103164a7890f11ad016e02d893e814f))))) (q (q (q (ReplayFast.packedGroup 6 0x21c419341079b06361445283a31156086a066c4b9085a091428d86ea809f1a8449e8773128617f44f88025042a01844a3868b071e10cc2e9804f052a2522027c94709420b943aa893f009e24fc0028948809f252c1a883f7055611741f6886d009e106c0a8808d0f06138c18f80f9030901ae16089e6805322ac3c34025851e24f43b98943004a24fc4a480050666252a012c06b051e24fc2e5892d127a18141dc802900d6041c2e5893d0c0a0ee410a80610ee60a3c49f85cb125a250c14682f10eaa0b340b084591292009425c81e3082e0cbc3b04029928e1ef4014406b80d6251c2e1894f125a172c147893f127a1824474807880d725342e1893d0c1217f4301894b051e24fc25082ab129e24b42e5875500f20b94474837d07ee135c3f5886d00d60d4406681508b8724f4301828f0b861dcc4a1860912960d54307893f0b9624b447480788c1f22fc4a645c3927a1dcc4a1860312960d542e1892d0d59170e301894b127a1dcc4a189470b960e742e1894c8c070a3c49f800512910276251894f085e160404e89328bff10bc3be428f851e26344a488db12990abe21782ae851f018410a86a1051e25222e1c42f10ee1042147c123051d0a96152894e86230c444a34587927e069c34c80a68b03161c4a7421989d20862268cb791282160426f85c288d32de44a08af115ba1ee426f846885930b2426889430fde2532268c945025e24fc17e813d12821dc41648833127e2534217894512821dc44f9892d09a2068c18344d189b213422fdc943179e10844d74315862a25122fac621074618a411c457d8eb61eb42be45ef88420d5a164c94505fa17bc4a7892d027a2504164893c8be326a42fb45ef928a04bc3ab893e818b0a0406244cf992a327c4c38ca719d215ec68186230496345c68c84ef19ea33f2093c9450bae23c2009c013001e049c26740a18142252a2f6c4b9072d17ae17680b0864f1d54193417f824605fa2f4c5d9080d0e4e1aa83928b5316a44a54223927e1d4c11145e3928a1b6c20f43a9881a0fdc1d445df894624ca2edc8650aa5174e37582de85fb04fc17e8940860f0c1c4a24469927a2bc423485c28877189c4a384fb1291104e21d894884eb173c20941f78b7a1a244a0877503ee0ac449f4045928e06ac13a8044895f15342578b64808b0ffc022458196f216022e8c57d0b9f327c65345cd89f21cda2e4c1610aaa06a2099c9410eea19ac0994485927e128c24245c384061e5c2a845bb929e06842a4415f8eae24fc251815e893f225c24f87d88a9b15344cf8917118a12f22d8c5b119f90c561d98394808b011418a45b9877606243ed45978e820d5c2b184210b2d16a61fd865c8573106400e82b90655169e43d885d10b516963ed872f0aa5168e44788910aed0d0e355893e860f1d5c20342b3928219e418340a981520d0c1b040a9856602a22d0c55d0dd1159e26d85668b2f2f343ed441592861dc420a45918952270a1e3c959118e0f1a2c4c943179e10845eb89d68b0f25ec2a441678fda253c26c816681f703ec4cf8917118a24e22c0c53b1706245c2578b65127112762ed849c83fb156c2ae85e10dd207f2098c53b026115f6661891a8af7330c48f44139986104a2baccc1123d0f6e37983da8adb1bcc656456b8d820f6a2b1cbef12f108be1178bc48ac308bc5e3400b845e002a0fcc1f9178915760fc8bc68ab707e4005406580ca168a2a9c0650b4915460328bc28a9b1e7c2d0444b8f3e16ea07dc0fb0b4110e64968a12852f0a5c21c406d80da112a1dfc92d10f10b661df894485070a0c4a7406b920601aa14dc2d905351526476894e848f10a412340f78fea03da1fcc01107f1125e140849688e717642394545929617540ef864b035112762f0849c83fb268c0fe449d893a07f229ec943179e10842f1453b81f616ea29ac943179e10841c645298b3e2464469444183f2002c5e385e0867b13b426c8384809b001419e403b927a01343e6803b11d6238c4a482ed075a250409184b90882123a026c945076600ec47588e312920bb41df89410882048c02643bf8cee0fa2120c3bf048100ee3f6893f06da1fcc3fa88e31292106447582ed04e200ea191c9030645148e46888cb10b11476335867b0e0a24fa0dec1bd113111d6380847489e7022426e81ad10390906279824084230054006897b04210ece2de893c80631194018407f8d3201fa055c2b901560eca232c0ad08c914664a286a3083d091620c82448a2f1764173450d8a7a27cc29645038946048c24945018a96047a248c20f078a124213cc8f702d508ae009800d04f208aa27ec39d0ded139e4a28039000a25021fcc94d002a0a8431240f78dda03da01bc94b010200da0e7c4e704ce0fe40e744e182461c4a267c5150e090bde4a78033142e133a160c2f70581136e39382131285135668488311a15133664f894907b6182c4af86c0854b136415242638962098a19dc33b056509f6091827d09462532244c4890ada08b43d144cb8f7e1eda263c6f10ca913164a3804909520ffc17284e0897f251417f82a6895f25045bc851708cd127613989a285d30ba42d244998ea21d744ad40a387f6028a1edc5ff193e32aa0e2cb65127e126457880fb115216841ed84af135607140d081af17f225e430784db16f2048c24e8948838b2bc407d88a907b6) (ReplayFast.packedGroup 6 0x14264a889d10775140e3ed845388a60eea193c4bb09c60c9c3cb806489ff26ec25344f58c2e249a271c5ef097500de4a5835f006d135e1d284da89772f345eb894306ae274c2cb44af889612ba249c5610dd111fe15487c088ef184c67484d6877315640f1847e8617324c1da83c50959093e6b1840b0e4a12ac43983c9096a01ac3ed899d049d072e1e981cb097504ae308812a859b190464983b5194e15644ce8631078a0c2a157c893111a35cc6c283b8849f0eec2d88868825715640f186310e4a0c2a035cd63025500ce4a6806b059a25241768033129a0b344a48005127e0bb4157403380660a0412742cd80d625340128477018a10bc166447788ee24fc4a689490246128c25c849288ef252449e875308ee1b6c035892d07e6236c4a644db8c26135e21284ac89430c7c27b884285d70bac284413199fa033c4c440fb81f61cbc0984477929a252c035893d0f02250c4ff88db129104ae6b3812a80d72534035804d1291102e30887250ab2102a035c47700d6253223fc6310e4a0e744398913094111de4a186cf129a24f43b98949009a0bb446d894b027a04d434685d90e390c2e19d8873046e212418f412b9ac6253423b876506f20c7c11b812b0c6a11fc1858d7288df21a41bc8d670ec90fce23783f289ab1c94256c55910e6129e3188913073a12866c5823706f20d8a07ac2491a2a03d212ccd1304b111fe41e863288ef20f46be44699a06346222fcd010c2911666808d188837156c2f0400b801617821cecdbd0b690d8e6de85b6867736fc2da431f9b7e16da165c08d0a650b06496894e813b02744a6407980f2251205bc0b7129d04fe09f8944836f06dc4a242b988fe251214cc5df1299031621780c4819b03344a740a9867602a2136c023057109ae2868944840711a449e406583fa01920e7c4a7039d07fe17e86cc83c7078c4a441fd8a9a1542098c131133d06de3a6826a827f24a43bb857282770d0428c40e18502122a051c5d70ee61aaa012c025129101ae4a583fb06a20d3c07087c10ca60a8c051402580d600944a5894d085a0d4446d8135065d0096012800512910266005853c804b24fc012806b129a09b449f8123014e093203cc6a307d100960128079129601ac1a88779129100964a18025127a24b43244079929a01344a44025929a00944a784f9085e0b2a012c949128601e4035894f0d9e24f43b9860d0ea6143433986710bae15cc04c894b004a18341aa85eb109a0cbc000845e813301e4002894880f3253449f84a3129e10bc136866305f21602035c079127a01ac4a5809900ea251c23b894c813301e449f845d129901ae4a6893d036e04ec03c806b127a04ec36d8773063e2522035c94309fe040c0fe813f00d621bc04c81fe83fb236c4a441b7927e01e422e894c80f304ec03c81b703fa252c189894883fb01e40a88948836f253409d893d0db61d541f981b7140625220dbc363127d05262258b8308b2137c10182c080f325340a48bcf128632244a3813b00f2347c56e844b17f233d40db893d00721ee403a8b7b129633845c183a508b216840fe89a30ad60dec30882991252248c57884df04062f5c2f781851a02345c439825d129201d44a583511b26036c6b982ed0832236c1b8842d04f2279c2fa8d6300ae20f42088dbd0e210d8e09188db12910a6649e813b0db607dc46d8948836f24fc09188db129105264a6813b0db624f43b9831f129104ee09d8943129a253c1b4842f054904ee4a6893d0b7a1dcc367868d11b6252203cc9490b961d5420d813b129e24b436d836300f214940a4894d036e24b42e5829910ce20fc2bf816110b6180449e41b78082251a09dc94d083600144a584b90b9604ec49686db073a12840db89428277106c002894b085a10bc1aa813b08f625ea250c6cf0b960e7446d441b929a24fc09188da83031b1c365841a81b716f406d8180878b33d41e24487888e02921e2c64f066a34021daccf50c2a184468083a519be061219ac5cf0af50b8624384d505c10c66582862b16050b8635c86be85430b841504097812e0f141da404785b6011c19a83f70556128418c42a1809212b415087b489a705ec4a644139916257206acbe509b62f8a010c0230042104a067c0cf01aa10ea06fc0dd01be10ea25ac0190036104a23bc4270d15117625a84270a0511664fc854c883720dc0c44417991217dc260857a881721cc1dccdbf12c5054616e8150861b0614392417b928e012420582ab02f626d418643af920a046a1c9c94f121e2372026c04d11b50e3e0ef85c8804b00944a4804d11b625321b8c41905da0dfa197c3fb0dd60bb44f143278e8217ba012c0250db6252c3678333128500964a4894d004a0c7a0dbc4f9072606dc1d7418181ba060218fc8bd0d1a236a166c6db129d080e2a8872f0405060e29d85a1059a060c5b185510b110b361018588804b25241668005127e009436d894f129a0bc61768370859b009436d894f0d9e250c0d1894b08222532160cbd70bdd0a3e17685ec8143252c3f380a084370bb423a41e38c8215f20c2cc93009d0526496814882a312e423b40cd89ea10a42694025804a2532027c56d0ba10096012812311b62522012c93d009e17f449f8185004a24f44f885fd009e24fc2a5815112961dcc4a186a1042a01840668948830b05ac15a894882a3)) (q (ReplayFast.packedGroup 6 0x31428e858e8257001c496894b19be2ee456e84af1782112c0fc82730b12106c128894308422bc45b2893d0f7201945e7824f0dba0f6c1bd8d7316f2358c4a68949128233d45fc850d192a15b46c9812b085e327c267898719d20f1467e823b0b5e0f2439e8288825724fc4a689490026364c4a1842115e22b745dc8b65127a1ee40328bcf049e1b742578bc1089607e4139858912822fe42868c950ada001c2df894b125a0bb43ba8cdf083609441ed837b0946358c28e848d05ce216409781a30de21bbc2678987078a17344a5892d0fda327c3dc8cdf12922ee45bc894115ba08ec4d685af0996097c5c68b8f051a21ec44086c5061a1262003c945127a2d9457887b91286108456e8bb900ca2f3c12786dd1a3e25341c3842f1b26001c4a584ef19be2fe4095894308422bc456e8bb916ca24f43dc8065179e093c36e84af1782112c0fc82730b12337c4a08bf90a1a3254027894b10e2253421785bd0eea2704277841b04a20f6c1bd8d731ac605cc49482e909b6261c674400799be2ee456e84af1782112c0fc82730b12106c12883db06f6250c2108bcf1ae6252c6b1894d12922fe42868007192a12d406784fb0ada013c25585f709fd0e1e4a0893d0eea16f44a1893f129625344a4851d08160b9c13483870a620a640d08523015a1ce44848389084a0d821c3ccdf17722b742578bc1089607e41398589083609444a1842115e22d9449e87b900ca2f3c12786dd07b60dec4a0893f129a25245fc850d192a013c4a58d930a3a1dd42de82e704d215b41c384ef1382347c6b98d63025621c40b9892905d2136c4c38ce8870f0bb468f842119be252c4a68bb919ea1fbc20c845f070d10962068871056d05ce5fc8d7302e5102e4a08949129a1474176893f127a1dd468f8cdf17722b742578bc1089607e41398589083609444a1842115e22d943dc8065179e093c36e83db06f6252c01d87d10fce2fe42398cf50a1a106464a856d009e117c6c98387800e0e1c27d85f68653109c25982ed072d0c260ff83a68257347c09541739ac6337c5dc8add095e2f0422581f904e6162420d8251128224fc5e78bd716f22d9425e84e307b60dec4a584ef193e078c3098559128610844a689490a1a261c674842509b621cc6c18d850612120445688af10d226040b985af0b89092666f8bb915ba12bc5e0844b03f209cc2c4841b04a2250449f8bcf17ae2de45b284bd09c60f6c1bd894b09de322c0c28613192625244a384fb128610846b9894d1ac614342f88ce9084a092c64f89ad0b8a26ec25383091b06361412c8481115a21944c082488257358c5dc8add095e2f0422581f904e6162420d8251128224fc5e78bd716f22d9425e84e307b60dec64581850c26143464985f119d210944a4894709f6250c2108d73095a360c6c288ad115e05cc095430d91f615a2174c93d0b7a360c6c288a5074622ac2ca868f10fa126210ec329129d065e5dc895d004212d410e8196859b1d6c2be8021096a08741ab424f95ba1492118cadd127a2bc428d422797722b74039886505d1065e43282308257184c6b98b65127e358c4a68b79128213044ce8ce909b610946c18d85061e22b4240856f0b89035618684ac819b25041a582e1044d01ae4a6894f09b20da40668d73032e2f344a18d1f193e33d46b18bb900d6261c12780d51082322464982cd194e008406f85ab00e503564a58cdf01aa04aa127cbb909560e8c1e4850281ab2ee41ea83cf01aa16e2035c6411a3e358c4a6806b074a21043088c890ab2324c65383350816093c39483a280d7358c4a6894b19be078c674845f19fa1564234887300d6244c43486351a12342c1ea833b1072128411b446f8eb61352226cbb9095e2f045bc8941127e2d9425e84ba87fb2d9449f8bcd08a6250a1f6c3d508dd0ee64b3827509f61eaa1bcc941177212bc5e08b79097a0c9c6b9844b03f209cc4d184191a3e327c67a8d63129a0fb41bc898704820f2400f873d0f420cac255861119be0ee21bcc44b03f212bc13989a30c8235cc68f8d63129a2de44a0837919263254644824109f621041e4801f0e7a15d466f87a1095611da1bccd731a3e33d46b1894d16f225041e2833508be13fc1878d8319fa22bc241848119d233ac4e7898119be09041bc43ed993e190420c89471916167442082db19260ed41c3894a86f325744208c88861f358c4a68d7310e6244c12e8635073a08dc1b183790eca359c226830f10d10e1e68f894d0a12337c1a88359070e0fb21ddcc8b0b3a324c28440d581aa1f8435e4007889607e42578273134612745e08bd706ae0f6c17483bb192a15b413a8d7319ea358c4a68b791282013c22f8509133a001c1e4801f0e7a1cc435e83fc8a1335cc67a8d630a122532299c591127d149649e8af10f720ba2290c94f0a921aa42ff43fd89561352123c8590d92148211dccf519d233f46b98d63129a26942d989130c6a0e7411d836306f2362c3b28d831b0a359c24188af0d7a0962073c24706ea039c25183fd0ca61eca284c3c519d233f422644ff99ea0f1422f84ac88a7114c284446f879e0622226c55910e6244c31a84ad073a360c6c28237090622bc1b186bd08dd0a260e384ab09fd09ee144827a810f360c27b844d041e021a284cb790a12250228dc7b9046114364a18421179e2ee456e85db0775) (q (ReplayFast.packedGroup 6 0x31443f86f104bd011e4a28051125a25344a48007117a24f44a08039127e0bb4064843306ee128c079877509d20d44136804704d202041b5835906720ac40d382bd0356057c0a98027011e278c1c08462808f252456e844b177207e42578bf9093a09cc4d18941127a001c01c893f00de251402884cd17822de45b284bd117a0bb40648281013a2f3c5eb84e3193e19041dc83a519ea18441368867099624b4210894d0eea1ee46b98d6305ce1d9c2e3867703461bc417f8d93058a05843c889810bf632544c383c50496015467a8d7317f2358c4a684fb008e2bc42558953012d01566448af1046233ac4d28cfd1226129c31a808700aa1a3c25a8ce101ea094c14940cd92862f340b7844d0dce02742cf859307b61eec6c98d1f049e210420c819907fa322464a85ad0ada09d418583a309ee171c11081ba812f26942534051929a25240038945117a24f44a08039127e0bb4064843306ee03cc274805104d20dac34c81a702be009c1b8405195ba25045dc84af17822de449e803916ca12f449f8bf90f72252400382ed129a251445e80c908662bc41938d730eea025c4e0890f1a3e0a0403784a3089607e413989a3093a358c173867b0cee19e40ff8d93091e0b5c4208c890ad6014449489231412324c2b68275019a166c0c98513074633840c284d719d217dc286850f04aa0402066c90f0eea1a8c1d387a70c861a7c143811903160724066405188962ee40fc84af17f2127413989a3128225240038945127a00e449f88bd05da03246b987b90eea2534219809705ce2104644856b0cee19e416b8d93094607fc4878d1f08422de45b284bd1ac62f040288527092e2f3c3788bd7074e138c321869f0d26324c5c7856d04ea17ec2fb8417023208c406e8ceb010e135a066c61b0069025e68f893f000e073c4a482ed06ee25340798945117a13a456e884106a209b41b8823315e203342258bb903f212bc5fc849d04e6268c644856b12822f045bc8b65097a24fc1938c930ada09d44a684a301e625142748d630cf6364c131848f096e231c0ec86af004e05341308959078213c41858097069a17da066c2e708e60dac34c86af004e057a064c377129a03cc4a089450eea13a428e815905ce09a43828699036a0dac4a1814310520a32040c269094603cc0d186e703a206344a182bd06c101be176894d094603cc4a284e9128e04841f582ab047a0fdc28a846306be020410c806f034a03240ec8767045502764a2892d0dce1dc40ca8647048619dc1624055837a021a003c94d000e015410e8941127a250c3bd8949129e10bc4a285bd019a253c20282f30139033649f87570992101a02ac93d129a001c4a7842f129225044a2851d0b7a1dd402a87570e92152202ac93d128a25044a68007129e0154066864d123205b42a440cd929a16ec4a14055927e25342518949000e253c2178303025e364c5bc8b65097a14c466f844b177207e42578bf9093a09cc4d18129191215ac1bd8941127a25143ba85bd0a3a252c6b18cf500aa15242dd809d034607143a4892f12862f340ac8c93030a0ed43ae89050c9a042420781370236327c24f80cd194e1c945788227049604aa0b6c1a3034220d2095cce903ca0aba094c941127a25143ba85bd12922534003894f085e147409487570e921522094c94905ba2534003894f085e24fc1fc8875025e160202ac93f128a253c4a68055038a1522035c6990e0901564a0894d129e10bc176815917f214742dd8943117604246c9806a800f2504003893d0071013e56e8196800f25344a4893f00aa013c003893d129a25244a089450dce04a4496817282532504003864d1222013c49e894502f21b9c29482130ef6167c2de819f1382364c56e8bb9095e2f0449f87b915e22de45b284bd17f20c9c4a580f71ae625342518d631292347c176830905ce21644ab875d125204a40d089088253337c56e844b03f212bc24e8273134613341bd8c9f03c6252c3f384ef16f225043a8823909b633a44c3859d04822e345c787310d8a09ec47d849880ab109c25982ed072d013e4a0893d000e1dec4a6893f0946252c4a489450dce16f4027892d05da1c0c2ff8246809f24f44a285bd000e1b9c4a0877b127e25344a482ed009e10bc4ea87ef02b2147438188df05e9013e68f8cdf15ba112c5dc81f9095e09cc5fc89a3093a25045e0893f127a1ee45788b7916ca12f419383db06f6001c6c98cf51296013c4a482ed1a3e337c56e844b177207e4257827317f2268c24e8941178224fc49e87b915e22de45b284bd064e0f6c1bd80071b2625142de8cf50c9a24444a580f71ae625342518d6303960a04094894d086225144a582ed0dce25043bd84a3048e248c49484191a3e364c2de8cf501e6337c6b182fd025e142c34c82e712ae0c5c1f180550ea2327c0ea81dd03c61394224820b03e2079c22f8d83083a04ac25641298252123c131816d112a227425b8217193e0de40f1864104d20984133845f07760f4c43887250d1e171c1d184ac839710641768d930dce250432689110ef625340ac851d072e07bc159895700c20a3415f832102da0c6c1bc404f979a093c2298c950ada013c22f89870a1104ae0e58724800f2514003892d127a04ac4a48943129a25045fc81730fde252c49e80070256364c4968af10de21bbc21c824882e7) (ReplayFast.packedGroup 6 0x2d8c6c98bf9027e0524649818511b6281c09a813d036e08a4083841909ae09e4674861f0bee095c248818080a7001c4a2894b127a16f44a1803b129e1b6c4a689410206109c25c82ed08320ef4243805d0222014c0ba8171042a1a3200fc1fd0d76007c04940c580261aba050cb79127a1ee45788add04ae12441b94087979e2b7457881fd010d02760fe8bd6803f0f2400f832a808f33d43088c89192615b46b987b91ac6347c4a38add030a1c94256830f1b06361467e8483115e22b46748047130217dc3b180a080cb32241da8c930ada0c2c25685f70f7233d4644894715ba252c66f8075030a2d9439283ed04ad011e04e8cf51a3e01941d28351008e000c2a386190f160a442f9840d0f0501964a58cdf0b1621c4383806480ab24141d8403b929a015400389450076251c0648223019a03140a280dd11be039c4a482ed02b21a9c29840dd800e251402a894d01920334062820902890316012836908aa1fbc06240cd885e2532064c94d00aa001c4a38941019203344a440d98df6096a066c8db051e0bb425c82fd127e280431e855e819310bc4a640738d9e1c6c32281c280ab25244a280d9128e001c4a680c90eaa01541d9841100e50156176803b01b225144968007129a10bc3aa8943019a01544a0851d0ee2145c20c837e819b253421789451296033410d894080e7252c039858b10e2042a02ac2f1127e015449e40d9929a11e406c80cd129103664a2894d0aca252c217894104362522066c943128a1dc4003894d0d9e10bc3aa851d0a5a20944a240c9804a15243f780c592821d544a18771129210bc412851d05cd02de28e8364814b24f406d877501b102865b28256813b161427a4073929621c40504067923219343b8820080772524003894700e625140338945000e00ec4a686db0eaa275417e88250ae1019e49f83b30df500ee01d894d085e0a0a01dc94700e6001c04e89450a8202dc4a186d5120600ec05280670ff902964a186d5004a25043b8894d014a275205bc947127e1bec2e08a0501d1029617e8858813b15244a64097804a2502043cbd708e101ce4a5807308222532039c93d1286001c324406586961844023cd63074610ec2374021885e24da003c0070042011c22e894c808f251402380071292001449f4047808e001c010894900ba075a023c94d000e2524010894b00ca011c4a74065929a0084003845d129a001c4a480211296019449e893f00aa0ef44a14065800e2534010845d127a24fc4a68021088e2524003842700aa02944a1404781d610a423d8429016e09dc1754021800e00844a48295008e253c4a4893d127e139c4a48021000e25344a582ab07ee00dc21689e70081015646d82fd128a1dcc21a40478042001c480894c8053082c0ed40218042068c023893d1292001c4a689450b7a0272010c021000e00a44a4404f8dce0f0a014c94d0246236a010c9451292001c49f8005129a15244a2893f0eae24f42de89470052252415a85c70a96047c1d1894d008e1ee46b980071ac6364c0438bf900722dec67a894b074a2b742258bb900aa322418081f916c6153413989a3099a33841bd86111292327c4798af100ca0b34392824b127e013c253842113760d5c67e8c9319d2329c010404f99ea252c1d28add08962ee402a8c89060207e45b1854d04e6268c2668ce106f618444a48c9f11e62bc403282cd0e4a092c318893f12862f342a98073009e33a42d989a519fa096416340299292001c4a680290aca2514026894a80532524003894d005201344a240299296338404b8945127a16f44a3804719121ee46b98c9f1292001c6b1894d15ba112c5dc805503f2364c46d809d17f2048c17e86e70dde1bc4180893f16c610d42158bcf0a6a1d5c2a6877713462f04578823f099a23cc5eb85a506f60b340398ce9018a347c26b8d831b0a22940148106818b21fc3fb825e813b1a2446d4021933a17c401080df0716143a04bc93d008e252400380871299013e6448947193e252402783c9003e1b1c3658983139e2432027caf1193e25440274087812e236c3f78945127e0bf40a38942808f2524003894d008e253c043894d000e252449e8047129e25142de893f0eae15244a281a112861dcc3a484b90dae10bc0a74073993e158c3a28072808f25146448947127a2524003894d0b7a24b40478d1f1b26013449f8b6311b60ad44a5854b0eae05ac5fc803905fa0e9408f861f16f610d43b98af112862f3c3f78491193e2b742258bb903f2153413989a311e624f43dc80650aa6158c6498ca700e60cd44a48055060213341dc8d731ac6253427b818109b6143c023409782462752047c2ed09c1021e09189d481030b74196406f92861b9c4a089430ee20bd202ac1f90835014644481c0805300a42804047809e33aa003c007129a011c1a489411292011c028893f007224f2028c3291299011e0038949128a22f44a68941008e253c2178051127e1d5c02a80470b76253202ac94309920ae2028c94d06ee253c21789d5002604bc05b4047929a011c21780071292251445e894105da24f401c80c9127d011e0038941127a00e449f89450eea35cc2258bb903f212bc1398bf9134612744a488bd1ac62534176806f01920a040668949000e251445e893d128200e449f82ed01920a04037894d00a224b402387f70382)))) (q (q (ReplayFast.packedGroup 6 0x1d1466f894b0e4a1164098834a8063253425180f300621cca01dc94f0fda043a01ac93d129a00944a087ef0af1009e34c80e4804b001c01380251289009e49e8027129e00d44a08038806b007c4a4893f006a12e42354035927a250401a80a1000d00d60038027129e00ec4a4801f1082250449e801f12920b74013894f129625142f185bd0cee19e43e6803502ba07b43e2882a806b33d464f8943084224f43dc8af115ba112c023855d16ca01cc5e7809d13ae24fc4a08bf9010e19042208251099a007c4a484fb19be078c03a894b004e253c2f189450cee19e43e687550b7a162c4818d1f16f2322c0498745131233f422c887304ba00d443482d107aa0f3c0e385b303120292050c01f12920b74013894f128a178c03783130cf619dc33c894b0cae1f341914093803e0b7425482b712ee08b41d44035803e252416e8027129e25143aa86db006a35cc049400992160022049c9b30c6a024c11b83630142358c3a1406f928a1b6c1824027803e25344a48081129a10bc037894b1342250c00f894901460b7401389410182068c0d780b7128903064a6842f00de252c4d089431282009c2a480c1003e10bc11e40c1927e0efc4a2406f803e252416e894d085e01bc23a894480df007c4a6894901460b742178027128201bc0d181af0342251405b894280df2504013894d00dd02de2e58771060e14ca037c54912c2001a013c01f129221044a5894502a224f44a08027128a1d5c335801f129201bc1728369083209c43ba87490a922532013c93d003e24fc2548941128a01bc17283691292106413880e90eea25340518549085e160428e80f3034604bc0138957029901be00f89491082252c4a28151128201bc01c893c80df01bc217894c80df007c1728949016e251449f84051082252c0a888df01fe056403787ef1299002e117800a816f007c4a280b7129221040a8894a816f02dc217894c816f25044a280070eaa0da400f89b10cca100c48e874a814b2f3c4a18add019e0c64085825710e2104a051c43706de0a6a027c2fd128a24b402740a19b1a27a204ccd8b13d1025e6c9833a8127364c1ce407592ce117a039c1fd030d019e140848c806b00d44a240218042253a032c90f07c10176186894e80af028c4a240538542251a01ac5bd003e1dd4183866d0cf600d449f404781f612ba01ac4a90f65007e4a48947006a001c00f893f00ea24f200fc047003e25344ea8007128a01340d08942809b048c4a082fd0eaa20941b24047806a011c0038947128a150400f81a3019a24f2023c945104a25144a68035000e009400f81a30eaa251c4a086fb0b16153c251893d0cda0bf40df4035808e24fc00389450eaa007c0d188bd006a0edc49e4035806a252c4a6842f003e250423d85eb009a06e4357404d800e25044a2801f034622f44a688db0d1a250c3b9893c808f001c4a28755006a252c00f88bd008e253421789d5016e04bc4a1842d0cd1011e176894109c2253201dc94512c2025a01ac03b129e011c176894d006a00ec4a288bd0946024c4a7890f128a001c3aa8395124624a400f81a3128e24f420f813b0eea226c0ff87fb0f4e0e1444a81f311fa190c34f80a50192062a023c93f007224f201dc94b129a00ec4a088db027a007c2168316807725044a2894d000e250c026893c806b24f400f803512960dc402b8945000e00944a0894d129e068c01c841f127e19ec25180c5004e06fa01ac94d129e001c00f81a3128a24b44b0842312820bf446d401f928a007c2e5803b129e24b400386db098600d44a4403f818202f401f40359282251400f85cb0076253c49682ed000e1b6c012819109f9007e4a480470076253c4a280070db625344a3893d009a250400f89030a8203dc488828d070a1fcc28c401f99122b74225803b128a25340038047127a0134257855d08362bc43dc84d1030e17e44a789411b262de42de87550db6251c06d82ed1ac6347c4a58ce100ba128c1948d73122219340298929124600d467a8419056a0e945fc836505721e2c4d181ff11362d941d1856b112a0dec10b8611003e035202ec93d0b7a1d5436d893f057100d63268911127a1dcc2de86db0b3e27042948073033e019c38c871f0f4a00d445b834480a716f43b988f4809b16f44a786db0ee61a3446d4047979e250c176803b129e251400386db1ac6253468f8c89128e2b74225893d15e21ee42de80db008e21c437d85410a3e1e2c49f8b650c3e0e8c2a681fd0aba16845eb841b0bf2014c2c48d930ad601340498b791ae603345fc8471192615b41dc830b00ca02842fb40538b7a0362023c945127a16f45788bcf12860bb401d8007129a32244a58ce100a6364c02e84e116f212bc101809909262f5c2c485f90ad60dec0498047129a0bb44a2893d000e00ec4a780530b7a1d5436d877500ba024c25189470682243c20f813f0ae6146428e81ff11360e9c49187fb0f4e190c34f821f105e02940c588fd0191011e1d2826d17f211c402340cd929e0d041468392819322843c440938966109c1cb405d928a24f400387550076253c36d80530eea252c49f85e906e1014e4a68941011e014c6b98ce119122dec04c8af115ba24f43dc894101f6124c2fc800709be060c2b5837b097225144a5894701b616f45e7894305da00ec4a786db0eaa358c4a68d1f127e) (ReplayFast.packedGroup 6 0x1bbc0d1893d00ce012442f80290f622532014c1ab008613b44a6803d0946073407981f5015e14540468325005200bc24484b1096e011c05480d707960fd2021c067007625044a48419000e010c0018099129e029c37786f102c21b9c4a1834f0156252c132893d0eea253425180f3015e00bc01683470cd602dc28888870aaa15143cd81b1024a0f32057c161018e0aec34c806e805b052c016818e8093253c37389430db6068c4a384a907fe012420487b1129902ae05380070132253c24a894c814f00ec4a0893d0132253c02780070132253c01d8941127a175c3ba892d056202bc0558527017614dc355826f01820d3c4a680a389da03cc053805f0a2a028a060c94f125a25042eb85370dfe149a05dca17129d02ae3ba85d7129e24b429c853f09da253444488870c8e149c0d480ab05961bf4079805e815f00ec4a0809902de253a055c92d098e0a9a04fc34f01a1026604c803b1282193404f80ab013e00ec4a080990c9a0da4057842f129902be0cd8905082a13244a640ab8dce244420a409f8fde253204cc94309f2068436c894c810b04bc05c878c8103250405d813280cf0bb44a4406387f6253c05a80770cde0eac1f740598172016201dc03b024614844a6403b800e00cc496803b1286019c4a587ed00c613b4040894d003e1ec411a80051291018e033894b0066001c01d894304ca253400f806301e6266c0e98083046a00144a44081834606841be40678076250c019800704ca02241ac894c809f24b43ba864708c100ee49e8007009e252c1fd806701022534132812301e6128c01d808502a502063738056809f24f449687ed010202944a482ed009d0206227828f1291019e003806705de2522033c36d06d2253c49683dd04fa02944a18367062e001c0198265129a007c07984a3040e05fc03e892080c7001c0198265129a007c07984a302fe018a00fc01f00ea001c4a2803d1291007e003894d094603cc4a280af129200f403384011292007c1a7894d05da020434c850b02b502064a684a305da1232033c949000e09944a28081129e24b44a6809f09d2252c0b38165094a068c262885f09da08b40458507053a128c04c869900fe07a40f580ab05da019a055c3d1083202aa04fc94d094603cc232873281330d3c0034075800e25341a78514807b253425180f304ca0bb416482ef007a029c05c893d1282055c335878d0eea01d203dc94d0fde253c1a782250f62128c13289210356023404587dd045a06cc28a810d08da01ec03f406f816e01b4025805a80cb141c0e984ed034614e2023c0f303ea0f1a004c8b9001100ee23f894a802f252c26e8355072100560d181a100dd002e00380c100160fe44a7400b9292002c060894f0022005421e8945072e0d1c2f684b312822534298829909b21474032809f08aa0a2c0d189430ee219340848141023605f2005c0c506ee03044a7804d0022005421e801704fe066c48286b5179a250c07e8d7319ea32245dc8945072e0d1c4f9892b124a2fe466f80c905fa26544a08b790c9a1dc4005857702120c04170894d1ac602042f284c90e92046c0a08683074610ec5b281c5193e07ec3a2860b0132262407789a319fa011c01d40c98182253c2ff894c818b0ddc4a540c1925a251205bc54300d902b635981b10c86159a052c94f122204b2051c083006100ce0198024809f12e402780e081430d443bc409983f209cc1c682e308cd025e4a582a30b51016617c813d00b1015e4a2892d00ad024e335809280e3012c49f826500e20552049c67b1041016e49f84a300b5021e26c8210800f009400340818a6202b414c403380662512037c2b9128501060128006806b10bc22a402189b20082012c949004a00d4012801f01022532012c94f003e24f401289450db60c4c0fb894d00de01044a04025804a253c487801f12961f9c48189450eaa1b6c1c2828102a203fc4a0866c809b021c4a28033129a25244a1842f12820d4c49f84a3009a0c0a043c94d085e251404386db03460822043c9450066250449e8949129a16ec21789450eea147422b403b849600ea038c9910295004e4a28033128224f43ba80970126004c2858367128e0b942548087129e1b6c16f85d3091a1764038867d0185024e4a28087129e024c36d82f6812f021c4a78945128e00cc4a0893f0cd61d4c04b893d128a00cc4a0877500560b7a04bc945010e253c04986db05ed024e4a583510025021e1b48012807718c44dd803a8027251c009894905b61dba009c94500662504009894306a624fc4a486cf012e251c4a4894500662504009894306a624fc16e8093127a021c2c180990d4600040654099928a004c0198941138e250a04bc2f709a6252a043c945128e004c019894112860d4c4a482dd127e01243b886cf12960c4440c829f010e024e222845a8077244c04b80988027251c00989b91291004e0498947129225340508013129e10bc1524013928a1b6c496803b0026028c06540a1929a25140198941127e1d4c050894f085e0a9204cc099063e08da050c945125a0c52049c9491296251c0498840813b251401989410cd61d4c01583e4812725244a5809302f62532049c94b127e0ccc4a2803312821b7c49e408789520b744a28a0b063a123c3aa82fd04d501d603086b680e7251c1ff804905b613aa023ccdf030a)) (q (ReplayFast.packedGroup 6 0x250c00c83610012058a00ec00712960fec32e803706b60bea004c0070bae12e401980171286011449f800901f203c44f281d300be068c18b804307e60e641cd4019800e005c4a1801d0032253411a8949000a252c21680590499005e49e80210016005a010c001127d007e00180348037000c0108940802f000c018401580060092009c003005d002e00182ac80130b04001c0030fde2532001c04100062504004894b12920bb425c80b10026000c4a0800912960d74020813d001625ec04b894c801700244a5894905da13741ae800b0051004e2458443007d002600189410012010430689488013251400082c3127d000e4a48003085e2532001c94500821834001800f002200fc4a5801306d20bb405c89e3081a000449f866b0012007c4a1864d0ee2008c4828017002a15dc164843e802f0da401d894c802b25144a1877103460054048811b0cfe1a0442b881e80071064020860d05da251400184b90026252c00b800b004e0e8421e88f902d2122a001c94500821834000893f0cd61064176801f128619341b48771129a10bc0158047005a09ac00d82bb10ae2114001401f929a0da401e801f035e06b414b8948807b003c008803d1291011e4a1842f00560ebc011404581e6099439181cc808709a41db40178082252c1fd8089002d002e02083750016018a01fc351065d0096012809d129d00f60658040803f002c00f894c8077002c00f403589ce253a018c057129d00be239894e805b002c04a402b80161322014c00b1109009e00587e48047002c0cd40218072253a00fc035129d002e020893d0016250c4a287730dce007c496801a803f18344a4401b801200041a1400b9292010430680410016251449e8013000224fc01c89408017252c1fd84dd00162522009c001127e00144a4400b85da01041b4834f13c60e0c16a40098b7e24f2001c58d0d661a0433f8176800325140038001002609944a3806707fe252415b84c50016253c01d8941127a1dd44a6803d01e6014c049845703461b9c4a1892100ea1ec403e8045004e069a000c03b128224f42eb800b129e24b4003804704ca25243ba8021003600041408a17110e2534014870501e614744a182b1024e177424a88cd0046045c02640018076250449e85d70016253c49680470036007c4a580010b3610e2000c00b129e24b4010801f129601740b2885f014a250c01d8941127a00242eb80070006011c1ef80b9016a09944a487750036253403a84a301e6010c28e808d0106269c0158489022604740b0804d0b4e0bfc3ee838f0102000434c80a2803f0084005894f125a02944a1803b128224f42eb8007000602e405a826500ce02244a68515005d000e024800b129e24f400d894b0006166c02884388007002c4a7892d0042252c0b2885f129a03cc0038265129200ec4a0893d0eea175c0018889110e00b405e86790aae1efc2ea806f03c20a1438182b10096250c0d188cd090a007c03d402d929e221c50b8281129a03cc132892d0eea175c14682ff07ae0ac425280230d5600c2001c00b129e24b4010894b02ca217c4a680f30946001c4a4803d04ca00ec4a0893d0eea175c00d8067014a250c00f8075069e011c001808d0106122408e804d005a00043de83170d3201fc3b48105059e181c169402d814a250c4a782ff02720ac429386ab0145000e01d8941127a175c005894f125a25344a48021014a250c0238007069e007c20c894b02ca03cc2518265000602f405f83ad0f7e1754057806d0346012c01689208007001c010800b129e24b40528943069e25344a4801f007a24f400d809b0076250400180010c5a00fc25f4003929e24b405289431296059442f80f3094609944a08775062e1a6403f8507039a1ec449082cf09da0cf4001866b07b21a0c34287350272168c05687bd0f2101364a08775017a02fc33c85570f7e1754036828508fa01c2024c9490832001c033849a808f1bbc16c400b9292001c02682650076250449e87750bae0084033894d0a62128c26c8087085e03cc28e8933045a0da400584570dce234417381a31286017c0348505104e01ca005c42f08aa14740d18243001601aa021c93d0042252420c892d007625043ba85d70036026c00380f30a3a0fa417381130dde017c0578055067900be25183590d3623c2014c6e70b3201e2011c20f01060192010c03b128224f4010804f004200ec4a0893d0eea006c08a885110a60db4003894f009a191c16c82a703be00044a584f3065e2522010c03b1282006c08a836d000e008c4a780290dc6250c010894c8053001c01d894100360454011894f009a068c0338029000e00ec4a0801b01360454011894f127a1dd41b68067036619e42ab809f128607bc0ac8443088a10f43758076805306a40ef800112960fec27983310112005c375839f0935008e49e8775109e214c42387ff0dde0bfc03685570bce14aa00dc03b128202644a780a70dde006c423833f0589006e0038099129e029c36d82650dce250c37886ef034600ec4a08949127a1dd42eb80670156252c014801b00460cdc10680ed00fa0c94276894d005e001c41d885f0ca214bc029845100c21a640718085034d00be045822d00f60812014c099129e029c3738943003e02644a780a70dce250c36d80070156252c1a7803b1282252420c82650de2) (q (ReplayFast.packedGroup 3 0x144a0866b127a1dd4007800700020fec49e800512821dd417683510029003e044819d0166004c12240058002001c007893f128a0014050894a801f023c4a6400d803e252a005c001000e1de42858704800300044a24009800e2514000894905da002449f84190016142c1f8400b85da001c4a6893f09460004079805b0186034c1f34009927a25144a18773001616f418389410012252c002894880132524003894500020282001c007001a003c0088587003624f2000c93d00122504000893f000600e44a74009800224fc4a68949000a252c00e82a9000e24f4000893f129200144a5894d003a0a8c2748089002e) (ReplayFast.packedGroup 1 0x25244a68945000e0024000893f000a000c1a7851500150006000800d127900062168007001e1bac00380010489003e00080070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000004000000000002000000004000800088000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000004000000000002000000004000800088000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000004000000000002000000004000800088000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 87, 91, 107, 122, 157, 206, 228, 231, 234] 0x49000004000000000002000000004000800088000000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
