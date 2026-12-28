import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1d1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c698b3)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x120890)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da334658c5)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f88e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c4f897)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1021842e859) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d80a)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdc5b1360)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcd593242)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10e1d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc3d802fe)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x105139) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcb58f240)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba35469855)) (.fork (leaf 0xf21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20230440841)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15626c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x109159) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6704e)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc05792f0)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e23c4580f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e234466891)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107151) (leaf 0xc357f23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be35c69857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f460881)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1288a0)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722d41c835)) (.fork (leaf 0x15629451883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15623c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd5da4346)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0x1021842e821) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5702e)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbf57723a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdcdb2362)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e879) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xce595242)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe7dc8250)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc32855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a2334658c5)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4d82302)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2bc4f88f)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba372)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa33462845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121812)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba354668c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc778df)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3446688d)) (.fork (leaf 0xca18c22825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4781f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc8589310)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe3dc037e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x72064)) (.fork (leaf 0x17a2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x1131a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdedb624c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239454869)) (.fork (leaf 0x106a0b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e638c69873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc60881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x128820)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10d1c7)) (.fork (leaf 0x1021842e851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11d88a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb224a)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242)) (leaf 0x1ea2f45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045e8b9)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x123896)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d63346584b)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc4581300)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b22644a889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21e434867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da374688cd)) (.fork (leaf 0x1ca1d432863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a625449883) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x6a054)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x10e1e9)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2b44e88d)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16629451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4781f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x102159) (leaf 0xe2dbe37a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1021842c851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xced96242)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8a1)) (.fork (leaf 0xea1cc32835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb4d62234)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469853)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba344668cb)) (.fork (leaf 0xd619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f80e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3544e895)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0x10aa13) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2b452825) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x121892)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394668c5)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19431845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x120810)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe45c124e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e80c)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x10d18f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a41254545876e0ecc17b4543831e28d2296c7e30fd22932295ca310106094c0674529887e142228dc649146114463268a308a1703ac07682f689f328dc1018a8303fd13ce1a9834f05c513b6190832705ed13a67598ec2879b0f3468844db879a343a269c3cd1a19133e1e68d0a899b0f34684436186c230ba263c361185912f61b08c2a89730d8461444ab86c2309a0a1c1431841128e0a18c1e892b050c60e44798286306a236c14318310e461c88c0488d30e44601446187223002222c39117fd10ee1c88bfc8873002c5fa43bd877a2e8a21bc3bd174110d61de8b9e88670ef45ce41c383862e0a1cec39d16e510c61ce8b70873f0e7c5b2438b873e2d8a1b1cb5506c60e2c5a3442d86c62d0a0a2ca2d0289028e51680a2809b28b4026441394660274208c42901bd03a651c841d07ce0c4c074840986b60b8a1f1ca3909ae0f76162831287b31cc4353870887af19f433f8a4c87ab02c417143d381c228ca1e6cd050002341a1e3c7a50f4e1ea43d582f9078b21d443c8a4c8783062c51a43bf9466037c02080e28777248c49282e887372dec5be8088814318340508a3687232fe417f8bfa8287305460b814182821ae451b8143147d050651a8141147d0e366188c3306cb05a436d8a3486c3308c1838c2486bf2f945f18bb914f22eea005cba700160e3c1de8bdf06be2e4c5d18bb300160ef40e18bdf06be2f845e38bc917722eec5d78ba1077e2e421afcbd1179e2e2453a8b8a80170f041e283bd174a0e3c5cb83bb170e0e745bc839b06c20d941c6839106be002c7608ebf1611002e0058b1686bf0d7c592439187222cba1c6c38d16790d961b28b4c86c30d845ae439b87362daa1e2cba7176d0f061de838f03862f2c5e68bb917762e9c5d98ba3172a0efe5c18b7b14da2df21b1c36316620bec599436386c62cd21decb99060a2e6a1c7c1c307762e120e1c3bd077e0e3c1c5836316ae2d645a88b45168e2d0459a81c316650efe1cf8b66877b0e745ba43bb87760e7c1cd8b6887770e745bb439f96be000c5b0439d96da0bf45b7439b86c20e3c5ad436186ca0d845a54365871a0d9459d438d87220e34596439187220e6c75f8ebd160d0e6e0058b1487230d7c591438f86c20e2c5a4436186ca0d8459c4365871a0d94595438d871a0e3c75e8ebb16090e3e0058b12871b0d7c590438b86c20d8c59b436186ca0d84594436586ca0e2c75d8eb916050e2e0058b1086cb0d7c58f436386c22c9c1b183651d6e3ad457f436580162c321b1c35f16350d861b083631d723adc580436380162c3a1b0cb1d06bf28b458c400b94522c2a004c009158a002a1a2c0091586002a1a1c0091582002a188c009157e002a187c009156e002a003c0091532002a002c00514ba001a183c00514b6001a182c00514b2001a001c00514ae001a000c00114aa000a17fc00114a6000a17ec00114a2000a17dc001149e000a17cca2f1456292217bca2d1452291a174ca2b145e2912171ca29145a290a16dca1f00150b6650e800a85af286c00542d5942a002a169ca0300150b46500800a859f27f400542cd93f6002a165c99b00150b264cc800a856f265c00542b3932a002a158c91100150a76487800a8537243400542999086001a14bc83f000d0a5641d8006852720e40034291906e001a147c835000d0a3640c80028517205c0014289902a000a143c80b00150a16367800685071b3400342818d96001a13fc6c9000d09de363800684cf1b0c003425f8d82001a12cc6bf000d08e634b8002846b1a5400142318d26000a114c621000d089e30e8006842b186400342138c2e001a108c613000d07ee308800683e7183c00341f18bbe000a0f7c5dd000507ae2ed800283cf176400141e58ba6001a0f1c5d1000d07862e7800683bf173400341dd8b96001a0edc5c7000d072e2cd80028393166400141c78b2e000a0e2c5950005070e2c980028313001c2c880048307001c2c7800482eb001c2c6800482bb001c2c5800482b7001c2c4800482b3001c2c3800482af000c2c2800082ab000c2c1800082a7000c2c0800082a3000c2bf8000829f000c2be8000829b000c2bd8000829715b400441278a920022090c4350011047e16d8004823b0b64002411b85ae001208cc2d50009045e1698004822b0b3c0024113859a0012088c2cb0009043e164800482030a7400040ff85360002074c29700010376149800081b70a4400040d98516002206bc283001103260ae8004818f056c00240c582b20012061c157000903060aa8004817f054c00240bb82a2001205cc14f000902de0a68004816b052c00240b382420002058c11f000102be08d8000815b045c00040ab81760012054c0b90009029605b8004810b02d4002406d81660012035c0b1000901a6057800480cf02b4002406581560012031c0a900090186035800080bf019c000405d80c6001202dc0610009016602f800480af0174002405580b60012029c0590009013e02b800480830154002403580a60012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x112417140e381c628ca405c96b15e6258a3c8c79116a5148e2918e889013148c7434435886a2f6a1cdc39b16fd1a363468b8c900f28dc04e827b03f1200e0d987f29003398c73284e7147d1fde0ea8a7d03b1134627084d114951fd66bb83291af11fce17e835303151eb665787ad19611fb66e388d71b911ece65787b319611f561df82f68fa333ac1388ce88f9b32f465f8caf1962328c54b8c9a8f2f1e5c51b47cb858a12120c9c19314691f2613887f90ff628d451984e5008e0f023e3c13d027628dc3fc8a348f8b27744eb8a4c8f870d1c1f6472794720b8421187268f83234c4678a4c8f6b28c40698a5f019d1ec651b809d0f5f14ec0fc47a1946e081c1004795946e182c2b3471b9092169c43142798dbe1b94174427184e209e451b88071465109621184251466182c32f44fd89fa2902374c5bb06330c6451c459d8de61bd4174447f88fe28fa21cc4e50e350e4617d859c871f1bbc37482e8816702cc07f82e281cf28cc1e98a7301cd0d864bb891d0e75070e1da83b11495050e6bb83391af1002e3ca87a106c2050c1ce8c130722002c5d381c3175e10e41af8bc2801710e41af838f178e2f740058bf68f430e3461e4795987e3132234c38d18750e762348795086a2f741ce838f17911e565f9843517b22f3c5e88bf117ca29ec5f14435873a2f145d3839f86c62eaa1cec36303862ec21b1c4350f2a1e841ce839f0f220d8a3d0c39b17011e563468b8e8f2328e43ca879114662d442dd8b4e8f2b28d45a8804b169d1e465a7804916a11e2e67b800719f11e1e69880051a651e0e51c8d3f05ea3502215cdf7085637e23c0ce591302396a291c5231d0a14547414523947a148a21bcea3068a3a921deceab00123ab21c7c1c3176a0ef4346838f1725070e21b87810736070a3c0c68d17211dce6928a3f058e348a0fcc1f9146d0896657822519611a365c4809f1715063e5f18be50d1a1a2417c418b80f601ba05bca35031602dc0c7474d948227843ac89cc85df0afc177829e8e972094435474991f223cc52642a380020b9c1514745940e25f44b242a385460a7a250ce3d094238fa2d1c6270b4616723a1c6250c4e0ba23a0ce3d092e38fa35eca370a761af451b86bb012a0bda35eca3702721af239fca41138a2bdc4e6440986ae1022101c203146d1cf6031806703a51cee4b28ae112d91cae28a8a3c8a07140c5204727947213b417b803d0af11c961d1811307511c6e162847a8dff246448d82e88dfb28e42148043062514564f1851514811b0e51986630d861be633782f88db7108c1f546cf8ac20faa325c64b14611b3609e81f88d9706b403746c9891a123c17b46c7947210ac18e46c590e621f417c46c39466198c0fd865e8d8328fc05c80c909011afe4968a3c8d7b082410046bb83f207fc05c86b984160bda359c8e711da0be2357c977108e2592352c1d314d2075a34cc72514691a5e1628a388d2b28fc15e848d0d271214540847e8b9f0d2c2e74049809228e22e1c5330b851a462f486448d1f1d2c3a88a4c8cff28d451c85f709be172c189818b022202dc17b467d990a1ddc3c189c68ccf238446e82f88cc3211c49189648cb3207c4108a3d0caf14841bd41f3946208542c681f303f6190a32ac84710c50c5e18b8a388c9f319c63d4239995e083c65840258c9e015c01480250af228fa072c0e51465079e0f3823905d1193e20e8a388c9b1cc4369869d0e0d166e4f8859a842b28c411382150c8512962528a4a8c9328d40ca8a810a8518f6351869a8c6f1c5c38d87048c3f21bc30f463593b22932188ce6d062239ba319ca910489164e13585928c43371c1dc8dc88c3f19cc48a461d8fba09ac2c3461b81ce28ca2c5c7dd0b1518663ff880307a514061a5850081c328cc53880e08c2f0fac55783e681431b644b4409f813e028451946159b3636ba309ce03061e38122f5ce8f0bd51846519827301c1183e1ac83e68c1b1e8451b45f79472137c18b45f5912a0f9a2dec5bd1d3117ae2de8e96885710ac51c44fd8a0e2a3c27e45dd8bba19922efc247151a090a148ca310fba18a4323428f851e0a4443045dd959a199a2edc7dd0bb90abe15785da8bbb1b8c13b45db905e28f213bc70504ee1c0a2ecc6e3142225aa2ebc41d1471174e51c84d70631174631285e08b9f1434280427f850609fc38044eb8a26140a0a3c4eb028d17361bf8a9d0701172e51a84df0a8517264b48afd12cd171e39987371499171671e84911c7d148e74185231d09170e0d785088b83237c52645bd9d260d0c74a425f8b7a28ca12cc25904be1c022dfc76d0ed60ba22c7c8930b1d16f632f8ad50cc1166e4fa8a4c8b331da43b382e88b131624518459794621f7431486448b2b2acc1f441ef83de0ba22c9c1c10485164636c896e8b1f22441744195832a28d22c6ca370f422bac3cc458b8fde06d412245898c8a2b5432145878fde151a2c2c70315ba1c022c1c9ef13e629322c0c9030aff0d1c1f7457d9056277c496457b89022a8c241457994720c6c550831686370c6c51c45778eca29022bac423147104b609686af147915ce139824a8adf1f7437185688adb207443145698b5e25fc381446f947a11bc23b80c3091a0bda2b3ca3713ee1e5a2aac2ff0eba1a8434d4551827e11ea2a5ca410eba27944e3454985fe1a8436f869a8a8f) (ReplayFast.packedGroup 6 0x364a3e8c4311acd1e466a88d668f1735446b647838f161e0a3c3ccb519911e0665a8cce8ee7131c64f474b9912327a346cc89194912ae2558c7a8c3f310c62d438d871a31522e8cc4318a9133626688891b49133623c88871b2911e623c87d11afd11e621887871ad110c62e8843108f2133468d45d18ee6354a218c5d10862220c67045d18a462204665452389d2212c65b44e9898e1e4465044c7898e1e0464544c789561d2c63e44ab88da12ac634446d871a11b462b438d88760e34622430f91ee0c3c30f406f85fa01e40df806e885f224c2f382fd0ebe181c2e843458fd20d1447c898913d6285a028c42f00a10d8e1b184c687370d8c5ea839b0d1a2faa21dc363087613a45eb43118622148a44bc311112d223e4478896919738e472548c99c763922463ce391c91230e70c8e2a9183386471448bf9bce136a45ecdc51bb122ee6e18dd8917337146eb48b79b86375a45acd9b1b6122c66b98d88915f35d46c548ad897a35721e6ccd5079922ae66b83cc915332b466048a799563302452ccad1985227e6418c948017002c63944c797aa10ea1b1c4c706c62eb2263cba917810ef674e83bc89473a6c1de44699d3a3a82216ce9b1d410e761ce8c5c80170e740058c5e873f10b4623439d913e11a426384a3073e0e74608489f885a312a44ec42d18910ef674f83bc8b7b3a442de45239d02148a44bce7f0a45202673e8808912b39ec40443119cae0c42447ce550621191672986448c27394432245159c9e145226dcdf509b5134e6f984d2885737c4309842b1bf9184e3098e0891133644443cd7b0fa335943c3c7731a9d12f669084bc8973347c25c44959a3a12523c1cd1908f11dce26687830f0e345c3b98d268f0f1e1c69a47838f06350a1e6cce70799111667284448867338c219478b99be10c2266c883099a1e2c66e87d119d91e2e3c58cfa9107331c440ccb3109732743c8cc870f0331e43a5cc650957314c236c38d188110ee5f4839a871b1a341c684ab08da302c5f3843a871b0e3461a468d97a613a65d48bbc87172d041c54437967e0e2a1dec4e9077a10dc75443bd877a3ac2274c4e90d1a10dc753468d877a3aba188c3111cd61e047304311862239d2322c6451cd21e0472f4645862239ca28ac5151cce1e0472e4515862239c226dc4db0856380226dc6131c19134e269842b1bfd134e3098e0a899f133c2158dfa899f184c70344bd897a133c3b98d2e899f1e1c69e44bd8f06352a25cc4b9097a1dcc69644bd8f0e34ea25cc7831a91125624a84b90ee634aa25cc7871a7112563c18d4688f311e424a87731a5112563c38d3688f31e0c6a243cd879a11e43e88cf488f31e2c681444589b611143e88cf2888b1e2c680443389a610cc3e88cf088671e2c67f4431899e10c43e88cee88631e2c67e442d885a12f41cf8c0f092910b61c68c3887370e6c25c8479088a30321cdc38d186d0e2e219868d073610c41c5842d0f210a764f089d30a2a27640e88a4d0112020c5188511053a1912365c7a50f521eac3d382f90e921d2a2bac84b0aea0f9a35dc6bb146d179617e80970d95178617e85e50bc121fe1a28a07142d21f617e807700dd1a5e51f852f0f95173e4b584e714710bbe00082ee8a0f29041a5850d0b9e2a4c28345a385f6168a242ca3f131e1a5c242463d85fe18f242fc2fd013601ba42dc2fd0d95216617e8079069a01ba091c2ff02c204ec0914691946218ac348458785fa17422a8ca3f13ee27e42a88a368ae31f742c3454784a6151a26ec3a915460eaa0c5c2fd01320d340d9818a8013137400484210aa615c242bc06501520e9a42ac3ad14e60e9a323ca310c8e2b3c288484f848a2a1412440e181c2039233ec67d148102f618280bc8e531ca451a472f8e5e28d2282c505148121362838a4088f711ec51f479f8f3e28da3cdc79b146d1e763ce8a368f331e6451b4811800e2042396c72d1469206e000881a908b24bc51e4343868628122b5c3450ad5033e0678a309087191451846438c8628c2420c6471461188e1828622828b05040a240a3813e028a14fc001053d175600185d4907f0bfc09146d1860e1b4241ec2fd00dd034e0698a308197032c51840cd819a28c2068c0d1146100be17d802e8323064451a42dd800a0b7223bc477147911ce2398a3c88e311c451e447588ea28f223ec47d147d20ee2428a3e8907120c51f4481890228fa0afc30702bd06360c68a348d370bfc34d41fd83fa28da0ffc1ff146d08061008a36862b0c5451c4839926628f241bc935147920d61a28a16863b0c7451c4313862628e2419c9c9148120c64e68a40905f2714520482d939e2902414c9cb148120864e38a4081bf037c51944ff89fe2902332c6651465206617e85e08cd319a4519465f8cbe28ca331c6631465126600485708927124c24c8a4a902f28dc3d3858c88c31b644bf8706886b28f44c385150d7d0e7e230843517da2fbc5f28be306be205c21a8bed06be2f8c5f28bef0cea2f445ea8bbf174e0e7a40bca3101e62f3c5ea8bbf174e0e7a21ac435102e206421a8ba7073e2f045d484330d1a0e6c218838b0f2210b459f8a611681206621a8bbb177e2e9c1cf481797722efc5d3839e8ccf371c3338dc8902b28fc29d8a3f027e10e2409c40507d50a4651885af0521203e630873918c515f62be8a3c901b))) (q (q (ReplayFast.packedGroup 6 0x225e21b88968c8b10dc3224613886e184a461ca4f1185230652788c089a7267426944db933a37a426d4add949e385256bca4f1c2d2b3e315862d05d12b364808834959718ac31683ba907f04f441f4ac585c6102416183a295871f6c5524ac1947a0bdc36482ab08e12afe0b0816505c52aee51e82f70d920aa42384ab7947e04fc10046ef8c4e1bbc3754ab1847232f2361ca3302ba16d43614aaf883a0f9a553c04305c52a963fe86ed0fa50b1e1638a3e9543222c44682e8953b045c17b470b8e162b643824a99868e15142e64a959462100401880ca952332bc1118cb0951f173c51f4a8d8aca28444274a8b810614841bc4a8794821d944fb882e9227244c29d8765146d1f0e1fe87c294ff094c4274a7b87fa173233acbe50cea2f8a1cdcd9f0c420e6a53cc7e70e0529d671e840d1c7d29a61368248864b0e2c400846d0c9e12ac4078c5086470c8c1928a4a8b3f13b415d831c81a328c40668a6901a10e462d9859f072129ce03e820b03b129b651a826b027e064a535c7f514c335ac52fcd4d1aa915fe1fe857e94bb36046c187f51a9a1e4252dc79915ca1e5a1b1c7fb0ec60d8a52cc97f12f9295e2b2855d0e7d2956129855d109d294e24f8a3e8b2b16541f54a51883a0d1c1d14a4792ee25b2005c801187e291c0054a4f9c1e11547084801980e04b46044437900228e21c5c38b0b6210da4cecded1bd62674524c9031461291e1cf839c852b169c38d829510c929162db890a928728fc162836989ae11ea01cc36d06d2032a012c039004a00ba21cc439147d10364a1894105f1101e203840d1495290e0b3816912c9215615e83b310a928ee5f280f317c528be1fe83f2945b0b1420e83ac88c31cd436c8460926324c451b4a2b948227dc4c94a2993ee14f41d64945946e17fc4a24a278ce219cc5264037804a00dc0174a25830e061424145878c0a161a511ca310fce16bc2c4496192c2256c4174a2182ce287e13985de943b261c3568584943716bc4bf827904ed21fe4bd887e83c70a940f14a1990ca0a544314a17946a011451a84e5027e05941e043d98db20f620f1c2c1053d077e0f181df0c85097e519860b04bd19e6364857a80e3023c03846778cf219dc5264a1585e2284e20e83e6941f28d439886b50e5d0436086886a94170cbc17b4a058a6214221ecc7310d4e0f64565870a8e1309ac3844a038e620be2500ce451c8e17147168e3293ff0ff44ab8a3893fb38cc72049fb98c2069463149f9947e04dc247857a93d732bc3db8cb08737369c6dd8dce86c718143cb435f86c60d7c1cd49e98b6216bc06542e785d60b9c4d148579aaa35aa3a3cc610e8e318a02ac0cf0196215c02a82f693cf38f44a18e3e93c7033c02a80ca80ff01fc1db85cc8793371c1e48dc8939f28fc23f8aa1090527367108e32939701f410cc2190fed272620e89a707cd25d64ba8706938f14f42978992938b328c40bcc8519190c2e51f8d7702860c2c364883a8e5b205c51b4281946a28dc35a879f05021cb24d6c923135926ee5518480936f32bc3dd8cb08d67371c3598dc884cf1e741338796936b25fc4b248178d6a205a4d6c81d1035269e17982ed05c526960de81bf05c5268e0d881b305c5267e68982af1a2914fe29f8a3e933b37ac2078dec92e3122c4b8499b947a245c4bb86ab0af91a7634e869a933327dc305879504ce1e724c9c82915fa20ca434c7a5132504365658868810f021c2f980ca820f2f945f18107021a0bda4cbc69b05d126564ca8a3289c709d42718498932b09cc06f49938f5629324c8cdbf1ba5263e0f281db0e5d01c6038883c930b09cc384c16704850fa61fe83e883bb1c0c0ee870892fb09e44b2446188c225d656b870487a30f4417b49718912292a4afc7a905f1256613a8a4a92af0fb455483e892ab1b4c36b82e892a73234651495192fe21924a5c97f128f21945768866928b1ea43ce493986ca1c1a49ac5f1116524ce2d382e892631ea4301879c925f179c40c492d87fa0fb2495c5ad10ca079438245a18b420e42494ca370d6a1e9c3cf46638cd22b44331492792ee20ac43181df10d5247e519866d0c02199248ec51309fd246e2d7898710c51cae51888fb0b5e28c42f987e710851b563ee86d48a4b14943954807946e14ec09f8806922b0ba43738390922714bc29e882e8b1b11ec1d18141013e1632164c09f0132197a159c2b30592259a488c7d90dab1b543e9490f85560ecc1c1416f8eda1b8448585be82db05b40b784088dd716941c84135946e082409a88ee8dcf1bac37382e8921b09ac12646e18dc21b74174490b8b4e0e42484c44308820b8a22ac9271482115451f485b86b6216a113c211044e1992483ca310bde19b428d4827947a20dc41c88270d560be214bc839052e1afa47fc81f103523d63ec819f8dc61f4a0ccc199033e15122fcc5f90bc123c64f0882091df28dc1008a77040523b6371897912dd2036223880c91d70b0c14f48e98ff628da473c2a5053d1146229845105c52396041837a8d271a4c51f485b813601dc42d48e39482277c48b882091c3247c49082e891bf374c31048dd947e122c293883a91af28c40698a6b0199234e51f853b027a11ea467ca3f05ee1b2409984809113387c71844cf9c2637bc26748879b963772441c4cd1b7922066d18dbc9097368c6db47e99afa) (ReplayFast.packedGroup 6 0x97466c439d8dfe0e745448c58873b0e746374a8998c2318c6288a89189d2bd66c7835d1b19119e2338a3e8dd718b437548e191c2265a340c52513be0dfa33dc67b0d020be2577c32f147113be29284ef106123a648b8a3c849b09c412685df035223a256fca3104a62bd21f9c3f3108b100c1fb8a4a8c6328f44228aef107118be317863105d102f651c804708460c4a031c2f70d72020458e808500c602f24b1c96d15be258a5a5c56102ce09325a4ca33083e0efa5a3ca3f087213941628b45957211f256bc347083a2b5a319c633048d2d0e21189a70c2d2b5e1708ad69683268c1224b3f84e209ac3ce419f94221fec314819e967b18a43e948db8dfa0b8a2e0c2530489012e46d85c08093012c0248a329677020c0e84ac382a22b0a2dcc5b906252bae129824495af0fe41f84a6f903e246a325ca310bde19b432541a383ae29bc0ec419b8336068c2a24ac384f2168a55bccaf043e32c21c1c38114de0e0a54bc71b154125f64ef88c28a0b29042878504915325e44be48a5915222946578cb1194e326c54b8c98944b28f44f086be842721041098842933f004400b8409057e10741d148c394822084575882c918318bc31883ba90f704a409147ef86ae2aba3eacd7710f635e233fca330812107c39287d489b7136c33f449589b62302219c43309291bfe1ce8c708cff2b5c46144bd95ae389a25cc4b9133e12f46af45cb8972356a273c4b91ab1134e6f284d288cf139c51c425d84ba1fbc51844638b9619fa0aac1550dfd01b6231846700d926ee12989a3049126b63148ac2921b158412981671219078e176834f03c5239629088e492031594480453f93ee28dc29f8ab68d87056c3614999947e28e416284e708f5239e20e82e107dd061e51f8185030e26ec5124741933228da377c8471359196640e86588587110416188e68a5728c41fe852a8d9b2124377449b8b6e1b32223ce3d1c7e1d0424d42ef888e0d2415282ee90bf06fc1ad885e86c70d8c51b42a388820d5c16182a28c3f1e0c30f4b39868e28b227cc4f9146d296e52d8a36966f25fc50c4b3593ca20a2599c9f710511136226844f05c52cc63ad8820965f01141894b2d93be29024f6c82b13da22ca595c7f90eca1b52594cde309a5152e52089250a952c9e022802e964b0eec4174b1b96362902591c97f164316bc4314b1f922e277c4164b1b910a279454fc7591455264e48481e305c51bbe2db86ee8d63264c52044f984da13e234ec6b10d3928160e08a0494cb1d6454f461b9056246a28ac515118116ee58d881b1495012e02585bb1469038e51980e314ca186a031c06300ce07523daca3100fa1ed256ecdcf08572b746ef842a927724ec71f41a798c2069c63146119466011c3084085810a02ac0ea4b1d80d602940ea46bb8042006451b826d0d75280e39a8a028ec71fec3e947618ec61d8417440f78042007c5f28be3020e03dc518867514652ad60358ab49047171451f481b9aee221c6bc46ff8dfe208c40d4b1b9af235dc1998a38866f0ccc19b8a4a910f0cdc51c44cf910e133a55ac0a503a5141652084ff156a1412079c0f30d1228c256dc79d15b61e6a58cca3f091e04e44e742f5946609b4071410b85ea28e2082c971020a042c3644b118b5e1fbc3814aa382360bda036c6c903a201b40eb4a79946e32643d68ca31971293e2d78a788f9328fc26c848115462c423e3ca311776293a184cd771af2050c184832f05ee151404784dc8f83010406646b984121ae2241c5130a11045623d81150905182651e86a90d7d159e4c5898d0f81124e51b86090ed2159a078c7c70f9103be07780f10926142a3e6ccbf0f9a326465145dd8bba28ca36bc9eb136e0be224dc49b14951b3636b85a2894b28dc29d86cc894338f471f84a109492c5e04c883c962b2b5c7124b13827a273a588ca3f09b2120a24ec49d147d2a7e4fb89d0874f0ea454f83a6961f0aac17b4ad995b228f2586c09d0751172e51c8a35007e137c18b805d0b952c2e3ed85f310852c26206800305ed2b664228ad9106d2c1e09d847a94e304a40e841fd946e080453881fc94c728d40c88a6303252c1619a8a4a960725fc4314b0180660bda2a0c27b07810a2e1e9806501bd07be0e5828b03dd14c6298854110610d561fe835512ad2bfe51980eb0126038a57ac0cb00d60332579c903068e0fc2517c347083a28ba578c42915db02741d146f98cda1be2060c1d101820752572c0ef01e2292a08fc11f05ed2b8e35689790e0524463fe89109557026c42c404b809628e2545c0a500d6073a527c35f087628ec5e7499d89e60fa2480c55d11c5036606c8378917f020c545852101b32ab41bd40d781b2035c2a1489d8afe2aac3e1480191ee24045264515933a22fa267ca4f133a133a21bc4370a2910ae4ce842a8f07200444e4431933e1e0a1c5c801133e0e2c2188d6c892b267c24a452390020e2c2918cce8973267c25c48ad933e22b21cfc801073d0e76400839c899b0e2c4cf8801099a36da3e8c38b1002267c3e8477390020e2c3b944e990020e2c2744479871620044cf84791b250e361c5880107192b861c588010a463322255c801071612aa236c801071611b221dc801071610ea1afc80107160d7a263c8010716131c652489f8016227a441c801133e0e2c441488f886e223a188c4370621)) (q (ReplayFast.packedGroup 6 0x28445984c298aca157441089e51481175e08585d6984f0c1c5ad4c09981228ca612c7ad19351e1e3c384309847001433d4c21831e1f425d8c27b01bd267e25e8e348f0f2e843c340e19466027420f853b14720b144cf8b9300860bcc5d880e096c715745b14c1f9ad6303260ec10b142628e260dcbbf047232e220cc4191465300e20f8c028a0b290421f8505148113f6520852f09f9042608481049833248c2cc858707751e861dd838f1015099651b82650f41305e668844491d706c44d1840911d50b9e17385948baf175c3074c159c7a2d7c71f4c1380d201745514c1198d62f2a5c9c409172525f6520891712f914062898500981f02541024c0d9b022f4a605ca4113ca1d7c4104c0984f6104a2fdc3070cf517862fd85e086770cec10341bb8ba2193a0dcc1b903760b8a603c3591425301619082dc980702641d144a7894e38fa600c64f191d2e86327874a901335dc6bc87d510ee29322f5c8090bd51bfe5d086fe97ff355c6b54bfd868e0fba5fdcd8117a6369a5fccd77065e35e252eca5d17a520de415883697630c6c5d883a497ef1b0c00286d6977f323c5df4bf5800a063a5dfcc9914f2328c5df4bf39b762b725f8c9df13a12fbe666843297db193c6478ca297d701cc41e411f875a01a408f4be9977228c45198bcf0cea1dca026c04900990afe15f829e8953026406f44a7894e12a417b47319c7a2f0471f46a98e621aa43834be79b5236ec3108dce97c309a41e947d18fa211e437f8bdf8fea35325eec4030ad52f6e3c886fe966329044f28b3097b30eec39f4911942224425ebc09105ed2f56136824293ab275435845a98b5219bc323419f8eca067a5d3c7670d371adc34d4af58b5e25fc13b447388e628f2568c6f90c8d106657280e687eb1cd42d4870487d710641fa83ea87870f2417b8dc70786372252ecd631472355c6b58a5c8b0f17a42c346c3995e088c65845b58df21b0c2da8ad10cd113f61ac84fc923b29041a8891c95c30c1417c4ab18272057a557c40907cd22561ae8aae8eaf1d5c2c3424784c2091a267c4cf0c411fa644a85ea8d9f107c367432595622e9c19246ff95ea1fa21c5cab1174e1bfc1c54523974e2ac429148b595ea22d230acaf50c29133657a8ba715621bfc26647d1974e2ac43e84773974e2ac43b944e9974e2ac4274438d974e0e3244fcba715622b82255cba7156212aa236cba708d90d7e5d3835e8c9f2ac432744c795622e9c26348839562227a005cab10016320c64b47cd95ea2ac45d386ff110516f63e685bc8bd71f342f54bd395ea365a5e6cab119012f2e5588c7e97932bd46cc408f811e01cc41e4bc788460f9a4afc7a712bd2f1620f860e88f32ac457a8ba71ac611e25e1c23919312f065af830508192efe65d8c850e952ef64bc86e312c92ede5af847c8b67086c52545a18b6616823c0c781086514260948b6088a311442844bb592ee245c4b2490790522bec4834bb38ff61d4c47a4059808201643244bb18152016c5514427884e12625d7c5ad05f12eb651b813f11dd2eae48b8a468f9b28fc745853d1d19070e65487cc8337050429e89ce833306640cd81c28a37146c56485108447088c10f82f68a0b06d42824ab198ea06dc63b4a7d946e326c6538ab088ef35dc4398d7888e711dc53e847297531ae43fb4ba58aca15744164ba3962a38d2050c97f01412e863c88b9f8f0e10c2037c09b069a01ba53bc84b099d0eae1d58a7707592e262058b88973b1584384468597ca2f8c342868314992e6e21183ee97330d741fc83ee8f8f2e9c5198bcf0cea11b2101c6b9040510ee5d3843b0f8d2d766478ca316b92e5e2738d6e972b211c42482e897270b8c04d83a2906f28f44bb8836972304ac0e9443b88760d7c33a8bd0971f16642df8b7b146d2e362ae8aea882f105c1fb83ea97130ab445f4b7d946609b45be4aed8a762bb2587cb0f0a8a2e2417b4af1858a14ec5784b8b876e024c26e4b898d920b725c3c09d155913ee2198cb9199913de27d84f704892e161a482e29707031417b4b8188563882556c3a3155a0e92573cae7105d2dfe1cd842a90ab151442a83a901260bda219c6ff086510c637f8430888b1bfc22248ab8dfe22aa1e6c6ff07991f4637f87d088f31bfc23c4b7d9466107c1a3809d09ba0efc2a24ae795ce20b2513c9d3144d2dee13582428d2f28fc1628697017611ea5bcca3305eb027417a4b77827e121a5bac0490b6e0f02034c3ad00d20e8a5b9c52f0a7a20c25b8ca3111f616bc4214b6f94822794442883296db28cc023899496d718a43ed87d296d328f4095848f08e92d9e3f68db2902f32f43e687ad102d2d96519804701cd2d8e287852f06b206d42844b618a4207425afc49d14a60bda3a7cc610e9e318a5aec23919712c265298b0896b735dc6bc814314152d6600282f892231d6c4884b09893a2c2258ecb1d0f692d5e51b826d03fe02e40fc4369947e0da426b8b55817620ea0ebc20903ad0da61b48a3e91c3053c0a986d30d461adc47046bb814a07fa106c0910d75081e10682071495164e0b4859283fb28dc104813903f92d4e26b8a8e92e725cc4c5896e96a31d743af82e8969f35dc3628d788da31a9c3d387310da12b1e51c84e5008e0c4a483c35d105d192e518864b158e241a5a6c09d083e0e8a345ca310d1616ac32146ff99b6) (ReplayFast.packedGroup 6 0x10241f94913960a2ddc1ad891296ef158450a4b0b86561f22489c373157a28fc20e883514820e5c4608913128604ec171804507c5282e19c8a0a843f04ac10f81ce82230c5c0888312960b158463d4ad98ff61d944904ad18802239a164c2c910b12af61ab8c5e8bef0c842fb49598c2a22da41ac559180d1b3e2b086ce901b0aec23e47df8d720cc410347c9995e32c411286c304360cc458246cf8d9e28fc2278b0a8d9f284c6038a3d06ba0e5c4be8815146d1a963ef88348c371d1c3a782f88c1309844ac45f785720c720a1cc0d157a2fe40a186c3173d16a65018704872f0e5c5088a408a7323ec30d44638f9217da1cbca1118f20e5c51f4459946218a43ee827708b111763058a3683bb07745e0445994621f74568437385e2137c1b98a33017a0b1451f4449887a28fa1b9cb77146e182451886290fba0dcc2d4845d08b2112429c841d18fe290426f872b16e2022413581a910be1a9440686cf154a082c0228462912b158444a460996ee1d5c51b45a9883a2ddc51b837308aa31fc52082af09be28f44ef8ad90b522ddc3ab8a368b5328c43ee86290b52182451f853b058a04fc23e810f14a62f0400c87988a7331fc5088a40884f14e42134b77947e31fc520876506e6115421e8a3d13be2ddc63f8a1114812dde41085611129182651886090b5e191a585c41d1426102402283e288cb14ec2324373902a0dca3e4c27716151b3e3b6876b172a1f2416380db06921b3a3e4c3130092011417180010c5e05ba367c2e305f616fa232c2c516ed0dce371846514661b3c1b94465991231fc51b8b3d09be25f451e8465153631f2232cc7f148228dc6448b3d0eca1fec4908a3112fa28f420e8a3f058a322463f8a41055e137c63e856112fe119440987c910761c6c0a08913177e0d8c1dd4b3d8ac22252490c7dd167915f651e89870d4624842be4c8998fe28445204b3394821d9459946a58d4a074c0448b7098fb059c2b084be8233067417b410f8232043a59aca3d163f25e448b86be95d30e4417c483591f220d2087c10f08f92826520875b166918262d788fb147a277c4c38ad90c12218414c86f8906b28244ed883494c723ec64049fd963e290249dc0c3039d1e6617b84ed007e0c7a063ca3f1c5e17144fe40bb8176031c53142218442087417b4697947e14bc34b446398fa058c23144fd8f321e6c5748a36873324ec71e4397889613f21c4c399072e0c4a1c3c38707120c4a643c049008e197a641ca3f026e123c4e74c7d98fa0c4a640c5af12fe2e544314c7f85e215646034c7d81b60b8c0b5846298f70d745094c798abe28445204c779972111263ac7b716b2088a639ca11124624945f54c4389ce310a638ca3304e612a22d5ca310b5619bc420491d946218b448e4c678876319a637c60b0f3931b604282f698d7361445a4be9977228c45198bcf17d219d4267cb9f0f5a0cfa266c4cd099d31a619f87730f5a2e7a633c61f1821001e40480070b753196415886298bf0bb415f430596b60c145a74c5d87ee25c262dc40111cd315e5ad89cb0b75315651c8d630fea307a629c41f1139313604582e28b83268c2e04c4b8dae000c3614bdd81321372306c51d17b911a62ff860c877b11a41de4c4981260392275c35909d530963c08c25086513ae20f84ea8a47056c29144d39b9e134a623c6f90a3527ae4f5818e984f172c6b74997984e2d3a49ac8d512691b9e373899695a72b4c3064b0d8bde235445945c38a260d2c2e14b0b8d8a218255ecd631472355c5c68d6b1a9a1fd460644eb8a662c32251c1b509d510b621684a289d70d2c2754a7994f22fba48eca3111f616945854437923a2af421b44ff957a13fa622c35f0ba1310e6b788899b0a2f3221bc35109d50c467118e331c8e184c188842d086e128a3a9cb9f0f1517ae3a98b6a886f17ac21b8e411c86171470d8888988335345c64c1b990a32343468c1a987b37046e94bc980761b225c6c78b17a6358c3c8433f990a13a45cf8bc308610cee103833f067516ce6578cb1044a16ca584ce3d161238fa307c41d0c1d067e3ee819e91c306d45c648ab82ae1d9c470487b888606c443d44b9915612e21e6c3cd097122b645588ac8b7b0f3445644698b7a11a2216c5bd085922d65e488b498472f246d64bcd979236aa1cec39d179911166698444979731b45e54bbf8a7a28fa5c7c1b7171d12a62548a328a03140452045a98b5228c2483c90714812d8e21f8b6295870534561490d876e14ec1a3841d012a0b141d7415582a205523abc1a912191bbe2f387568a37146c518469d8da61a720f1c44103c515ee2bd8a3e8693222c37742c386920b0a5aecb5d177d2f865198ae517c2292a5f5c59d172a259a44fcbe517c6308c08345b5825a30e215ac5b516850a7e15a829e8bcb01ec2f2408b81162faa218c89f0861129e2538e3c98771fe43a987d283f307e40338200985b32e43c04b5d985a2d722dac0970fe50cee19d86b88a4728cc0ae85b48867148c21947bf8f7e0be2585cb0b146130e651e897710561afa61bc3fd09e6255a61ac6010c4530ce327868c8c0f0b8436d45dd8c0e1772618c10b07dd2f4e6c18bd2985f1b244e74c2d984a32e2114c2291165304e60983ac959b0d1c4bdc3f907dd1fae503897b0fd62b3207ecbe501fa2f8a2fdcbe517c617ec0834c2b9482)))) (q (q (ReplayFast.packedGroup 6 0x21be4c3886e97270bc430744f18a4a13c44184b83947210a41628ac696ef28f43568979052d197e5188253019d167e2cf82f688bb28cc138826b08ba197a5b9c347141121be4378a3c96e3094c4d1824a8c8f369c3234b5d885618846e74b579482245c3a6450393ee2d5a27fca4109fe140a5abc885122e2fc25aac141027e1e5a56dca11077622f253ec53b172509ee13d8047032d21ae53e886a91a700dc1714841947e0b1446943e390820f8a35eca37004200640d486bc837710ec0dd4a738352094c5394ab18a422ac24dbc2c50749245651e8b69153605aa438c46709ae258a429c239136e28da428c2e90b6e24522d4c39d187e0e7a262c851104a214c2d444af895e10ca255c4ab0989004600888708287050c51c47f3835a1fca4d6c75b13590f460ab83d08dd7053437548eb91d628f22a6c2f10a99119627284648bef17dc51c416b82d628f221bc4371481128e2518a408bd71fec2f54ad3948220c457c882093bb2b6c51b4989946e2b4c3cf447384e211ca352c9890d491eee3dd8c748fd727743f543c98792371a5a6c01d003204625a4c023003e04621d2c53b0749289e2a283aa8fe7026c3f943d592fe1b642e44313922e23a207fc0ff005a0f52029c31d00a60c4a2f1ca33013a2d22245c5e30915118e2318a4093b327645134b4b88ce25aa59ec4ed063518d60c9804f17050c6e51c831b14ce0c72166c82f104219cc33882cd0c69236612e87dd04910c3e46c8905061d26b650889ac93270eec48b8a3f05f6264c51e4b3b947e20ec54184809667020c472837b166328f448b85108bb725fc2d785da964f16741748b950c5e242a585ce4d14720bc42b0841d0be90f4613c897f16150f266e483c907a12c3615688e490830bc451c410994620ba45ca87430b4a286437c8840820b00fc2a14103820a042408186c896171a845274ae58ac22b92582ca330846011c1454ae585e22f1a564c3fd00f20dea558c08103a529f656488668dd721242ce86ea94930a942384a258bda188a027c193009e0f02504c081076e0dfa4fdc3fd173527ae0a083c09227244c52049b580f22c5a21ac5210869265648b8bbc8407080c51b491396662bec54348eb8d5a278441c43e3947210741f148bd8dc626d2323cdc1117a1454463888f077a1fa43098e451c6a2c5459486211ba514462928513106113ae0ac815b0d890efe323851110820224202837a822728cc20f8359146e09b45a684eb013a0efc0898b5705ed23a64bb873a8377313c51a8c3f101e06ea44acb5508f521ce1298513036a2cea237c1b50a2603021b9cc6913d62e7a1b4ca3f06e60bda1a0ca3f058a0da2154ca3d05ee0aa4237433d9ba210aa19dc20904160cec19e834105ed081e195820690df1ab451243c7946603ac6244397872e21bc1e34065815201941d447558eaa1a6a438cabf164d205e6468a7d1952205a41bc739033a28d241ac10b0c2d1ebe02483e28f0321cc43046cf8a760eba32dc40915d9193e364860d85ee1ae455845fd94720b1420e8ac70132269a2d9c41d058a01a22a9c837147915360858bb48a7b047c36488e916e5131621d878318b2304464784c716ba10ca261c97912c91306519842316d912fe47d8b0c89772ce420e834706e20fc2257c4e9184910c664d8430812f28cc04b8bb0895b28c447d8690891717f440c4405880a2922244c07b107904666308c63101e28d44fd811888e7027c32d80de88c71d944174449836629fa0d2c1a50e090f4e51f89090d2509a62a78557149503e651986c912e200ec13480f907a510ce21d878318b230442e8864f18363214274843317861e0220bc019003600743934155972a055417443f3956e227a004c2f100110e5e4348871078d09de4c38c6481db282c15d831480130e5c41a800901da115444a8b3081db09dc51f883500121b3c1cb84df0e5603b40048277072e2ecc40a8a3681db28cc023827308522c14504853d190628cc51f828b07a603b428583738d920aec41d427784ee28c441a8a4100120e5c59e8acb166109f651888fb0b5e190a13bca3f106a0024367839704ee20d45208009072e2c144608b3084ef28cc59e8423141214f464186950a1618420f0c41d007e0114204811e82d704ac247847081a704b4383406d80ee034a004c6e300da00240f0806d146609cc21186cf02d62bfc13b8b6483c31b3c2248a310fba28cc211804716e216bc47d85ef0c8e078426f8c7c84ef03b402384df147e10f416286c913f2237441d831f0a1614d41968ae483c3260426282770e0a078417c882508c5096e51b813f0f5d01b63678a3f087a2054036416b8986153412d860c80db1b3c51f843d001220d4520839706e6137c51b87fb0eca31f437187d304ba05ac01f804511d601b40c38b4a82d710741f140098d9e11244898a33008e302400441638b5e1c12004c913001103be58585b2801328fc41a8a41146e1d945198423008e1b3c1cb84df02d628fc41a8a41146e1d9451984230d9e0e5c1b984df167a238c0b180ef147e28cc21180470d9e137c26084c3095a105c16288dd17c209f400440ef897e11cc2a68553091e03bc308416b94622b2c4ca86110e7e019429e8c830d2a0b1417b805b063d002629a800882c728cc211804702d6058c25d84af08e61224246848f0916142c1e9826904fa) (q (ReplayFast.packedGroup 6 0x1f86519848d091e142c20f80e715fe2f221d4c0190042018a0ddc1bb0e9507fe51b8095075207fa3ebc7d70fc229321b5c36d06d6074242ec05305ed208608f883a902328fc15d848d16751f8e4578d631add174621d85d08cd704fc1e0432b86560c7a0edca1910ca0be443a887903b6293416c866a8a8328d409f85408f7f179c2c4478998b230423c2c9a713f50a9e011801d054d1dc615e8a3e8edf10fc50247498806317217aca33083e0bd2231ca411422118a39ac5af166d141e520852f087e141a2eac7350ba91c0e3ff860b14b51c066538cbc8dc3014c08f46d1866a0c520b1c97f02c51a6e07e8bf68d071ad436843a980ce02ac1d4441b88360ec41d5467b85a20dfa332c35d0696241a331c6e115b1197e3a78ae08c8f0d1c5134633942226522fbc41d0bed1806178827e8be31d9441845d98a4a020c1bd455392f21762153c545054e3012252ca3d13be154a241c4a515890d8e297848283ef2efc0a081f706c516d62c188cc841b083451b459794720b0456343c1878228d22c9ca111481164601e83148adb28d40238567946a04ec1e0c4e5078114b62d787008a53179c5ca41ed8bde07b227bc1d503b214942da44ef972a259225dc14114cd12ce5ca831288a328e46b18b5b11610e965198673120a19921c3c66314650c864ba8a4085af0c84193806283af04ac0eb42d58b5e165a169ca3905c22cf2168cbbf09dd0b3e31a88ee85971b8c49042b191f615b2150c9870d5a293a14fc92b05f10a662868038852703dc3a38bf502310a1673b864684ff10745794277868e243a114c5af0e050846150829e83db19b446a8c3483cb04a441f41558a5e1142086c10b1705021e4aa869a807314bc294402d8f3e08443cb402b825a1612013c82b08ae1ab44f08917126e009c0db875b0eb21d7c3ae8a37172a04340aa802b13c21ab422b882b122e24dc01381b70eb61d7c3ae8759146e04345318a31172a0b1c149802d03da1d6c3af875d172a00b45188759146e06dc2d885ad1472021c47e895704a616c401c408793c2245c3568c39105624dc51f8491005a28c422b82d1126a0be4142828304a618cc427824914d2235c13f8a3504e228cc4b4808703ca159a043c9ed07fa021a0f6c27704a623f44278a69146a28cc57183c90d521dc43b788d50c02188c33d865f06da07b20aac1550e3623f40168a3912ae0d1a0f2c7e30d062042015c9e10d5a115c4158917126e009c0db875b0ebe1d743ac8a37021a298c5188b95187207940168299004e1d6c3af875d172a278435684571056245c49b81b70eb228dc086802d14c628c40f2802b00020d5c5a8871b11fa07b2015c82b13c21ab448b8937058e30e4114802b15d50a660aa871b04a623f431982490b2a28fc51c82c505da00aa0f6c957147100b62b08565176900ae51a8917147e124429d827f12d2119c2428a3908fa02bc20e81ed14fa0e8c1d2802d00560e1a13fca3f087a12cc59d422984a609220f2c75b0ebe1d745ca8759146e06dc5ce8bb504a62a32086cb95122e30e437286d906ca055451a82c704d6090c5ce8565174a258c5df8467147e124409f847c804f278448b8457021a2404013895d0bae2082013c9e1122e043422b890103ca08a44198bbf147e09fc5ca82ff1472042c35688350976108c58d8a33146e1cac1f4899d149e094c01c80270c6509fe4f089170d5a30e4415893708ae042c51c8901045220cc51f8491177e079417e88350976108c58d8a33146e1cac21783e904a600e4319802709e62424589422988ae24042eb41e5922e115c2eb8c2a821b14e4518810d11fa0ac408688f311f223f44f084570a7228c416a882b0d5a245c49b885d059608a40f28a39122e115c35689e104fe1ab43f1870084ff293416789d1106628442b2895704a624e427b422990561ab449b82cb10ba0a6447988f9146208a413f86ad0be21e143f18a4d12020b3c419835113fd09fe17c893d0e921f8c13f42b1928e094c4f4808284530b2c14c82d3050a1efc3a4410d93c2115c29c82d510561ab448b8937124e3194086829905620a1417c85f104510ac641589e10d5a245c49b84570562022451883fd04a627a216ac917141a274441089f505ae28dc52388ed12de16442ac859314690b461a282d510fd0ac616588b30f0a0b44158852c88af22344458ad5122e115c45485650f1228e41aa48eb87fa27a23c7c13b0af51e2622b8a310a721e241708a388f13222c56a888d122e115c454856506ba0f9c20e8a3888af222c22b884916a1115e1ae84570aca307222bc10b1116223456a827912f2245c35689e112d6119c51c8a5311d628dc0a0835d110a107448b8c7b14ae28fc5df87890f1e30e4162858d08ae11f2529c88b111a09e448b863d172923ae085835d110a2b54445888d04f205044bc8917147210744b5846713c228fc29d82c50b66266423e8053157214f452988ea97c3268c5754ad58ac20d7450a8a388e5728c439587e70be62b5413e4bc38b5e28725d7cbaf07910046018801094cf28d40c98a6703292b863a38ae1023129560da8a548ec71d943b14bb18dc61b641b28b7b146915ae36c83650dc628d4135824a84af095c2b54975922e2ec21e4c6d9140625d2001c66700060f225dec13705ed2a661fe8a989767027c52d4bb193c22b4a5cdc3bb1481) (ReplayFast.packedGroup 6 0x31d620e82f10c2d00b601682f898df30cc6034c678f22369a632ca110641317e43489889307260c3824c099936302451b4c5d98ba1eb463b4c5d98022aaa04bc09705c5316671e8e3f073224fc40040619466108c03089a6940b0d442868a0490d70abc156886a98ab303452d406180c2037a626c6e312fe28444b34a2187762882624cc8306d130d6239892e9857309c5314c258e8e063a5e5cd5517950a4e60082930c3d308e32f8c00981330046044a2f980230ca254ca6b09521fec51e8a3701f628e2254c4a9147d03ee51f853b145d03e651986c901f603e260ec0f716b529ae356856e8e430bc454444a9809209c4519841f09521c8453584a1157d306e56588bc9823269c509484d8a5e10fc4264bcb924e2f2a2cbc6ad0b2d29ae51c86dd0781274639f85e513a1271651b8c990eb227123c3ca37193608e43c3400380063882531c88914d6298a604cca3180f08e427d45ad990a2c4a071c5ad08c102465198a370122038a602cc5518812fd66d98dba875f15141a383ae9243289c6428816853f23e414f46bb9aaa24821fac97f07e91406024850081c71aec0714b21946609cc5b246438aba057a0fdc64303f627720ffca3101e617b432141c18b9a29ec2028b211461044e51b81c11466044c136841f03fd2f5e6ab878a970b0d345c2493b819224ea579c4e515e523c64788a40840728dc5eb820297e338f449f8e3e97cf36cc5f34b5b96b628e2543ca4111222a1a5f7cbc911692f4e51f848f027211f25c3c2c50a7610a45c34b91988a2e82104c20917212f3632f8ba09797298c5e4cd631ad52f0e18c8aa906292e965ca8ada914322846cf4b3d80220b8a59dca330086104a244c09b069a122258bc2b105d12ad651f82c509ae0bc421e8ab5162e1b2420e8052966f305c5cb4b17947e2432036ca3104a601b22cbc9870451128651c8017002a269c2cb40f5894e03d42504a89821622f221dc43b18222f2c54485d082bf09cc1214131906e04c40af48eb810623aa2a1c6090a852c4e61984fb121e2c3611c8474800710ac0018dce95e728d40238273016d23961fe88e495d730fc1cf4ae7987e1742571ca33179e19d41c64ae1987e0d7a56ac10b07dd2b1e1fe8ac6959b10741708acc958f10145114ac5987e1d2a2fbca3905c217da26fc46709be25aa55aca3f09ae2cea280c0470d310cd6520852f0a01081e10383350d711f7e60b88f2840f081c3ef4a9b8fce2f0a208c5d11741064e0238410807728d40c98543026e00ec2a2447599322e82238c475153611c2555ca37193608e46518c76945f28bc51f435f86be30445e58a8918892a0652388ae94d330fc4078c66910730fc30f487f910621fa1e6c68d10a2229451383cc94c7361c5e64a5b9b0e308a45acd8711691f8e6c28c228b97172c3f149278b9635c2273c4e70fc524862738d70888b32ec222490f99762fba2d4c5a9192123a62d48c92801716a4005439d873a3242428c39d19251a361ce800a864b0c94346474b864a1d2a30fc325191d10ee21d861e8f0710ec3c1435f86be187a353c1750d4d1dae2e7892089ef1fdc27b459f8b3e28e236eca8114720f7409d89a68da71b743b5462f924e2902257c62f10a112ae25584ae8aab1b4c2aa48cd85e2243a437c2f111d113e651b809d09f117664668a408753007c1d441e593be17620d5c1ab03c90a661a582988aa7245c2a9445d90de28f2172c27308b900461728010936b0d344da44b1821612c2529cae7148129261ad8b168b0f22342c342a785720a9a375c1510dd50f460a983d0898f28cc5e88a3b098d1a9e50186a70e1924465508c288ec72844460876290ff229443f4777918224423bac7770eea16121e6cc17079921fe43f83cc948f0d7c3c14a2f827e2d1a513ca3719321eb43804a218b1e2a1a4e1c5a9190a002c64888a48bcb179451c443189d210c22f2c9c3137a2234445855d1726183c0858a588963119c25885c8842728c410985db0e6a0be225fc88513be20ac25f44cf86a6179204bca330846025a072cab501c910c62678430812f28cc023809693f7042c4fd8a388ab30d642ac8a1493e3107c3e149ed949228f229bca33008e3022046c41d0afe2aac4d3407580ea02341a981bf1079126629b849893ab008400c82530d7201f40d487f6913b107444e403986b200e2381c703146d084e51885af042526de71e8e3f1282127432f4951972a25424bac08316c125be2048c4c815328cc04e842901c602a44db479197a6358c3c8495d89c2126249ecb9f12732d343a78bf68817102c5864541946a011c2728540926f13941ee4935946e1ffc35b87949243259408583dc8b0f1da42c3465780f6195a225c44b0ab624d22eec5dd146511fe51f8139091e11fa3b5c76b0ffa248249ac1b506c5249e4fb8599105d243e2b08a2e8ac710b42b183bc920f119c02483dc8ee32b3c59545558d6e15521d6c54505ee1dc41d647b782160fba107c7b7041e28da1b1c34b06c5240604f84c091f323ec39a48f39ac628e43f188b117be139a474c10b11d123be4d3805291db0f7451f48d7865a081a1eeca39083a0f7243ec9a310f922fe58688bf055e2c0a46ac9f718dd23364f889d49167158451045979472108c2cb48af946a313c407878890ff205c60b465592ee207c32a4879957e2dea43ac40512ad))) (q (q (ReplayFast.packedGroup 6 0xf5430c86830dba0c544c58469175e0d6c362815d0d961632528ca3f09ca0b1420e8439107604ec0f086dd062a19241ad8c128e9315942b08c2914a22592123c0df147215440c082470f6a205451b8a410eb228fc16289e50bbe09d4224887b134e165463d8749138e1a4a5b2c2f30811294637286df154117367268a008acf25fc44c889b0e35154651c881507fa1c8c3da8a410b9a28e451f84e513f22d6c16285c5122e38747178afd127e353406f8cc5187e0e7c64c8a370f5a1a342de88cd1c9a0d1c20e8ad50c42367c0c08ddb12ae15fc2ab854f1ac6114430a85670db20f5438c85511b6622dc28a88c7111e0ef43f486131c8a2e8c594899111122e5c60b8a2710a210ec3818bba8acf0ff43918b5b09ca171406f88cd1c9a18846cf839f0f6a33146288567179e0d7c622885114a2289c53c8c171aaa2f2c5b247038fce058a2a8c5510e052d966b58b0f9172303428a8b0e8b9b24fc6a680df198a30fc1cf8c99146e1eb434685bd0f6a29043ac8a39119a39341fe8347083a2b5439186211b3e25fc0c08ddb12ae15fc2b285570a9e2d9439d8a3f1c5e119c62885c513f22d6c6b184510c2a159c5e7835f188a21445288a2714f2305c6aa8bcb1ad622e460685cc8acf09cc02385669713290451b87590f5a32646a68c8d14f235545e588b917422e7c62085cd9b4e30f459484db118e223c1de87e90c2639145d1899f1c3a2b741908bf48acf0d1c1fe81050ace173403c89a696cb15842b28962927f1ed452084011712279451c841d00220b8440a8a370eb20fbc51f835d0812271c49f407193460b8c2048070961f231c6d3888f187a2fc215ec2bd161d1c8e1a3807e80eb01d417b44c989920f2a381c7030e3e1c8c5d984c0963f09cc2b64a9f92fe2e5439d4251912622445ca8a58848f094412347038e3e1c0a54ccd550ec61f645e44a97855e0ab451e86ad13c22c7a498ca330a162d9242cc8b7126119e654f8a40830306040858a39083a15fa0c0c16702ca05840b487b514822ed44bf816902ce1ed452085c908ce05840b284091472107462d8c8b0aae153c2b2823b045628fc40a89f914860b1451b89250eb221644f2818105fa01c41dd85a7128e282c18a803f02fe19e20c0ca3f058a10740b0816508122afc4d38abd126e0fbc157818111fa2a5c4e34859947e0b144fc841d02c2059420483fd03c62afc42c807914f62a641c9803f0d26040c18a805701a9322e06f816102ca102451c8a130892269a5daca3d176a159461b8a3897e30ef45948bf096031fa41de4a5598c2318c0d3811903420f2a04bca391466128404b4487826e123c24347b581be2952188c8cb0621034606887b51601322601f8544820b0664082854499072f6c44049eb987e10ea31ece4d0c250f3e4f5863c830305fc0c0847a87970f2c1e78a4a98e325fc1e440039c5e28fc7228e471c7a38fc4f38e33093e000a498c51518e1066e4c48931091e066a63fc621189322e461e8495189131f64638c2a9847223c6114c79917230f45e44b93987e0d7a500c8cb172522ee71084bd1176280458ac88f16292fc65d18bf098e3264462448df9112298c5f388de9893231c5948c2b911e2e8c611c3bd17e339144644bcd93222f2628a8b29176f231c5d18b93911e391458ac42d1193184c3f444bd897a2322579c4bd1c6d265658a88c891772c5471b48a79b7e22ea346c68d114d229634688a48017002c452488f9cee223a44bce77112d1fa673b87e89033022440c4405880a15941f648d7932a28fa206c40d147921365df8bb68d4f0624353455b8ab62e4a149c35f052511a62348a368cd719ac51a4489909a2902103c8d7040d054e5798a34810f054c0ab8086804f25e4013447188e228f20d6c1ad09110c9630f83248357110c0d54011801a00425b6cc2b1471187e21d861e96d7094c4754a898e721c124bdca3f09ca312233bc615117111de23b8da687af0b844bd41938ac231d206fc0df0ac231d451c40998132064a1ccc39917e20f5c33b4a5198022d34502c0831531265617b82bd104124fe09d843892332f345cf48df984629e23f0c7470e9e24fa3eccdb30fb1119636484648d5f246435747d991be128c6df47639b6622dc31044a39792296a1d3c39917e2293206fc0df148228fc297855d0945077620f83ec81bf284406f8a390fb21b8c20e8a3f01f6205427282c5027e14ec51e845508fa27842a686ad12f2014c0ee8838812b02541db83a6821b027c52840f18aba281206fca39146e284451f87631466043451f86e3147228dc3ad8a111466011c21480df03c631c45b68abf12fe1dac56588f501e217f206fca39146609cc2148047147e139451880df01320d1c3f0878f0f09043651e810d13291d8e37187d90eb628443fd8b6b0ec628c45448adb883a15fa375c6eb15b51e3e51f84430f1d234e4d388d298771bb461d42c385860b8a5c0c35906ba230a42ac347083e21521cdc39b1701083e658820f195d3196011802116b52fe60ac815b169d2f9e0c18189169d117e00c801b16b5116e22f845b15912d66520875b18c924fe5ac81188f173534620878b14b510ae5f3842a8cef38f471f839914ea24fc33b44698f5211a2413cb49113d11de606879108ee2fe432f8c68881b10344134937926e28e25c8cc3f0e8e2e42502c43f1409) (ReplayFast.packedGroup 6 0x44c6628c85177210846468c4f146a203c0ae8a35177228e451880650cea044c51f880f147a2d8c3c18c85073a1084662887f102e305c4798d63189e309c0a58c3f0bc610c45e78b8682bb2c4c61f85d0829731ac5f787f514bd044e5188065146a02a63fe8a1105961db436986cd174902462c38bd880cb358c7268a39190a2ee42108c8d0f060e7440b8c4f146a28cc5e880a9198a21fc60b88f30122019464c880f02262b5c6a68c3f172e174407a8bef1626355a089ca351c9a02a40328a3f101e28f45b18c991772321451c80910f060e742108817198a305c5198bd1191a313c61f85d11626178c07acc85177217445d0815d1461028620e861702160282032ca3900ca28f2048c783073a1084662887f102e305c4798a331bb6358c70e8a3d191a313c51a8a371936120c11c81a905ea174c1368ca31c5a13ec61f8249184e203c2e8824f04aa1e1c52e8d5709462fbc048831106b214cc0894091946e28cc25380f50122052c21340a9946628e451a8a310dda284433f8a3f165618ac5658721178e0b1454f897f05fe2d4c37e840880cb28cc2e9826d167628fc29d80650152110c09e8c2e8cff28e42418a3e8bc738746d98d63184e355c52e84a3114e1f6424a8ddb1652393404a4483946610a41628a37035214ec576826d013a0d6c59d848286931b341a482e883fb07f42f1464598ee2c3422246199b5231222f1c20d16b50fb670d83ec882330fc4078410862336cc3ec88a7179108165948db314ee388c579876309b60c4209cce2315e60c42032ca3304da06a429d841f16f2174c04e840900ca1c9435c8205027219fa25ece2109790cf66d987631096145419e88ba8ba728cc13685e282ab144c0da81548ac71664515445b9bb628f42e28e1d16c62a621b9c20b156105761b9815d08b515461dd862e8a8719d423c453d990a26dc53a8ba110a62e7a001cadd0006267c70d84911401000e7108af30932000c58a45319b4e111a28dc003119112f657984b7897a308a25ac9790db225aa188c311147d0cc67228330893338bc46543119c5e0c420eec34703b9125e336851a8663225c72083308923171451f435386a6195a234cddb1791116e6428b9f0d3610c2223c62118f110863c188ae857b0af417b42ef948227dc177440f948227dc5b743ed947e38bc2238c7c86c3269c20e83ee85df221441442d192fe09e43b542a79c660ef472388c8848f28cc1398b048487393408a40af815e0ef2100c97f1482259452986df04a1060621786cd077504566d9862110b1031e52089f70b1e294a04ace2f012a28fa057c7e91c42184c7198e46812b28f470e85c5176d01e651c807902162b6a03cc0790f6a290451e89e10d5a2cd440f8a3f015e04fc06f826b022a11544bc8839147213940c08a43018e2b4c47888310a620d741628095109a00fc027819706c2017425b85d2818f11540db875f048612d445440af947202bc0858ada815f28dc03c8a3d12f2045422a8181148628e451f87b5148227843ac8ad3058a1d345df86ad166a230c144835d107213944668a2d07fa16cc20e8a590e760fb42bf82fd0aae153c4d38199015e064401f884c80f328e403c80fb146d01e63da8a4100f2279408a8a3f087a28e40c084550eb2230c4e8888d11162efc5a3814114b215245ca407980f2042c56d8a3880f328e407d8078816f10842ab849880f3358c08a8a3f087a28e40c08455187e1ed45208a370eb201e451f811503021ed41234079858a10741a382a70402353422d897f1c3a1cec52183fd0e460d1c03c8a7b0766046462883b1076a003420e8db31b3e28fc2728ddb0f8615fc063854f1aee206c184830d0c1202da153c34707fa1c8c51c841d147e0b1408a8ab90882110c272818108aa1ed452082e1167a0a9c54b8799159204dc1688b46848f29043ac8455064227dc51e8a53087a224c4488a588403110c2728909134e2cba0c0c56514720ff41a38956822b037c0c08115146e09ac2a34115848e28f43da8a41022a0ff41ae82ef147e245c4bc89e10d5a20e40c087590e9a2b4c5df8a39058a13941aa88cd087228b420e883b112a155c2a7813b076a0ec40cc87b7092e07841898542822b0bbc1238a3d03021ed4520891711e206dc5298bbf01be27844618a3704d628fc09f81f904021d743af8b9d1472139408a8a9f0c690bbe2b2834713fd031e51f85c51c5e18841cf8a370f5a326434680df198a16f44588615116e145446387b50f1221445138c17172e22244c88b291746391444b83bd0fd2184c3228e4d018e0bbc7108add1b76369c6068d6b1aaa29e46008c4510f6268c5e789b505c50f9648b84c2866319143f48562848f091c2a785570f6a154451c8815146e2c6c5208759147e13944fc82c5083a27942bf810b07ca103c13083310f6a290449f897f0aa228e440a8a370eb2091c20e8a3f09ca0b144fc8b1b0aca15fc0858749124a103c1f282ed05e6279455085a710f601c44a38a0b062a00fc29e81868663271c21c8695107601a40c282f712e20cc418a440f81be091c2b0854f0aae1ed42a88a39102a28dc58d8a410eb228fc27289f9058a10744f2893f12fe06043a4892508d210744bf8a4106ba2a8417d85a716e22af417682af07de103c4314469938e1ac421c8695107629444fa8141027624c40f084910206)) (q (ReplayFast.packedGroup 6 0x157452040f58e76212431740f381e628fc51c816b146228e40328a3f041203cc6ed8a33146a108c2ae85651c5e2ee43c18c85073a108440b88a5101e32346278c3f0ba230cc32284b911e6358c4bf85af1c9a28f42e28e1d146e32641a38621159a35345cb80f5198a1f74117823f084e00ac5b0837515a903d66a68bb90ba2358c5e88a33190a03d458983491aae29740a58da90f16312212fc5210846105c15683d706da0d9c072820b06761ae436482bb05b905ae51984cf04da06a42118a3d058a174c29d809d16760ebc484816a81e728f451f85071b3e2ee43c18c85073a108440b88a5146a203c6468c4f187e174461986450972019410488f30c2a25fc51885af1466393451e8a3f0b8a387451c85650aba078c2a785570846097c0d484cf01e633143ee822f048200ac0d581a3134e0a1417140f39bb638bc5dc85d11b3e358c5e88a33190a31bc6138a6318fe369c52e833f17ca2f8c07b80f3132e30346b58d55159a353212fca31146a28e40328a3f041228cc6ed8a3d03c6157436c85651c5e25fc3308d9f17721e0c642839d0842205c452880f191a313c61f85d11866191425c88f30c2a16bc72685c51c3a28dc12f8cc5084e1f74595822f047e042c0158acb159e2d8454782ff00f60b1446d4285840e010c2bc425f993228dc5dc85d11b3e358c5e88a33190a2c4c07a8c2714c6297414242098ac201920f6cb8d181a097c0f6833e82d728f4290816b06ee08221a4cbd1069228ca12fcd4d1aaa35ac12f40659472019463a44bd85e2116a253c70f03e5116e211861688271b345ca8b1684bf097c620434981ea0952194cd77193209b4186841284bf303460e843084ab32145dc8a3117b609545f38307156e30820f6c30717ce063a0e9cae502da2f520b7c5c713062932098c423058a196a032ca3d00ca141451f40e583a61fdc12e802a80cb28f451f8b6317721e0c642839d0842205c4528c8d03da326465180e502de111425c8a35146204c447980651b3e18545198ddb1ac628f451f85c51c9a3874627880f033e33144878b6d1c5e111c6d38a5d187e2fa2032ca3500ca04c40f680e514660ffc5188a3914661b342c382e9103a0d241638b9511f61ffc4bf85af07aa3204436846705c20ca436386e904bd0ffe3b3893481cb28fc51e8b6301c909566428bdb18ca117c5ad86c304a9039651e8a3f0b8a32145dc8421191a07b464c8ca3146a28c40988e4d1c3a28e43c1839d102e22946ed8423035e111425c84a717721e0c642839d0842205c4528c8d03da326465181af088a12e461f8a350db2203c51c8423146204c46ed8a3d147e171403289f71c9a387462787ed110a0ffc662890f0b9625fc2d788fb1ac6309c0a5845b1a9a35546b581430946148430b81e3106a0bcc25882b110c6268c4518e2f0ac631e43668da917a203d4162818b17b62d0c4848d7718ca117c09488cf061a1cf407244a79b3e185c08582e11a9a139c6b18615172e38bc2138cc5121e35546b58411028614c2244c6d90fca1ccc0b1445b8c0e0fe2213ca1118362caa208c88914c6319422f86c309f50856138850083db06a451e81ed0a1e00e451f41ed9bb608e451a8a310262393470e8a3d14722ee43c18c85073a108440b8c4f147e17140f68d9f042a28f451f8a35035228e421182b50c2e110c0d586f112fe12c4420421594662f3c33a8d63187e203c0cf832509d212ac6628c77173e309c531887f11e629740a58da71c5e111a0f6ca3d147e17146ed8a35146204c40d4806513ee393470e8a39190a2ee42108c8d0f060e7440b8c4f0fda221447d81ed146a28e40328131146227dc44283ff03522f5410a8467056a02c44204215947228d44bf86d90846172441a41ed94662f3c11286750d9a358c60c8463198a21fc60b88f3101e16bc5898c27029630fc2188d5714ba128c7178c791b52148456b890d1a9a2f6c5ad899703ae07b412e821487ff28445958acb08c504c65dc8c85193628dc11c8421191a328c0988c2d035f313c2088a3482df2ee40dd4131946e04c40d78a3d0a1e00e451f4131947232145dc8421191a1e0c1ce88171556229425c85cb146a358c613814b02de33144078e4d1c3a28f46278ddb05ea1e1c6ab8a5d09460ffc51a880f190a1e1c6b18a310b5e25fc36c8a370472326c51e8a39189e2ee451f84271b5230fc0988d4d05c20fe436d8a33179e19d43e84427947a171470e8ddb00ca1fb47268e2f18f10ffe6cf8da7147e17147178446826330fc51b81a90472326c5188bdb18ca117c35c83eb04da083415a88d916b61b2409481310e090fae5dc8a3114662f3c2a1431191722b7428a84bc85eb2ee461f85d082df28d436c8a39146228443ee897f0b5e02a40b186611466108c41a83d5117a18dc3898acb02de1b5212ac0f708f109264cb820d946e09b40d4801f004208345418202844b2ee45718a3082272f945f180f70d12265a032c065147a29042878359091228fa032cc85177210846468113198a019464c8ca3044a06ec4874225946a019451b8c99147e2ee43c18c85073a10840898cc510fe205c60b88f31ac628e46278c270296203c61f85d11742092452e8143173e2fa46b58caf196208945488ab71aaa086c6a682e10e4e0fac30385f707fe1342124cc271c9a2b5c6a68e2f08b505764448bcc80cb) (ReplayFast.packedGroup 6 0x20451e40638352018a040c97f083a20d404040f3808628e451e8a3f03c6367c5dc8783190a03946a68cc50b7a0e7451882c30cea0ddc5e78b93102e305c479861510f617146b18e1d187e0d9c1928b6d01e6010c51e8a3f078a0eda079cdb30ec60b145b1841d0c42264424a822b049e29f464c874b053e369c6dd84d3132a05ac2b08e4d01e505ae0218a3f049e0d1c51c841d14620ddc5e78cc51a9a20d443a8b23055e36cc3108991068e28e420e8a3d147e2d8c1628bb9190a28c41618675064a078c6cf878301ca16f41ce80431726205c60b88f30c2a21ec29084e50b8a38741718a7d00f6200c64c837d0e960e4c2a2829f090e369c21e8dbb1c9a376c0b5424f9472139402282f307b908ae6d98d631b3e2ee43c18c85073a010c5c98817182e2db43108991068e28e420e8a3d147e2d8c162832512fe28c42d7887b03c603946a685bd11e6185429085c51c3a15945068a07080a31d430b883512ae376c72682f3134e2c8c50c886507f62ca453e89a300f6200c1578a3719322a341be822b0e96093c1da8393053e2e7c2718da70b7636ec5ed833c876f21ec51c852109ca0f741a389a700f60edc40143c5808628e451e8a3f10f6078c290804509e60b8c03d8803076f0e841ca837d05560bdc09b8b4687530ffc51b438980f6200c157839506f90de629d81a904d604fc1058c0e86ef010c51c8a3d147e139443d804706eb28e41ee818b134d0b0e51e8043147e28cc43d8a390bfa1302145c9a70221065e139804709ca04dc0a9819712aa2a22076ca39051603b2104c35112fe28c43ee86e30aba21d4161883515960822076c0ed05ed0dce32f878686db0fe45fe4367990a30fc21d8c8d064a11b4188433b947210741f38409008a0e22191c25d109d0c4627d8a91190a2c4c27d88530fc1095612a861884ef0d1c2908a0904ee0bda181c84914b10b5616a8a30842728c43ee86290b56084a16eca1f084620d452142d7981a30146328be70cbe0cfa161c72107cd0ac66a68d63147209545a68b490e8e1d3c5fb83050dfd09565e78d6314722fa412a42a9908e0ac2124ca3111f616bc2c485e90bde09e412440638042007c00c852106e6018c0968b10853f358c48788570285097e1a38bc68103097c04083b7068e070615781c0849325fc124425f8a4202041db834706f9092657a829e845f0974546422b995e32c43d986d70f7a0f1210dc837031908264958212840708bc22d41fd8aca287a0f9c10b0221075e2b285df02c22afc4d387ee813328cc1398098804b009416140f39c5e30aa072c39d1149021e2338b451331019623e8ab908f5010e0218bb90f0632141ce8421146228d41048a3d00ca28fc079821b0152331443f8817182e23cc2b28e2f1ac6203c51c81f30aae153c2ae8e4d0b8a38746468c4f187e17446378c270296021c51c8bb90f0632141ce8421146228d41048a3d00ca28fc079821b0152331443f8817182e23cc64681f3101e313c2e88c6f1ac6309c0a580430aca25fc71786d90cc216bc2ab854f0aba06a411c86cd0cea39342e28e1d0fda376c0b18c9b0f0e355c52e84a3189236a43e8852103c62f3c13684cf04be35345ed8c6503fa039422f8a830456075c10140e584da28c447d85af035615c417189a70b1200942f78248810f36cc1548a39083a0b1451888fb146a1b644bf86610b5e06a436687ff0b32161c04883bb05d21e4c52c85cf0ed61a74043810b063a0124103872f0df6162404485ef0fee039436284c5049e145c191886085531e1c6ab8a5d09461f644538495118e223c1de87e90c2639145d18ddb1651058e44285870aa1010e5dc8783190a0e742108a31146a082451e8065147e03cc10d80a9198a21fc40b8c1711e6367c30a85651c5e358c40781f30aba39342e28e1d191a313c61f85d118de2db416e8a3500ca08246b18bb90f0632141ce8421102e28c451e8a3f01e6086c0548cc5182e367c64681f3101e313c61f85d118de2db443f88f30c2a14842b2897f1c5e1b643308a390aae153c2ae81a90d9a19d472685c51c3a376c63f8da714ba1e1c19f87ff0b322f3c211804304560ea40eb8b5b181a35ac6aa8d4d05c22e6416b84170e4e167c2a88579000a119c312848b00920aa2021c4cf04da108c0f18d6312fe1b642d781a9035615c417189a702c600ac01280430e7200bc2bc820706062ac46a6864f1aaa319460f42dd9bb60452154ca030e51086e2ae8a4083e701945188a35041203cc2ae8bb90f0632141ce84210152331443f8817182e23cc2b2897f0db219846b185af191a32646518a370ffe1b3451f8a39035e243c613814b03e628e45dc8783190a0e742108a31146a082407980a9198a21fc0328817182e23cc6468c99194606bc4878d63184e052c61f8a370d9a1b642b2897f0cc21664717880f0ffe393451e8a3f0b8a3874627860b07fe27dc3a08ddb05d2163c3a1852113ba15742a785570b0e122c40c862f1b3e2d3c22a841118fe369c52e8c0d17d22e7c6b58caf15222adc6aa821b1a9a105c15683f90e4e0aa4264837883e70b1420e82dd11f6161c1dd82e905a229645d385cf0c9a1adc024810b063a1cbc37d81f30d8a13144308acc85bb28d471780a9198a358c7268a3d0b8a38746cf84111bb60452142c467090a1bf4484416b89a60c42079c06501e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8641a88513147e0d8c22988750c1e175c48d8389134d08866d98a3f06c614bc16285b31672114c55683b3013e046443a85d70caa28646258ddb0c1e2dfc4d3820505fa11e413c8a5918a2313c4b489bf135e1ffc38f8796843735346428c3f19321d2c21d8c8d19460a7a10cc5390afa161c5ca4155978a0bcc0aa4213889628fa0fecc85187e32643a58a37127a0cfa0f9ca3914660d445e382f302ab0d440c58155147d00e62ae850f007228fa0f3c5870825070651b8239193632145dc8a31179e1f1c3a587530371057645b815c837332146068c0518ca2f9c1b9415d9c3a28f44118b4f02b904d651b826b035204d20cec45f044216ea07bcbb901ed060e46a8a3680f70d1c290807b10060e540e0837c82d710744d3861681ef0d9c07b8c85177230fc21d8c8d162605ac0c187e0832f28cc20f827309820b145828611074203e4349416b990a2ee461f843b191a28c41b38c251625058e519809901db269c27282c50179010e1cd8e328013010c51c8a3f09ca002451e887b05c20b1420e824f08120c7418083ee811328dc17487610d6e2622031c137043500260218a39001200fc0318a3f09ca28c416289371786042c19c80738b5e252a004ca3d147e00245b18a40801328f451f804310f628e4518800902ca2a1404480a901da067c0218a3f147a21ec04480a9001205942048a39083a2d8c1628a310b5e018c4bf82a902ce05a447d84e50b0e01cc0218a3f147a21ec0b580a880e707f40a7862710920a542d185a10b7225443258a430492012417c82ed134e115412e8bc3060e268c46e8333110e282c427826900e60862076c41d058a21ec51b86bd14fa11042324089808628f4004897f146216bc0b4806311f603b40b1819f05aa08b411e8459146e02240028ba882c7010c51c8a3d0372010c004816902ca059c72680ed198a065c51e8a3100c616bc4bf82a9147e21ec47d8587033a157411d8163029e189c42482950e36168c2d089510c96290c157804905f211541838e2f00c6010c51c8a3f09ca28f42e28e1d058a2af407d8bc304aa25bc50541b981f628da0cec043147a018c51f887b0455065e0218a3d00c628fc43d8565045503b60218a3d147e21ec0544009808628fc51e887b032e018c0dc824f08120022054ca39146617f42604009947210741628a11146223ec27280090b5e25fc3ee86e3055212b438280ed0cc6084c0548a37021629b429d831d033a304a0cbc0430372018c51f8885142228c447d8a3909ca15bc00485af12fe1a943ee86e3055212b438280ed0426067c05482d50c520a4422c8849146e29b40f387d30ce619c4468828f0ea2194432985b481db28e42728a33048e011c2118273032e03b417b81f3128d07f651c82c50b0e13942cc83bb012229645df8a2902162d1c034831d026e2a8a0dcca3103fa19d40dc8bb90f0632140728d4d198a16f40218a39147a018c51f85c51ac638741ce8c3f0876323440b8c1711e62e5c1188cc5008628e451e806303fa06e451f85c51c3a08bc2ae85611c9a38bc13d80fb04a908be51880430b5e018c4bf82a903fa06e447d85df04e209ac51b858713ee182c13c822f04ba162c1228163036e189c424829504ce192c574423196c60ab42b08e4d1c5e03ec51b8c990b0e328c1608a310b5e25fc1548a39008e1284168823107750b065e783670e9635540a5829f0ec61f6424a88c7111e0ef43f486131c8a2e8c6ed8b28855b093c51c841d16c60b1451885af12fe0aa427285df04d628dc2c38279055a189c424890b049216e412e82ed16810ab651c8b8f07761cfc5df8b47030a0f8c168425594722ee43c18c8501ca35342de839d187e10ec40b8c1711e6358c5cb8a310cea2f3c1b3814b1aaa0c946ed87ed0b5e25fc15488fb146e32640b1874b0c4e1b344248295053e192c628861b0946095213dca310b5e25fc1548a3909ca12841188163146e04fc30e854104f61b645444231946216bc4bf82a905f621244d1824904ba15ca117ca310b5e25fc1548a370b0e09e447d82490b1215a44248b9503ce08c43ca422b946216bc4bf82a914721394127833b02160bb412489a3064507f60218a39147a28fc43d8a330bfa13020dcc04303fa28cc0b5ca3d147e010c43d824f081228e420e8a3112fe018c2d782a90aca0f9c08582ed0492268c1174063947e010c51c84e500c600fc0b58327037228f415683f906a62afc43d88d2837328e416082df063105ae5188a3d008628fc031887b0b5e25fc51c81e3007e13941628347049e24dc5e182e302160ce4432886b1206195a079c2f10ac2185a031ca3f00c628f41568a39008621ec0f183f906a6093c17140818aca11a2031ca3f1472010c51e8063148210fc0f18a41066a093c0dc406381020b0c51e8a3101e6067c4bf86e300c628da079ca3f1472020402182c3147a1b2443d8a310c5214842ed856f033e16bc4bf87dd0dc604b451b870504d603cc17b8ac1000a0aac21e86f901520efc50b84f281e7008c41b860c810328fc51e8507058628f45188ddb01e6367c5dc8783190a03946a68cc50b7a0e7433a8377179e2e4c40b8c1711e6185451f85c51ac6387461f836712fe0c945b68d551ad605ac51c8a3d01e61594040416b82d615842ae8e4d1c5e31fc6d3829f05ae1d2c6288c990db2018a0b5c0f31472) (q (ReplayFast.packedGroup 6 0xa64506877b11ee2cfc3cd868f097507fe51f8039148228dc3ac8163081e314451a825d1c3a06642e28e2f04ed057e4bf8a310b5e1f9c01c8a4102c627dc51a898502be108c41a820102d205940b08af509e610141688735125618440ff82f884ef2ee461f8a3107a233146a6878313d6214445285bd144e305c2738d9f0c2a28dc64c8ddb033200e4520828f14662f3c33a842f11062e5453c8d551796111c6d38c4117d209dc3a3874f12060b020b1ca39146a058c07d819882c728e415085611c9a155c2a780390aca28d412e8e1d0332107451f8e2f09ca0d34590824701f21e3c0b1434d8b8a28c46628d4d17721e0c51a89eb10a222942de8a27182e139c6ed86750e56367c30a8115179629e44418bcf031621ec07642f5947e38bc2e28114854328e41508a3501f60662168ca310fce2bd441a887505310a8612e8a39012b28d401c828f012a393463a428f94621f9c1a3857502be097c43a816902c22bd44d382990131025661f8cc51a9a2ee43c189eb10a222942de8a27182e139c6d98e1d1bb628c45198bcf0cea1cac30f8d9f14f2188430a8bcb116e264428a8b29012909765188a9b04b903c61a3841d058a05ac078895684bb28c451a82a105ea09ac125825d051e00e41a68a410aca15844f08ad30ebe1d745ca8bab08ce25dc3f58a3505420b44356820111ee14b451f89f313de1a3c536434d946228d41508b7b05eb28c401c8a41051e28dc3ac89e113ee20cc449889105e90a3e5188a9b03320a3c51c80fb14690a3e1478561007229042b289e1033228dc5c0874d177e28e419eca35147e2d1c09d8e2f147e33146a68bb90f0628d44f58851114a16f45138c1709ce28c472684911bb610741628b470b660e8c09b8b5b1ac602a42fe8b970cea2f3c635888314f235543b18db3148235ac60687d91652136c463888f077a1fa43098e45133e009c5bf428f851e28c41a3890312ae28e213bcc69169a2d2413b428f851e2a6c518428f946a28c4150815f051e28ca161c2fd02d5044e5e581130c3e29e2141c34d17b906665188a3d153600e41418a3d1482245c0cc8a3885070a0c5188a9b14790a0e51c8039148228f448b833d068e1074141856105e20f9a141ca3d0072290448b82830aca153c2ab803a850728c401c8a41147a28d448b82830542057c1a88a32854305a4150422591122c3a0ccca35147a25dc52089e10332056c0ba840d147e04fc29d8352833328d429b8351148100ee51a8a41146e28f45ab8a3f13c21d645698bbf11860d744bb8e4d1bb6331459c85b3083a0b142728a5507720664556809f044a011c139876b06ca00ea112cd4d146e1eb45dc878319321a342de8c5113d621445138c1709ce290451e8b571c5e27d451887eb1c3628cc1128c0114f235544938bef06de0454584839905850dbe3c189eb10a2289c60b8d4d1796009c6cf4363947e0d4e16284e508f90a0e6d98cc51a9a083c5dc878319321a342de8039148228f44f086ab0c620a0c6318e2f13ce386c726899b1b3e18846ed8cc517721e0c62889eb10a2289c60b84e70c2a22dc5e48991179629e45738c0086a328f44f08a3106a21f9c5bb85e70c4a311a1a5c34b14610cf65188039148228dc51e89e10cf2224c1a8432784d62eb2191c6550e850b7e51b87590bda19b42ff87a9128a188c1dc8a28841328c42d787db11f6247434883268073082401c8a110abe10dc51f429992fe28c43f3892b058103c642f809b06de1b3a01cc29900720b7c51e80f1147d096651b87a70c161e6c4bf8258853328c401c8299064628f45b18a3e853328dc104833d137226f42af8039146228cc3778351053228fa1a8ca3d08ba207c17a434b8bda125a191ca9b05420c8c51a433d8412157c21b8a3e858328c42d787e70e6a0b0219dc90303b90cd651b86030f522772199c49b05d108261048a38864f16bc1e8897f05520ba2191c3650c850c1e2d7873518e107ee51b8a310bda1ea40fd43018d9a06042c78a650ef61de436c8568851f28c414782a085eb09e415042098aba0bd4104855d007228c42d787e7069628742cb8a3506ca190c5198875051d0bd651e8299147d0b7e2ae8a310fce2ec42cb42d18b5e1f9c2cb865504f10b0e3d48a2483bf077c17c42c185f217b42c442b1946e1ffc51b875914621fac21781810d9a24d40c18b951016163c3d587a512e62634532880110d21de43bf830f0d16257a156c3d112fe13ba14ac30519050a3e51885af144619542f38278841300e41478a310dc629ac51e82951466108c10442958a1a28c41a885eb0aba28dc3b78a3e851f157421b8a3e84ff124470d427b8dea21244b2425591022d72124c621187908f631088b883db35346aa8d6b190a2ee40f68a308463042c13f8a388073157451f80390a260d2c27f422f987e0b5c6068c510d522d3a116c4bd147100e62ae8039147200242ad85d70c6508865dc8a3105ea1f1c4598c4e835b30fc6a687d117b62d243a38304807328e401c85c3147e114c0d689a70c1d084e2cc858f091507ce103831a82ab2f3c61f8c8517721d2c1584039947218846a68bb90f063214072839d187e10ec40b88ad198a305c2738a31001200e40f98213146e08646cf86151932245c72683510cea261c2d7841d02aa2f3c1b38bcb0436369c61e82211462002401c81f3146e) (ReplayFast.packedGroup 6 0xc144658c0d111e2dfc05740e196522dfc070412198ca067204cc10b0131044e5948add01c103d64bb8a41122e0c4c42380f48087159402140f99652038626d809d933e28042b284b6810322ac64040438a2a18846cf8e4d1b6638bc51f8d4d172e10444c88b2901022e8c71e8e3f13ce232c24f8941093a223c1828c4b085a13ec3f48d550c2635ac7238c0d0085026620e8aae812b2e042d940639b3e353464c8bb90f0628dc3d6868d0b7a28c421d8851144e305c2738b970c2a035c08982f4809f28e40cc80391482013c0318455146202540c080991466108c51f82c50a76174c04e847f075d02660278a3100c600e45208095030228cc2118199147e171471789171c3a2bf46ed8cc51a9a2ee43c18a3719321eb43ac89f716361a3419a8d9f0b7a03cc7268c3f14d21f9c40786d910a20f641fa85691ac6289c5a786671162305c30a8b97044a35ac6aa8a79180217443be8c4f1202277204ac0391482013c51f89171c3a2bf403184551bb606646628d4d17721e0c51882c5012a03ec55a853b08fe313c2108e4d10a222942de8c3f0fce203c2e883d91802358c18281c31162305c5cb8c6b01ae1cac5be4095883a066401c8a41009e28fc2e28e2f122e387457e80631bb633146a68bb90f0628c451b8c990f5a1a342de8c3f14d21f9c2d7880f0db225fc42883d90e0a289c60b84e7012a28c43f380630db215a4096897f0b5e1c1401c8a41009e28fc22a87150e22048c04580a8812b313c2e88c0114f235544938bef012a28cc04c8d9f01e62f2c12140d79b3e222417a40999a9a35544938a310b5e1f9c52089171c3a2bf43f58ddb0be623ec13e8075013215847268d631ad6303425182f4813328c447d85f3148228dc3ac8a3f058a10741a381dd106a0dc4514815e812b28dc20e8a310d9a1ffc04583bb0e1e179c1a38ac715aa0fbc17883d4811728dc3ac86cd07761bbc30289b10f2d01d651b8759146235dc6bc87d5169e21dc343859b03f5018e51c8063146a02540278199147e115403a854f0aae065a03aca3500c60a3c5194063812a28d401c8a41009e066451f84e51246249422a8a31085e0eec5ca85a5011609ac09f88110fce25fc13c8ac30e0a01245ba81e300c6063455f81a500e9022e04c85611c9a00e45208199146a013c5188095085e0eec17d8925172a248c3a18a3f0b8a38bc48b8e1d15fa33146a68bb90f0631444f58851114a16f422a8ddb146e289c58d8c171b3e139c0f18615187e1f9c4bf82790ba2358c1a58a1b149e0e445cb8b4f0cce04b411281231ad60b8c2798d5514f20a4c6008bcf01161f8204cca310072290451a804f012a10bc1dd82fb124628fc22a897f04f2293c096812309e610741684095946a00e4520804f033228fc272891708aa107440a82c513f2025446e854f0aae026402780391482066451a891708aa205404a85611c9a38bc51f8e1d15fa0d3204cca330c22091c04c8047068e03e43c789a707de0c7c090805b05ee08441968abf1496035c2b9404f947205742b080391482159402781991462038409e8a3f07a21b644bf8a9f16a610bc0ef413d948228dc4fb8a531126025a070c15d0ac215940278199146210740a683d10fce16bc36c897f153e28fc405873b16a6179c162853b010e042c5e9813d0b021624070414d883a00e45208a3102ba15847268565009e376c0cc8cc51a9a2ee43c18a3719321eb43ac868d0b7a30fc53483d10fce16bc40786d912fe025c4288a3f1c5e1c0c2b4880b0e7605342f38a270b8a1c640858911182e188462785811b3e139c2e888430c2a07bc33e8b8882bb057451c4163969a2d24323415d94621f9c0ae804f007229041e886d907b2058c25e8a33085e2e54300829882c728fc027803914821b640ae897f02c606640b78a3308b612c40efca3308460b1429d85d3013a2f4c1d7416f948228c436c87030e6e1f9c1ec897f0b5e0f4424487eb085e1b345ca8a9f0b1e0a6450688f70b061f143ba883282c705740278039148228dc2aa8a310b5e1d644fb83350fd61b644bf870307921cdc0b184bd14661ffc0c1830f06022834434416394621b6438187370fd628dc3ac89f7066a058c51b875913ee0cd451885af12fe0f2436c84890fd61f9c3ff818305620c3c3d58a0d02dd058e5198423106a0c1c1ea88f7131a1c4c3878c5e82bb013c0cc815d146200e452083d1156a058a0aec15d147d058e51f8347146216bc3f3853b15e203c45198443027a26641ea8b9504621efa0aeccc51a9a2ee43c1804f14d2214445285bd144e305c2738db304ba00e41a38a41146e155451887e7083a1b641ec815d05e2180457283f11466077c563415d94621b6438185af0fce0f641a382c5148210746ed8d4d1ac62e5c0b18e4d0c4228dc5208a310e561ffc6cf82df1c5e18540ae416394660cec2ba80a102c60c1a0efc5290531058e38984a682bf28c43f385af00e623e40fd81de812f155454f404f9472057c2b08039148215940b18a35033228c41e88251147e294c5df89f7146e09ac09f8a170a7e07e4027816902c20ab42178096809f28d451f84e5009e18d4364880c82bf28e40af819901f628d20afca39007229040b18a3713ee1d6451887eb146a0f443f385af12fe057c519842f0c162e540ff8e4d1616059c12c867912c2294c4eb8a4f0e06))) (q (q (ReplayFast.packedGroup 6 0x21bc29c8383021e0b3a04cca35189e06bc40786d90d5221bc547829f009e012c51b8239198a32145dc8c3f0876323464d8ca309f61e0c1ce8817182e35346aa892701ca16f42738bef094608f46b18a391bb6002401c8a41146210741628621121a0c740298207182a13e45198bcf07d619d46d480af0492044a03dc0391482000c7178a3f0a9e155c2b28a39009e002448b8e4d009628dc11c8cc5190a2ee461f843b191a326c65184fb0f060e7440b8c171a9a355449380e50b7a139c5f78ddb130e28c42d78763090610741628675170e0d1c0b1841b03821f6459484db00f628fc51b853b027e03ec13283ec80f728d462786d9096a21bc54783eb120e0c74029842b01c21cc404e4003809e012c51b8239198a32145dc8c3f0876323464d8ca31a9a28c401c8009013201ec0d7829f146a1b642d789870d52203c6278a391c9a376c51f8e2f000609b45ea82b5015a1ec2001cbb90876323465184fb0f060e7440b8c171a9a355449380e50b7a139c5f784a3047a358c5208a3114662f3c1f586751b52092459484db015e188400140af9a9a2ee451888810f9a367c25f8b4e80f7012c51b807b1471026651c804b146e02645c38a3e813328c40278009009628dc51c8621083a353411c8cc5190a2ee461f843b191a326c65184fb1aaa358c6b58e4d0f060e7440b8c17124e03942de84e717de376c5198bcf0f8e19d43a581b9173e1f6404c804b146e28e403d4099989e06b421582051b3e20d429c404b809628e404c856109790286520891701e9026602780090072290448b8a39009602bc4c38a310b5e30fc6628a3f1c5e045451a8c4f1156122436c86a90132159407840999a9a2ee43c18c8501ca16f41ce843b102e305c2738a31001203cc6cf86151ac62e5c51c85d1191a203c6198411047a16b436c8a41115618841a389171c9a376c4c385af0676116c2ba80a114321d140c780fd14321954520860b0ffe1b343a186f90b1e02642b189d303b503f65e8833f03da369c1248b2909b6000c440834906522f6a025c04b1472158463a40f790922b0a025c04b147103d645580f184a203d2025c0af1466182c5188675179e013c00489870b5e30fc662803914822ee4078804f0072012c05740f1946a313c51f88ab101e1ffc36684890db20cfc2c786a901ea15945068a07027a28c461f8bb90f8e2f3c07b8d4d0f0632141ce843b102e305c00480f31b3e2f2c51986751aaa358c6b582d71b4e092449380e50b7a139c5f7823d1bb62ca426d86211c9a38bc07e809d04aa05545ed8c99060a14ec0788b19016206aa079c9870b5e290447d888513be20ac154871b0ac5026610982e880f7107430b87f305da21e2025cd4d198a28c461f8bb90f8e2f3c07b8d551ac635ac0048e4d0f0632141ce843b102e305c49380e50b7a139c5f78a330c1619d46ed89870b5e290451f8e2f049e01ec62888ab0ffe1b3424486d903ce163c6cf80f5179615945068a07013228fc27282c513ee261c606821b045e117c3ea880906f214ec09f804b13a61ee423e8b5f068502666d3813d088e386c43d809901e501ee7178a31001218846a68cc5187e2ee43e38bcf01ee35546b18d6b1c9a1e0c642839d0876205c60b892701ca16f42738bef146619d46ed8a4105ae128c11e807b0aca048c24880fb193205546d482491652136c04e82550272367a03dcd4d198a28c461f8bb90f8e2f3c07b8d550f0632141ce843b102e305c4938a330cea358c6b582d7094628fc0048621083a03942de84e717de376c4c380fd10f605ac115883500f504f651983a718b20c8c1d24139910a25f2091ca31001208f47178a3f1c9a19d45208d4d1772386c10c85151b3e369c1248c49165238f471f89b713ce2e8c24f833f11960c145ed888f1102146c1de40fd9462002411e8e2f147e393433a8a411a9a2ee470d82190a2a367c6d3824918f22ca471e8e3f136e279c001849f067e0a52057c0af01fa158411640fd947202bc0278039008735346628bb90f0632141ce8c3f0876205c60b8d63172e393420f8db31bb603942de84e7191a00244c38a310b5e290451f8e2f022a28d462788ab101e1b642e88c3306220d1c3108b87171635540a588b7193235ac0d781430fb22ca426d8043092202745bf842b03ce0d22021cddb1a9a32145dc843b191a174461983111aaa1e0c1ce8817182e2e5c3ec8b2901ca16f4273814b1c5e28fc0048a41122e39346d989871462010c5e88349085602745848c1510a6117c01e80fd099a1dac2b28138822b2e0c139804709ca1284085818b06ea075c55f8313163d02be0578a3881e70d1c43d82c305d221d453740af815e107407940e18cde13ac2ea40af809e33146ed8039010339346a68bcf146230fc5dc87c701ee35546b18d6b0f0632141ce843b102e305c49380e50b7a139c5f78763146619d41928db30012261c2d78a411c5e010c24880af1c5e39345dc8783190a0e7461f843b102e305c5e78a310f8e03dc6a68d55124e03942de84e717de1d8c51986751b660024520849101f6326410d87d91652136c04e8b7f085623ec415858702aa020462840af946a313c45582d703ce1f6407040439a9a35546b587631482386c10c80431c5e28fc7268d4d0ec636cc5208e1b043214546cf86211796264408a8b291c7a38fc4f38ba3093e) (ReplayFast.packedGroup 6 0x1642108851114a16f4627808100062a4c2b2803b008639346cf8009146230fc54d880f0ba228f470e8d631802376c51f81c3068e10741628c1709ce2e5c30a80d705ea31945e588df0072302202cc003035202040018a9314821594662803b008639340048a31187e0f4454d86d9147a38746ed8d630e061c5438c871107aa202c5ca808b09262f44031403b8102000c11f8003035228d401d80470102000c5498565047608cc0218009036e28c42a7855708460f4451f815309ca2c7c1e08141015e01645208a3713ee10bc3ca865d172a03dc0504059848e1844030805902220bda057ca3509ca108c082828301d902861dd82008077000c0d48d9f17721e0c62889eb10a222946a68cc50b7a28c45198675179e220c0e18c1709ce18540408003152615940218e4d001206dc51b8c9914f235545e58c3f1bb6153c2ab803b015e0c8470e8d63014235ac23b40af8102010c0018a93146628dc0048e2f147e15942a78557007639341a683471c3a0cf45df8b56814328fc71785c518fd00ee5208009147a245c01d409d969e0892044c9a708b5020600181b1036605aa03dc97f001228c43f385af0b12179c084404f9b6618844c840438ac231d201cc53b03d20e8a004c009000606c411f81b3068e272451c40098012000c51c804f035228dc0da80390ac2010a027c003036a00e42b08009147206a451b8cc51bb6020201cc003147206c40d9816a8013000c0048039147206a40d9823f036206d44d38a3714822844489841d0be9012e520804b105d00e651c8039000606d40d48a370012013c03d85650ac20282027c009000606d45208917036206cc4d38039035228dc4fb81b7146228cc36683ff0b1e20bc2b2804e80f706c40d989a708b5013e20e8616807328e401c8565000606c40d9816a807328e400181b5148206a451b89f7036e002448b882f112622444bb8a350072013c13982dd008e08ec13c825109be0f3a027c00317721e0c64280e51a9a33142de839d18a227ac40b8c1709ce06dc0d48a37036a290400485031b3e18544fb8917105e2c2c6ed8c99191a328c5188a33179e19d4562890f179608f414f8e2f1b4e092403d815504a900e62b08c7480070274001808901be28d40278039148228c450887db015e30ec56586ed0c560ab2057ca3f147228c452080df146a26b42414089947200e4001804f013a2d6451e8a4114621d6c3ed8a11015e1bb44d68a3f01e21fe461d862b0c5a2b2c0638ad3150e202c3aa877b08ce077c04440f19462000c04e804f0072290405789ad1466108c5ac8a3d147e078c51b80f10006013c01c8a41142202740578a310dda202c2338a3716b228f451f89ad03bd03c6376875b14221f6c56587d308aa26b45198a3f0ade1c0c4bf812d0e263134639883505fa224c497824108e620fc55340e18b5e25fc2a486a10e1e1c32057c0390006013c04e8a31015e28dc51a809d0072000c5ac80fb147902be51a80e11466108c0238a41146a03840578a3281c3290450885eb085e1bcc37a8a20815f1d6c50883d10dc625fc3308acf015e23d44498c34815f1d6c50883d111ea2e5425486ea813b00e4520804f0012000c508809d062628fc07880af1472211c5188b87146e28440708770815f013c01c8a410006002404e8a331422245c4bb827b0626211c2df80af147103c6027809d007229040048917000628444bb827b0626211c2df8a3115a603c448b8a110dda202c4c6898b14720c4c423810b091215bc07085af0fba080c0968acf053903c64e9891714221bb4405898d131625dc13d8313108e16fc51986290ffa2a944ec85230fae0e1c482830f0e3a247c2ee86e705f21a7c259409d813a28e203dcb2901f2136c2488e1b00f5027651a8009013a011c02789770072290448b800314221b8c3b58a3e813b00e45208003013a1d940278009015e28ca070c6a30add027651a809d100e28fa04ec09d009e00e40048003146602be518841d1482245c508856f0b5e1f7431985530dc61c8416586a30e16160416d8b95056e0b5414881eb0599027602780391482002448b8003142225dc13d85bf0f9e1aba04ccb0902b214f203dce2115e612644478e2f054d013e51c819280972bec4144003946228e400185610c4210746a6804f009628dc11c8cc5190a2ee461f843b191a326c65184fb1aaa1e0c1ce8817182e249c1108d631ad606e4251809d146a203c62784bd07d636a412480e50b7a139c5f7823d1bb62ca426d8a330cea2f3c04c82f10012261c2d7803914821b6435480af15ba01ea04ec003009628dc2b087088133013c0258cc51a9a28dc11c8c85177230fc21d8c8d1936328c27d8d55000615841108d631ad606e451c82f10f060e7440b8c17124e03942de84e717de376c0048a310b5e00e43b187d903a610745948a33179e136c33a874b173e0264001804b146e15843844099946a313c0d6842b00f728e451f8e2f156a135c3d782c5133e386c029831d119638840708e330e620cc2001c04f001200e452089171c9a012c6628c85177230fc21d8c8d1936328c6a68987146216bc51c80030aca155c2a78a3f1c5e01ec04c8a3100722904027800900f6000c2a785570aca245c0258a3704d628fc51b813f1472139420e82c50a760d1c48687f3102a096c5d68395040e0c6c08583e101fe)) (q (ReplayFast.packedGroup 6 0x9e0d285610aba159403c8a35013a01bc51b805908aa06942ae8a410ac201e451a8c3f073e22bc62788e900de289c0718bd1188a203c64c818118ba056425c88f31466159404e8a370eb2009c70e80611b66035c6b1897f1472107451f82c50aae153c1fe83470c422b541ea873b08ce01ec46e8c271bb62b342bf8d4d10ae039428a819b165226440868c5480b3290402c8096821b35dc40d85bb061a0432071c1a50aca01e451a897f0ac228e420e83fd068e038c56a84550e75038e0378a3700f228d43ff809d034a15842b286d90aba29044bf8759068a279403080e31472107451f82c507fa0d1c566857f15aa12c41ea873b1316263449281230b1a271c0adc5671541048e1cb86ca80df01e451a81a50ac2157452085651472035c4bf841d147e0ff41a3890d15aa0f5439d846708aa01ba04ec0611b6601e461f839f115e056447480d7034a15842b28a350aba29044bf8d63101e28e420e8d9f07fa0d1c310807f15aa0c4c1ea873b1c3a119c22a806f146e3264513809d034a15745208a390ac201e451a80d712fe15941fe841d068e2b5439d845500fe0f54233806f146e1d6461f839f115e23a451383131c3a18846cf80611b66358c51f82c50eee1ffc66283cd182e23cc4ac8ddb159a15fc28a8d4d03362e5c59489910246222204ecbd1013a060425c807b11e62db44ac804f092a066c6ed8b288247265c1858bbf1289035e03c8a350db228e420e81a50aba29042b28a3d0a9a15fa030c079146a06942b2855d0ac2018452088850a9606bc22a8b1b146e066451e86d912fe28e406b410997fe048c5ef8bfa81af107451f890d0afe12c40374061947e01e451a81a50aca15742b08199147a171470e8c4f187e0e7c457815911d229044bf8d63101e28e420e8e2f1b3e0ff41a3807f15aa0f5439d846708aa01bc51b8c990eb227dc19a8061144e02744cb8bd109720604479807b184e376c5668a61022501865208a370eb21eb464c897f0e76249422a8199147a171470e815911d21b643308d63101e0b143bb8061198a2eec2e880d7182e12e447981090ffe2fb46ed8acd09f6056c0c7406f883a28fc162853b00de21044778174835f016454f419994820c4c1908849108e2d420c7cd4d033105561ae88e680f71eb40d2855d1482159403c8c4f146a13ec6168cc500f6063a04ec7ad00f2313c5e88155150230fc6228a35101e035c0d2855d1482159460b8c77198a027403dc07b177504361318418821328dc3ac87ff021224a43968bbf021906ae4ab8b650b29069651c841d0f85057e163808a81f338bc51f8a3d1c3a17145d185cc81ef1fa407b815f01f104264fb87590c1604220cec959179614544c88b29033728fc71785c50229044e444811283332e5c42b8b6d0225065e31c8584831f28cc5e88a3b0ee506260c78a32826331140a6411382262fec098417596320da2098c2490261056e51c8a3717f22f9c1828b4f12be066a08ec11d10b904260c4817502b61ffc0844193947e135c3e5418f878e085457f418d9b6618845f941819502313c51a8c3f101e31145f6416b871a05aa0b7cbcf187e31145c8816a8243085c090416b979e28cc5d088271589058e6328be7028624620b0cbfb02862e7a0afc27f1399057627d89390299002e2d4800a82b323a4005415595c223a20a9c857029b28bc0a5cc0708ea243a0a1cc6508be1b0a09ecc9b146e08e43464139932204c628a8b290229016602c8a4082472f5c63340df81be2d9c07841159746265407980f71601044e31080de821f05a4261410992be0be435a87a2820b12ac2188d570715021e0438a3e811f0d6c0d9808e816f138413780b681fb28d40b08b1e81f3391c31e40f79c8a18f207acd57124d03ce726888e81e322d445340ed8c2a229a072c8b5116d038663588b881bf22d445c40d79802070a063c79114b502be3c88da88123024452040a1864e28da04ec4c714662f4451d861e81172f0c51c40818aca13c203dc7db159630ea03ac0190419018e135866a80c310bc1994059911a302a021c24f05c500e613a853512b9009e520891708ae23c2004ca3900060b8420e836c800728e40018059152600e4004820900b229042b280390012279400181b7004e0bbc0d48a36804f01640018233007200243958a33147e009c0de8042804f016451885af007200243958003046608ec2b0897f148228fc0308d630fce0f6423086b3004e28f42e28e1d1bb638bc7268db317721e0c61f843b10a222946a68cc50b7a15941a28bd10be609f447d8921182e139c03a8b9718d622dc28a88c7111e0ef43f486131c8a2e8c59489910fc630340f18d6b1aaa29e414985d11346093c6274061946628d42b685fd0981016601c80090e56000c519825f05e60bb44d14043967604c201dc0530d2e235a01cc003010208fc01d8081008639346cf8009000606dc6a68bb90f0628c46628a930aca0164627842110a222942de8039064228f470e8a3f1c5e171461f85af0fce25fc40786d90d4e17442308d631bb6300433381e30386305c2738b970c2a018c0de81bf134a269c0304063948228dc53c89f71aaa0cd46b5809c80c302040018a931482010c4bf856500761b643308a310b5e00243f386a705f600e411981b7083a160459d842f030201ec07087a0807333146a68bb90f06) (ReplayFast.packedGroup 6 0x724643404f809e2ca4717811480d301bc6628027190a021c62885a91692015451a8aeb0f12205c60b887f156e008c129808308de026448b80c10102092c13589c509f6172c4bc8525109e1594290801f0036305448b87690ece2e544b28271004620b45668adb1a9a269c034858f118a07240e282c880d3188448b87690ece2e544b28ddb004620b46d982791c36222c6cf8e2f02e9015604c8917004e094c041846f004606dc0408027010e28d404d8165008a06c4129808300aa01a40ca823307fa06aa040c52501020d54358409b804e021c0d88099122e094c041802301460154034809b14ce08cc61b40a3836206dc0408c36813706c411d8c368133021c0138253010628f404e812b0a4225d40e78055127601a40d98217043a0264013825312ea020c04e8a35008a05940ca8191046609d426a8407035502664d189ed01660264533823b13390266119899c810f009c129808315b60bcc1768aa9134603042908a3d122e21bc2b287c280df008c3b2806f004e0ff404182531422017c060823f036206aa037cacd000501a605c80b5039d0186013800880bf14845984055817e03c2028c9a312e901364d18a7105c5011e077832d0f9100f61af8a35189e203c09840298b522b8440b8c170c663312012cdb301da013c24a862100de2ca404c806102120632011c029007a28e420e80250012008c51a886f0afd008e4fb8a3f049e28e4272800904a600a401e841d004a0b145df8347145201a44bc8047177e27dc51f8a39068e093c004802704a6006c01181590186032402682ed1346068a026ca3900122b6a023c09302160bb43908a431346213c5b8854f0aae09841d883b50a8a292c01f86d0805300f451c89f7083a009451f82c500122efc51e8047068e28a41d1806901620154006801505fa06cc02f802909ca2d1c051809280532efc51f89f714720b1420e83470746015404d8013001a02c451e8047007a00a40128a350db2202c2338087028a0524028897f12ca1dac085804c8147042c1698253147225fc3908a591486213c5b883e1030a27a432c83151416219a02ac347147a011c01e8a3913ee009451f82c5177e015451a80bb177e27dc51e834700aa28d40588a3f14720b1420e80690746011c01e8029004a07d405180a7028e051422180bd147e28e41628467090a1b84085897f0e7502f636c880a8177021c36c880a816300245df8a3f13ee28e420e8347147a011c01e80250036008c2478159146a02c405d8133134e15fa05dca3f058a021c36c880a8163009c0958253036625d2026c0530099024e18d80531545015651f8a39168e04ec09b84e5083a0b1404989a70dc1011e4fb8bbf1472107451f84d7087a0d0417882c510761b841a3403d8aca28e420e80090f8500a65df89f7147e28e416280550012009405d80bd01ca042c17982ed134e00f4014897f0e7500f651c8a3f058a01544d38a3509ca011c1a3813b08fa00f421c80ff032100f651c841d023e304c01e808a805315945088be1015a02c401440e59472002456d40bd81762efc4fb8a3f14720b1420e84d705e2014c42a40bb977e27dc51f8a39058a015405d84d706820bc437e844c8177002405d856513e102ee5df8a3f13ee28e4162805501ca28e451f8a3509ca04dc05e889508fa03fc05d40e5801203945df89f7147e28e4162805501ce042c17989a7121204cc01440e7977e27dc51f8a39058a0154247802501ce1b6440540e5947a0d1c07240e794720b1414240e5862627ea049ca3f14720b1412783d280ab0d6c601403b972e104403740258012020c0048917147a28fc51c8455177e0094013848f139e02e40958253039e1482019c019147213b401984010f8215e2014c99907a9009600480e707fa2efc4fb8a3f0236245c51e8093179e009c1298083013a321451c82c500520d1c4d3885b0b660bf41848c99187e0d7c4a98009004e32144fb89ab01ca245c51e802501262f3c523839d06be205c1dd80e70216248c6b18a390076198c24d8cc518a221fc60b8c4508a205746ed8acd1a9a01e2014c055019600a45c240e780122b6c51c4093804e094c041809d147210a40c589a70afd0096004802704a6039448b8a3d023628fc4fb8a39058a2efc519850b08522c8451a8aad0106062c04e809305ee00f407389a705ee062c51c8429058a009411b883500a6119c1ea40e5823627dc5df800904a628e422a89430282064c1a08a3f09ae0b1420e82f107c6158402986e10092253c4ad82f702da0624126869901ca03da08dc9f7147e28e45df818102362ce20c0c0210046007451f8917147a0af207bca39058a07841f140f3835215aa030c99f119603cc07b806082eb2f2c0374159947e16cc5de836280f3387451e8b971b6601e209cc40105cd048e5658b2a821b0a9447240f1818a073a072ca3f09b2113c58340e3979e28cc642814d09f60e3406bc20f07e502760d8850880f3215c62a80f10a2a01e40cd40979542238a04ac68d114a1eb4642839c80f70f7c26e403b947226bc4d089b3001228fc5c0809513ee15644d789a113662e0420e807b147e0b145df86e30e42284c27a897f169600ea04ac8e116c615741b28a3d0a9a284a03dc9af134226cc4fb8a3f177e025203ccb29009d01be4ac813880c310b42b283bc80b328fc29d847f1041)))) (q (q (ReplayFast.packedGroup 6 0x28f460a8061190a314400580091472233470d82530c4236cc6b18d9f005e03cc31980b1146e32646628aeb179e007c2de8789005211444a9803a8083002451c841d07fa0d741f7403980ae016c06a403584a60434028402d8012001420e835d07fa0184439825314e6282403f8a370a4a28f40118917106206dc06e8a3e800b0d7400280a30a9e155c2b280390bca2bdc446888b147e00b451c856501f628dc01a84550186212452c40359472002462d856504a6005a016ca3d1056245c4bb86bf005a212452c402d8bca02f451c82c5083a2bdc4458aa1018608d451b80a10a9a07ca00bca3901f628dc00b897f147228fc27289f910f602a4162841d0776249442485a70192251c0d9808f14160c54024803f164e1b240c3848102fe092a00bc3030185001644580a30aca00e451a888d147e021c1c7854f0aae22140048253004e0d744bf80c51472119c62d841d058a03940a782fb1092169c54f84b3128e11544e089b1147a237402c80c90362039c1f080dd000a006c00e833900aa0c545198041006a1b340664005802e28dc51f8a39058a28d436488cf0af600145778141015a0c5402480e1141e263c01640e79472014c18e832f066e272c46740e5910a28fc51c82c5083a028c2b28009004e179457b888d11160d7455083bb05fe15f44d38053063a030c51b8a730a760eac5e98aa281c309c43fc8b7081bb002403e81d90156019c26e40c985f60d844d382e311fa0afc157871a80b328fc51c82c5083a210447780588187008c0644087946a028c2b28039110a002412980271bb6179457b888d111606cc03b808f10b602cc0ec8a371932008c043835d15a228e2043cd4d018603142338087077603262cc8830810f28fc51a8a39058a358c0048027190a313c2d48bcf15c2205c00588ad12a628cc3ff838f005e053c42485b70d9a021c54f8a0f1776331422a809b01c61b042738b5b00f103163d0884907a9030e48b84b30ece20c2059c0771491028e51c800906a90116622815280730d742b08a15147100be017880f146900be0408a41001200e412980450aca00bc0618a8514222a3422489bb016604041f3841d147100be00480c9018a01142b28c6101ba29fc05185df036205ec0be85651472269c20e8111005d03760408a4114220112064c0390012094c0228565010229045088a8d089206c40648009008a159406180ff133903262ef800907fa020c0d380450aca2d245a687c3068e151420a837f0a32147c3044039834e0024022856516922d340648a1108920374630804501922844004856501c2177c0bb817d15fa1d3c63181a1034e2d342bd80e5007228e206ec08307fa1f0c1a3854507d20e0420a837f01ba146428f8abf0c12177a017c97f0cbe209451c89a7083a03a40178813062e16c43c040e5947a2f0425240e1801201142b280c9142229fc0d88449018610246088a388193020452040a3801201142b280a2818b00240228565027203140408a40818b00240228565142229fc4078a34818705944078a34808b01144078a34817f029454587f70a4a06dc41440b98d02045c0f2404b836a012c52040a795b628e2025c1b7035202e402540978a320754093837e808b029c0408045018a029c0408a41008a28f448b897900122d245a68c6318c203240408a41147a245c4bc800904a602f40618965169628e4085841d022215f43308849017e16fc04b40c981060ff42a2834707021a041578b350dee259451c841d15a9031608c865f001201f45208a3d122e25e45a48b4d18c60ff42a283470d020a5c37b8965147210743db40c394821b9436f80f3154225f451b4045947200240228077018628fc127890881870024022807d02320ae403b841d18c631840d081a7169a28fc01c897b10f613943648527134e15ec1348179065502f652081b703521cfc05cc023146d011602280811482002403082530e9e318c63081a1034e2d3405c824f147d02e601c8a3f102a21ec27282c5146e102446e802304d20fdc1b081b3011e20f43fb86c9013e1eec2bd814102ee05c427e824a8073107451f887b09ca0b1401c81ab11ba2112022c009017a02045208253101e318422a80b9001a05941798045018628dc011873f036e1d94125817d11d902e600481a718c631840d08061147e21ec20480b8818709ac51f8a17121102fe0b9817b049502c637180b081731074129808307fa1f0c290809d06c2155c2a7808f0172046205ecb49169a2812058c365016102ee127840881730aac1e58384816b199433d40b184a615ca053c00914722332037cc8500dd028e00680150b8102161bf89e3010a2a7204dcbcf15c2254c523839d102e28cc63b8445156e227c5e7816a813321245224087926612ba040c00907fa15741ac8957147101be5fd8163021101a6201825680ab28e4505859105ed013e52080230be1007e037825300aa02640438a35109e159400f816907ca042c56d401f80de33140138c85010e31442d48b4900aa28d45758789102e305c43f8ab70046094c041846f0132245c0608081049609ac4e284fb0b96146428f826104ea16ec2b98a3304e225e4292884f0aca20b43b387690a42386c00f801b182a376c034812f024a07640628acd1a9a2e5435d896d12ca119c0c886211ac6215c62a80e10a2a013c305858f118a) (q (ReplayFast.packedGroup 6 0x94c05e84f68033020400c8a390042002451980eb0a5500862c98003004215dc011873f01aa091c51a4021946601d451f40198032002451c841d0f85006604080270012164c51f86e300fa008400c8253024e08fc51b87f70aee040403380a50156088c067804d07b601ea026ca370ff6047a025c0030b26021c596804e8083315406f4035947201f403b828b05ed00b60768b670ced00ae0178432805328e405d8c10804b367c3108676800728e40408009000628f41a3840b11ca0abc6a680830a420ff401489571bb6009470e8c3f073e00b40158a3518a204cc09b8061190a00bc12980350aae153c4d18789012e04b40958041102e315c2b788ad198a305c273804b12fe02c44fd82290c822c8a025cbcf188a053435d80a71ac6215a015c02d068e00240018a3d081625fc01286d901ce239415780290a42020c1fe802704a600d45b589a3009a04b4015804105fa04e438380bf0c8218fc062809f0e26218c38b89fb0cd100b6004834707fa003400783608053000c51e8009069e0432012c00904a6000c51e8565010602741fe81ab1471000e0048081028228d451c80030aca164c0a281b107fa06aa001c0090106000c03180d90102050451a80090106000c09e8029068e0092014c06103a204bc0254025855e0204031808712f204b42358e1b0d7e0204043806b12c6119c4bc89650dca1b7c0a08a3500c204f40018a390012020c1bf80b9004a0394079804b146e0164317803f0072057c47f40258012050451a80610106000c1bf8e2f147e0204035811b198a04cc6428c51187e0e7c0178789102e305c08c808712f225941b28d631472367c016802914121514025803f01622f3c6228a2f02962db402f8c991bb60092031c3fd0011017e0318a348053002404183fd14721074129835d0102009c62d892d15b6024c2ab854f05e60bb45b5897f147e268c162809700be28e40048adb05e60bb44d1808106ba316c7178a3f0126367c6a68ddb01060ff40138c85187e0e7c1ce8253005e33146b182fd03e2269c2848a3d1c36040c087808701e6314407e8a3719321e245e7802312a604640148c450a2205745b980cc80bf017c0ab828d0512039c54f887110ce0d9451a8b71005a04bc130812d066e10d418a8c8906fd017e0048b6b01060ff4129835d0102009c13c8a59024a02a406d8a3d00be045c5b0812b117e021409686410ad1000e040814100d6149404389790012259409e86e50006207c06180f3146d000e1298a350a4a10d40968003118603cc51b41458012159453f41418282002456d8a38828300240408a390db2040c2b28aa90f8502fe31d8196814f367c51f8e2f0b8a02fa035c0090216029a02ac29b146e16745f582b308ce0b64526857b0fe205043e982870f3d006e51e8a3905c2015400d806b1575006e00d8a30808301041bd4123802a21f205ec1b50179044e0d68a3880df009c03740bf8102044a035c06b017d015602a8a3081c727ac071409180460242026c0270099035606a81228173020c05c8a4081331b6404c413d84a6002200fc009003e2902034c54f00d10276013809c8277008c2314139836620f2084c1091471049e01389d4812b025409e40cd97960092049c0cd0126049c03f8a588233205c43f87de81ff1b3408c82e8807b008c07f4033987e00f200dc01b006503fe07f8462826f01844e1413380c232142d44027804e0022098c0270011000e0018a40825f000c5204005800a2902062c0c51481005e00b8a40805300a4520405f80be2902016c02d1481030e0618a408047008c520412382462902093c15b148104961f28a40823f060c520411b8c66290208cc5871481045e5998a40821f0c4c52041038a9a2902080cad9148103fe4608a4081ef067c52040f1951a2902077c741148103a62e48a4081cf198452040e58b1e2902070c599148103764918a4081b726c452040d595fa2902068c9a9148103364468a40816b276c52040ad8ece2902054c9c11481028e3b48a408127222c5204087922e290203fc925148101be17e86051032013202eca370ff618143ce4059818231b202ac40101a101465198a370bfe089c3ce404992fe1c6a020c0c1010900ee246810301a100de42b806e80172c94520400582ce05a41f24003947200142b283551472000c5664005947200145668002800b25fc1ae80051472002c448889315f201041aa856100920ff404182530076018402881b7036206cc11d823300be2ccc3c289a71326073c1bf8117146602ac17b803f006e234c01a80db147a09e44548b4b172a28fc18c83a900ba1922028ca390016224457c804106aa1584041825300c225d40e88a3d00be245c3b2859900a228e40858ada80a3043c4b2824b0392071446282e480930ff40418253010201840d4826b12ea074451e852500be245c4bc80c30eca1e341258a431862072c0e384248083002c449889100c228dc0d4804104a625d451e8a3904f2153456d404194722b34001403b94722b3409a8003119a007a016c009003e04d2005c061000a0024439808304a628e41ae83fd119a10743db802d147e38bc12784e5058a00d451e891712f2259439d800b001228e44668917083a0ff404181b7035206c40d98a37134e008c00f8053012602d41d6400b80820b846a68ddb001600fc01c808a8017) (ReplayFast.packedGroup 6 0x291c1ce8007150224840358a3300e628dc007803d198a305c43f802f1932254c6278023000201f406e807f0e862eec07185cb000602d40428a3f0a4a115448a8ddb147a094c2e28e2f1c3a0a8c62d89a31ac22c746138b5b008201645ff40118aca1652007c009001e002451b802300d6000403e807300060054519825305f602a404886050021003e00b8a37004601cc0358001016a28d451f8003010a28f4151800e802f10245688a388023206454a400f801201cc0018a37004601ac00080b5010a149451e80151466094c007806f0132002a003c011000e28e2008c00900e6000c51b802300d6000405a8085147a28fc43d8a390022102462d40139c3a28f406a856501ad001e004801f1ac601cc00e897f193200545e78a47012a353466285bd000628dc011806b000202d40428e1d147a14940138c8504a600bc6ed80210aca153c2ab8a57147e38bc22a80dd058a171443d84e5049e02ec4fc88dd000e0bf40d98077011e0ba413c8b9518ae07442288c3f0b4e259c00b801301a6305c38c8b9718a201140204007801201cc0018a37004601ac00080b5010a28f451f82c514ae115446e85c51c5e155c2a785651bb6358c4bf841d1a9a387405280cf004e321400a8bcf148e0e745198c99134e0b8c064831d00a6019404880470786041c5dd870117260d9c60b81190d76215c06c80411b66001c182880501710086004801d14fe11240d88029147d007e004801d00e6000c51b802300020bfc03f8a57089200a451f401d80e6000c51b802300d6000405a8085147a033422a8a3f09ca27e443d82c5002a28cc05f8019083a0074364805f007e269c045805b00ae01b200ec00900e628fc0018a37004601ac00080b5010a28f443d80bb049e139416280cd01ba11544bf80a1002a28cc3fd857b10762d540fb809f05d2048c0644017804e321400a8bcf00c5004e00a8bcf172500366b18a39004e321400a8bcf148e0e7464c8953124201ea000ca3700e6000c0358023000228f40638012800300240008a37012606dc0138253001a004c00b80a905f60b8c0948974802f28fc006800100e60072009c009147210742b287c2801b28e451f81e2800328fc004800d002600042b28a39186d00060008a370126028c0398a3906b62a7c054801e800300240db8253004e01dc3fb835b011e28dc0498073000628d405e800108aa029c06e8a39083a0b1427286c105a6005a000c009146e025c6628027190a00545e78a47073a31445708921182e023c0db825300ee1fdc51a8a7f0a9e155c03a887f000201cc001806b017a031401780c30a4a30fc01a8c45029a172c51c8d63083a0b141698d4d1bb601e200ec01d146a21ec021400180020d1a00eca370126028c54f4001801228e420e80010aca1f0a000c0091472316c51f82c500e628dc001806b018a28f404980a3172a107404b81b704a625fc00f80ab0152000405680c30e7621c41b28525146a0914125887b049e0b8c0388077024600d41d08021030a24dc00e808b07c200e417b401f8012358c0398a37000601ac0628a3d0126028c62d8b951bb6025c6628027190a00545e78a47073a28cc12981510dca296422a80a7002e28d454087ff01b616dc08c8a0f1776007a012c5fb16520184124401f801200bc00a8c99004e32145e78a8112a6313c51b8097198a038c6a68a47073a248460b86bb000601ac0628e1d147a28cc00f889f187e11b40124041800631540208bfb0a2a092403340739472002446640358012009c12981b300ee030200eca3700d615940628a3d003a28e451f84e510f60aec4bf8111062a042c5778073128e16c40048253006a0f8406540158012039451c80150aca28dc03580c5147a02241298083013a02bc17980b2815f28e456d8008811328dc51f80e500d600542b280c5147a28e40f1406796520342032c3570421005600480e9002a28e41298083013a0222012cd4d004e0d9c42b8c4f193207f40338065015e009407340e9801228e4072806b004e094c51b8023147a021404380b5187206dc09683fd12ae0daa00ac00d00260054059406980121474265806881cf092428a8b2901ad02ce00489a301660b8a072c0090006314a035ca3900120ff412983550ac2000c44c889b02aa01ac4758b028143037c03f80b0810328dc0d480a0805730fc015404b8102012a070c08101d1037e040859280ff020403f40dd8102037206dc08101fd00f6040803c8037020400d40058102001200bc081002d002e040800a803f020400f40238102008a03cc08100f10366040819c81af02040cd40d5810203e2068c081022902460408090819f02042ec40cd810204ea063c08113f90316040897c8187020446140bf810203da05ec08101e102e604080ee816b020435840b181021cfa056c08101cd02ae04080e0815302045cd40a781020342052c0810169028e04080ac812f02042bb40938102028a043c081010d02160408b2c80fb0204417402581be009203dcb37082101d60908b5a80cf32640fe8d4d190a2f6c0a1811280cb321462a8163018d018e523839d1726205a030cc85158a0d9c42b81610211017e08e831c80b33264642816f009f2f3c5198b9f01ae07f2026c1a9028900de642814d006d00860328a3e8033020400c8a3d010e012c51b820b001201f400181310b26))) (q (q (ReplayFast.packedGroup 5 0x20c04e88a31142002c00482f315b5002e17182fd00162b34024400d801201cc0018a37004601ac00080b5010a28f41298083013a0ff42b2801105e630da003cddb004e32646428015179e001c5408953148e0e74490800f1a9a02544568d63003e00340098cc51ac601cc51b802300d6000400b807d00fe003c00a8a33000e28d400180dd01b62eec6a68027190a2f3c523839d1502248464c8953003a00844a6801b179606ec22240218012358c00e8007146a01cc376806b002a28cc51b803d003228e40118001002e01f403f800f0006037406d8bbb1a9a1ffc6278027190a32645f582810bf2026c4cb8c42802701cc0068cc51ac628e451b802300d6000400780031a9a02d40428e1d005a14540098b29049200840358015146601cc51b803d0032008c000801700fa01fc06e8455000e28d451f87ff000602d40428a3d014a033c6bc845f132e1b2402885e112fe2e5402a402197f6215c0108009146e008c0358001002e01f400a8a33000e28d403986ed007a01fc00180dd01b62eec05a8085147a009c5e787ff189e1494129894d172a0a04302881900ba087c44f802a804325fc00d401f9162139c0a18c76803b00240038a3500e61bb400c8a37004601ac000801700fa01fc00780151466000c06e80db177611546a68a3f0ffe313c05a80850a4a009c6428c99130225245b4828116b6026c621401b946e008c0358001002e01f400a8a33000e28d403986ed00fe000c06e80db1776009c5e78c4f016a029406780e1131a262c342802a801b00246b18073146e008c0358001002e01f403f800f002a28cc0038a350006037406d8bbb1a9a02d40428a3d147e17147178027190a2f3c523839d1502248464c8953189e38740178c1701c6003408c8b9710ae00b4020851518ca2f9c0128012802f003c6a68c99002a2f3c5238095004e32141ce800715022484456807301be331460b84e71bb6313c0018a37004601ac00080b5010a38740178c3f006631145e58a391ac600dc01682490a2a2ca4009400f80121004007801105c228e2007c009000e376c0398003146e008c0358001016a021451e8069080228d451f85c51c5e009c6428015179e291c1ce8a81124232644a98a330ffe313c70e852504a600bc03e845501ba01fc48a800f007a1d0c6628bbb10fe305c07185cb002e0bec01882eb152a02a456f85950c0a2d6c2ab82670076227c23881bb039a013c61f8caf01ea041402040178012001c0398003146e008c0358001016a021451f8525004e01f422a8915002a28cc00780dd00fe1d0c51e8253002e2acc204812908e2123400d40178012009c6428015179e) (ReplayFast.packedGroup 2 0x28c5ca4007800203ec0048001058a139420e8a3d0016037c0008815000e006422a853b027e0d8c16284e5083a1c8409a805e801706a405b8081009a29fc002854f0216081c18e400780122272002c009000209ac0028546800300240398a39001a000c51b802300d6000405a8085147a001c51f81e304a6)) (q (ReplayFast.packedGroup 1 0x40d4802704a600140948974800b000400481a90119000e51f800100121d5c000800301f60002001ca3d000e008c001804b010e013405880050126) (ReplayFast.packedGroup 0 0x51c8009083a1f0c0048001147a021c0018a350aca21bc56d40018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400600000002000000000000000000008a000000820100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400600000002000000000000000000008a000000820100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400600000002000000000000000000008a000000820100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 59, 85, 87, 91, 173, 205, 206, 218, 230, 235] 0x8400400600000002000000000000000000008a000000820100004000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
