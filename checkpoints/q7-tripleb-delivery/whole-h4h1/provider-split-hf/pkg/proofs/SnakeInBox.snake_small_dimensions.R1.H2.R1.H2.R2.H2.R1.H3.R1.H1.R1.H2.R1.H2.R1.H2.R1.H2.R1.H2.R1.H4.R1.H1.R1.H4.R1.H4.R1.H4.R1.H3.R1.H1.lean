import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x116a2b)) (.fork (leaf 0x1021c43786d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb9d6c236)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf0dda256)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844e891) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1541a815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfedf63ea)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe3dc037e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63ac5d8ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11562326a)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da39471865)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf8dea25a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023fc4087f)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10fe18268)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x620bc1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x103e003fe)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe95cb252)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11c63126e)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5d03a)) (.fork (leaf 0x1422644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf4de2258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x20238440861)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10d613266)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcdd94242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x101dfc260)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11862926c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da39462865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12781e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x14227c4e89b)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13583a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd55a3246)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb5d64234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x139842)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x87)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12c828)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x14e29451883) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1338b6)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xffdf83ee)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1288a0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3946a8c5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x116e2626c)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfadee25c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f88f)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x123816)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x105e04262)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xeb5cf252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11a804)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12d8aa)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1121ed)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc35863)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10e615266)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11a62d26e)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc7d8830e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f82e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x104169) (leaf 0x11462126a)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124818)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10960b264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeedd63aa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12263d272)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c437851) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x85)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf1ddc256)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e821) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ae0e264)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xff5f73ec)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13683c)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e82c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdfdb824c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3344e88d)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x104a07) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd259d338)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1318b2)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1388c0)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbfd782ee)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x6a054)) (.fork (leaf 0x1b22644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf5de4258)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1cc32863)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10de14266)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xced96242)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe75c7250)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13783e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1942a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfcdf225c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023c4748b1)) (.fork (leaf 0x19e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x113e2026a)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2022043e841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd5da4346)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1822844f891) (leaf 0x1578fe))) (.fork (.fork (leaf 0x103163) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6d66234)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf3de0258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee1cc2b853)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x130830)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc32835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de39c5786f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2dc4f897)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x111e1c268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd45a1246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x106605262)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12a8a4)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4d62234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf7de825a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12681c)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e440879)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x134838)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd0d9a244)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb0d5a2b2)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11b62f26e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfe5f525e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c5b8a7)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xa213c2684b)) (.fork (leaf 0x1422744c821) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x109e0c264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12b8a6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x10616f) (leaf 0x12363f272)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c437869) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf15db256)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227448821) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10a60d418)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0xee1cc33857) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xff5f725e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc5d8b3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x115623444)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2b44e88d)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x110619268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x140850))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd1d9c336)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x131832)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe9dcc252)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x138840)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbf57723a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6704e)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf55e3258)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd219c32863)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10d613424)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b869) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xce595242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1025fd260)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da39452865)) (.fork (leaf 0x1ea1d439835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x15222414809)) (.fork (leaf 0x1422744a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x146685508))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12789e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2ec4e89b)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11361f26a)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63b47586b)) (.fork (leaf 0x2022043f841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd5da4246)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f899) (leaf 0x15787e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10760740c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1398c2)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12c8a8)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe16c2b853)) (.fork (leaf 0x15629c51883) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10c611266)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2844f88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11018f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762726c)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xea1cc32855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe05b9370)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x123896)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105e04406)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12a824)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4561234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf75e725a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023c440871)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10e615428)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1035ff260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc838e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11ae2e26e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x105147) (leaf 0xc8589310)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12f8ae)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63d479873)) (.fork (leaf 0x19e27c4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x114621440)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x124898)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10960b414)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12b826)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb8569236)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x10116f) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x202384688a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf25dd256)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12581a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x2bd))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcb58f240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xffdf825e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668c5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1368bc)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17e2bc4f88f)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x105603262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11de34270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc05792f0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x72064)) (.fork (leaf 0x1722844c889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d82a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee1cc33863)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10de14426)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcf597242)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x102dfe260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c738c)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1378be)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc758730c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfcdf23e2)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x102169) (leaf 0x113e2043e)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x20220438841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd65a5348)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11b806)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x121e3c272)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xf45e1258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf61cc2d853)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10ce12422)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcd593242)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1308b0)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x117e2826c)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da394628a5)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x10f18d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe0dba372)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c4f897)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x111e1c436)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd4da2246)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e821) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x112a23)) (.fork (leaf 0x16a2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb5563234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11fe38270)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c71863)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf85e925a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdedb624c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023f44087d)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd159b244)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x103e00260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11be3026e)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfedf625e)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1622bc568ab)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x114e22442)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd85a9248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e891) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x109e0c416)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb956b236)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x10c16f) (leaf 0x13a844)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x245a202c2c3062d100e4c4841887930f246b14401879235821fdc85910ae24921fcc42b08350fb620d896b08210fae48686b10bb6243430381290c090fa619f891287cb16740de43e388620f5e0c7841687a719242c743cd8862105a1e5cd4d086e353a1e4cd5d042e357a1e2c98f063d05b60b6890e83b72e740ed8b9e82d705ac48a43c392260a544bd8290852b0a5448943bd842e115a1ddc3451225041e08385a3122d0ea648686b10bb60ea21dbc41512310ea648684a7111e18121cfc90f0b66186217dc20d0b2a175c2c742f985f60be40d9439d92261cf4451876a87271114208437f8fa20dfa1c7c33106320e2616682cf035905ae0b587a506ff1f540de4079888a01e40e1437b92de19821bcc44708210dde3c88795035d0da6208836385960b240d643618ee2244a0b5c9150f4205ac3d242b785760adc0d6435f85360a840d943599af6362a12fc25f17f90d5e12f8bfa86ab097c5fc435384be2fda112c22516290d361128b12868308945884335844a2c3a196c225161908f611e8b06862708f4582430f847a2c0a185c23d16010c1611e8afe847f08fc5744303847e2b9a180c23f15c90bfe11f8ae285ef08fc57042f380162b62177c27915050ba613c8a8085cb09e453f42e384f229f2170c24514c1096612c8a5085bf0964527425d84ba290a144c25d1481090651982890482289216ec28914410b6e48285a485b3242426442d7920a12b211cc9070471088e1118703122d0b4e3898848858b242c03f834b01950afe16281ac857b16b431042a7846a0a32067c0cf12150a966078c11046f1c5411b891284bf2fc40008bf282c7058c487424d914a228c48780431225008e13b802304fd092e45188528487296452d806f89fa01bc48a423f95ba083456f423d95f62bf408ac5b9022a243a117caeb12b62bb2112cb0904222c2a062c529122103065648ac712aa2a72005c00b15862aca005c2a5018209e4542826f14ee097c533825914ae0314117823d047e090c112800b1b12361c4f3400b801627d2112c2251405090e1258a0c847f090c50d423d847e28aa117c22f147503161268a48818309e4137824504b2097454c8a9b150e2a245418a7314ea29a45318a5114860304120823d1446289450f8a13018a2842060ca33145a030448542a584f209bc1228aad155e2a741458a95150629d45308a59127e296a145ca9d150e253c54442898512283c0df8a10851308f4509427994f2083c53d426f848a097c532424584de09e41228241047a28d451b8a2f1446289450f8a130186284213cc25d148909be12c8a5284bf097c12e824d148d097e12c8a5484bb28f40018a3e84b3292c0e08a4c849b08bc1228a38845f08fc1178a28847f090c11f8a188487092c1218a0a8497092c1268d871b0a2792126c00b13e5092e1128a00848b08bc1208a26845f08fc1178a16847f090c11f8a088487090c1228d851b06278a122c00b13e1090e11289fe848308bc11e8a14845f08fc1178a06847f08fc1208d831b022782120c00b13dd08fe11289fc847b08bc502823d047e35fc6be89dc847f002c4f5423d844a27e2117c22f047a36046bf89de847b002c4f6422f93f6089648389f68017240c4f4400980122684005421b8012267c00542178012267400542158012266c0054213801226440054007801225cc0054005800a24d40034211800a24cc003420f800a24c40034003800a24bc0034001800224b4001420d800224ac00141c1800224a400141bf8002249c00141bd9212241449041b3920e240c48f41af920a242448e41ad9206241c48d41ab9202002a0d2c8ff0015066e45a800a831b22cc0054189915e002a0c2c8070015060e402800a82df1c9c003416b8e42001a0b4c71d000d059e38c800682bb1bbc00141558dda000a0a9c6e90005053e373800282931b8c00541478dbe002a09bc6dd001504c636d800a825f1734003412d8b96001a095c5c9000d04a62e38006824f1714003411d8b86001a08dc5c1000d04662df8006822f162400141118a32001a07ec517000d03de28a800681e7144400340f189c2001a077c4df000d03b626e800681d7136c00340e989b2001a073c4d7000d037626a800681af134c00340d189a2001a064c4cf000d031e24b8002818b125400140c38926000a05fc0070922001205bc007091e001205ac007091a0012057c00709160012056c00709120012055c007090e0012054c003090a000204fc0030906000204dc0030902000204cc00308fe000204bc00308fa000204ac00308f60002049c00908f2002a048c00908ee002a047c00908ea002a046c00908e6002a045c46f001102262368008810f11ac004408588a60022041c405001101f6201800880e31004004406d86ae0022035c353001101a6122800480cb09040024061842e000202ec2150001016e106800880b3045c002405781e6000202ac0f10001014e0778000809f03ac000404d81d20002025c09500090126049800480830234002402d81120012015c087000900a60428004804f020c0024025809e0012011c04d000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x137c61b430f861e0cd41528c18866b1384613430f89be30d2185c30b061e0a9460b430f89c23092185c4df1865097e12f830b054a3052185c4e11845097e26f8c30800f097c00384e517c1001e0038bee85ff0d5c17f84e517bd0bfe0038bec85c70d5417184e517b90b8e0038bea85bf0d4c16f84e517b50b7e0038be885bb0b741a0825d15e60c3a16ec4d9163d0a26144833506160bfc578428989b22c72121c2e309ae090c16f828905ba138a1a7c34f121511ee3f2847a87771cdc39783bb062d0da648c844306d10e4e65a8cb709420e4a264c1c109da139a02fc1c100c6017a1a3c31d068e242a234c33108d11226486862b099110de1068436890b0424244448390ae2164242848288eb084c3ee88088497149423a4233846208ac119824b1225106610486d4827f14f44d58542827b243409e8959027d105648c8419131e10522aac61d121d154e20c89188823104448c441b883624622a8c621121d153e306890c8a9b00043784215842a22e22a5c839122d085e10b88f08a93001439544678ed6244a10dc21b08cd146e107851a8a8f1e9c48a45398f46245229bc115121216ea10cc001043114be3d289148a5b084c404452b8eea244a294c76d1225148e3b7891287070e0c48b40f5841a03d2017c1bf005d0e2e1c5891687030e0448b4387870e245a1c2c385122d047e108811e82cb0594487414382862432290c13d121901460018050827304e4486451f827e24320a0c14112191476106858e851f0a3c48945199076245a28bc83d122d1456305890c8a2718144864471907e245a14bc2971225104e1468912819b033448540cb8196242a180c41312310b960e084e685b71aa44884009801211c2082c90d122e041408c811705b5097618082e515a203045698ab3156e2a8412e8a87018a2a22172c2e5156504ee09d890c8a23029c05281ac8a1f1abc27d853e82db243c084817102d914365a6862f169d0a463ee87e312490096489828d0522089c01281b289c7138c51842e585ca2aea1e5c3cb1aa514261e58d508487090c52e44d789ae29b2283c07f0402070a281cd37114e34e215dcc6305463192033c1c10576019a280cb9d0d162e7a27eccb50fae32da275c63d030e06f4274c005036513965eb820917a912665d48bab173a2e7c5c8897117110fb6631877d18c90e4e3ef8924867b0c5c4a68320864b09fc49b827a85e70c744bf831685d3245c10f843507050b863e987cf12490a4e3c9879705170e4c48c4279864a0cf4190426f8bae17740d742099222242c10486cd121d09161f68918847f243c2db8478847b0a4c489422f8bda17bc0d74225837e1262083c5e90bc206ba081c103020e2432030c05700c206b2069c90b019e2514069400b845e1394112823d04b22be411f82e905c2002c122826f04f22b6456d828b05e62a24564852f14b50bce5308a7505e62a1c5638a690176242a179ca8314e22a0454b8aa915662afa170c2e115220bcc0608aa485d30bcc06082e915522b040058ada89cb1364591422f966e2cd42728b25045e2c9a272c25915ea0c4c1a6830389b22c8212cc30309ca0b94560825905d22aaa272cad705ca2aec55942e584b22a9c552828b04bb0904546425984820b84549424185ca1394274825904ba138c12044e98486297a272c4d714dd138e4858a2d008a28ba003cbe3000e2f92270cc1d000a307a26fcc2b04aa30b226ec90b19c20d3c66f443389ba10cc48b8d2f112a34c226ec90d1a5e0f8469844339a5e0f7469843cb8796353c2198d4c8797245c1e58d4f085e35321e5c3cb1231136e6b5821b1ad90bbe6b980091ae90ba61708a9705de135c1378a7285c30ba426d824305c1136e26b8a7089b32c5c48885f1163107be5ce81ef173d135e534808114d513565638ac90b0615f40de44d398ba31c46398c6318ca315c4c28c4c80cf019c02f44d1893a14ea267c1bd041e06ca264c4a30c191316000824f0989130e3bf84c2898f22744428880898b087410c446986660ca4234853e89871e140de44c19116220225fc115010219f40e144bb8e5e12e64448880873f0e7c0d740f1921e187408d80f1037912d648b883b139220f2259c79f1229046e487847902361872256c2b1055606ca02cc05900ee06ca250ccb5196e0bf43f28914857f0b0415f4027804e00ac0db442f885e125e2198916882f105c48c406585da01941784495902a205c0d744938c0e2432219c8c708662462023c7390e7606ba022c047008a243a248c37106de06b2247c9150f4a27243d3448d8f422452245c837122d12260e981ca80b3070c0e48059090f07540d944858afe1604492448390ba216442b885b037a15e42bd89248903345c42f8d1888ff1f843f381bc88fb0d7c14a447b8fc21f7c3f381bd0c6e249223cc619121d011e02384c5122507865ce81e1173d11de2c28587124911d6278853a88e735542278d5688df16cc0d743cb9a9a353c1e588cb122911b64308865124911ae40e881b035d11a627b891488c70a44489445d96a62da20eccb9d03b22e7a22bc9110b9e1aa222ac7a912290fe61ad83f888a71c440d7444b909a273442844378b2e163a213c5b31091108669f82151a810bf665a82fd196d103e15a8414881b0ad420b440b990e3272204cce9042633aa200cd590801101e4058415085a)) (q (ReplayFast.packedGroup 6 0x137a185c60f06150c3e307830e8abb183c2ae42dd86ae0b7217bc35704b9090e121835705ed09661ab825884bf090c307835704bd13661ab824309b110ce1ab82430865132e121835709950cb61ab824306590c161ab8243060903061ab8243018110861ab824308422e4a276c00b09d9139e00584e686ab140c1aa43538a060d4a2bac65b0ae915ce32d8572866b195c19a43418cae334c1a0468d8cb633e2345c5250a4e06ba315c1d91751124e4418887124912264868489094618ac2494689837a169c384884e8d0714e44e2852e8a9f24342a78493936e124a338cc6305623192336c24f04a606b2335c90f122622a407885f487af246422383d6853f090c1ab830508ba0cb42868b3a853b0a7414f89228ccb0d7c11482968cbf244c15d8c708cab0aec636447b88c2246447b89108337066c23d434d8df2122a005c357069a197c59c865d0caa002a32fc2dd001519760bc8b248cb733cc40f8cf486af2bac0818aec8487196c12184a906ad196e48683570072090a32bccd7066e335232ac25d04b117ae2f589148c1b143459343cf879e040409d416982d22142304c609121d0bee0d7846b0b6a0bea137c90d035e09bc2ca860c8447245411184fb091919064d584548c7f1c4c42a4607845a086219bc3370fe224520b4c16910910cf619f833c8513320c120cc9b195a181a0becb4d02fa2d3a060c24101820a220c6c18d124918be636862d9882315a0bccb4d02f22d3a186ccb5061a32da314c90f0b5a214409685508c4b242c30dc07f0195186630d890e847f243c11f85b70c31188e5a6863d169d188630c84788c3f2dd45be441d885a107223fccb508fe32da07bc45501ee1232291c9130a46272c1b0461d969a18d45a7461b8b6e229411f861981ae1542303c56f0b0615c46668573066a181a30bc6830d122492309ccad197d03c605780ab01ba03c2307cbff04423002306c51301d21452305c885111a24922f9c5f312251826452823e8c0f15dc67c85ff0c0b340c301cd0f1a3917fe1aa83530792138c181840105dd17f634381bc8bf71a0c17045f996fa2e422f9c5f3139617d648984b711520d822f9c913096e22a429144f389e60b922f8c4ef05c917ae1bf81bd0df6151a2dcc9171112202c2dc45e988620c022f3c9150e02235c24645e38fda129c2f0c4fb0d6e14ea24bc915037a0dfc27c8546887310e424b45df8a0e175c08a88488baf113408985068b9b1e243c389248b73245c2d385b88b7f16fc17640a3888e1042050c0a1014606b2110c223044224522e5c1c712be07222e4c919088e09122e3c919088e0f8a2e2c8c3123210bc0c784168b87074c08483f88b83120c2d384a3027d16fe03f890a86470d0c04e83228b7b03e408780f48b77175421b45b9922e11c428b86fd0b53167c0de45a790b621740de45a5921a05d401a813c87f3072c4a481cc83f707ec101892285d3245c08083db043e0ba44c98380806300c40518123005d013e1fc8918809b013c026841087c70f8c48c45a39232111c208859b8332065c0d64593821a03d22c7c36d06d606b22c6c13912c204ea2c5c17102ea06ca2c4c90d03e603e409d415d8e1a15320a9c15302ba21222c1ccbf19820bf46548c8b192913ae6348c7e89c330f462942df987a316212fc2df04bd137e270825e89bb2e8c5da44db97462eea26cc4211719135e5bc8b8c899f2de45c9432d865a2da217bc2f7168913365958b4489970bdc59f446596562cfa16fc46505be137c5e6446588ca13745db44658866136c5d24433884213645c744218842135c5bd4421865a10cc5b5432d860a10845aa430585ee0cb45a042f7860a0bdc59642b185621e0c3c582ab099d114631a818109d50f4e2ef8811041a16cc2cc83d28813200426643cb91de169a1dcc8fb0dad0d6647d85bc841723ec2654135841604d211dc45104750c4e23283b884830904189428984822adc1448409159d0c16120830506b22ae21aac355079515e66898d228aef344c690457599f634222b9ccfb1a0d15c666883408adf32cc662456d996233122b5ccb3198515a66588cc28acf321c64f4565991232722b1cc5f18e915866308c748abf318463b455d854a3122003cbc1000d156e5e180068ab32e6c5d6455797322eb2284cb9b175d13b65b88b8489cf2dcc5c3400b80162d821a6c00b16bd0c4e55b830484830c4c1208a8e86272a2c55142ef9aca0bba181cd651ad1096612c8b4885bb09645a3400b84b2002c5a5425d85ba2cba12cc4e706060d34189825d04b22bda273c2dd1665139616e8b3085df359c17743c99ab60f221e5cd4b0795138e6a4850886ab34ac1aa43539a4e0d4a1a0ccdd06810cd666d8334854b3034152430f98160c3a185cc090615097e602825e800f2f4c00342ff97a20bfa171cbcf05c513865e582de89bf2ecc26ecba109b72e2c26ccb7709af2d9c219cb5108432cf4196c2f716510c16566828885ef1024210832d060a2bbc56582f68843136458d4409956a0d665458a9e8487287c1214357943a090a177c35705de136c6b842ef85de35e21abc35906ae136c6b7435785de35da1aac3551a7a10cc69a4355884235121a9c3531a7610cc69943538842350a1a0c34109ba339a1a0c40919e10cd619a84dd19c90cd62048cee854b0cd41a082a518350d062708c28866b) (ReplayFast.packedGroup 6 0x1f8e357850f0fc604fa3fdc46b0b6a212220dc919083e10ec20d47f991d2202c38988528fef246420d896d06011fce4858345062d11be237875c8fe30c643f5c9510641152e19b854a8fcb16b442e875c8def195c37b45fd8d0a17f2337c66f0db901ce03980cc8fc700e419b82768fc323a436e402f806600ba3eec101085a0e0a3ebc7a505860d0c0cb87cb8a220c5a3e4c343080904be08e812f109d1f163d4877d16ea10cc0ec84da8f87079c49147bf89b60b8a1a4c34900111eee62686db189d139e3d48b6f09cd12665cb84988f6f23dc48c47b58a7e26942a147af84aa031418b83431215164e07d85928f532d8c0c88b648c572e245ca862a8f4f246421582b906011e9648c82c3088e1daa3d1c097122612f43814773922a0c8419987728ed724643b5841087170e2c4ae83868f430a0413f479f8686242a3ccc6050c6d1e4e3608d0e8f1b245c42d84708953137426f4039895200e4486454b807214ea0b7c91710b6152a0b3c16702de1a9a3c5c77d0a1a24340c386df0dcd1e265ce81dd173d1e1e5ba81d916fa1b420ddc42d03751c0e381852285a30b4418b4785888e141a3b2c7650efb2a1c0628a888ef72dfc5c88736881b111c20647798c6e316a3bac9150fda1dce27d84b28ee3027418e476f8e661cd40d7476d922e2224238476b932a105a3b4c6490c9606ba0f2c35f03ca0a723b2c0c115651d26452880b11011d1e3a387490a751d862f6851c8ebb213c4e788508d07040c080848a8caf0c9c341444d889a195a3adc235089a196a256cc63095a31923abc2e3174e2ee23aacc630bab1754632475380a6070a386c285050609ea2b8c2df0ae115d62db885485ff03ec1c142e38aea0b8a003c5750a122e5c0038ba90aba2ef42b182ff081618dc2b48c5b0ae631c42bb8c850e1a17fa26fc57509bd18162ba82fe8ab715d42ad42f58aea001a01ec91708560d6c1c5402f814e00f4017402d85ea00b417645658fda129c29d44d398823174165855f190a159464c8569195a15cc65f8577066a18142ff42cb98ba134a02fc195059601ec02f475189fa328230fcba90932140430f4745921e16b431885508e7b318c3c58c648e6f07645d3421b8852086a398c84913ae212a25bc4b70f1614a235fc9150d7e05aa346c9150fa21a32396c5a70e16214a395c1d703a2248a264c4ff0991042e0e9810b038d1ca648983ef0086104a393c5b50a390f861ee83e1122e222c486472591ee2442391c07f06860bb22bacbc703ee2f1212cc57504b21c845a1425984b22d6a390cb4d169e2cec4b38b38858f31ec1638c7887e70fcc45189128e3f1b0c488471d90ba24542d384f702d51c6e48686ad0a251c664898043068a104a0bbc17702e6248a172c4f105c91c5e1a783208e2b095418c470d993234746568d0f197e0cd4360470785660cfc3074705964e0f644868b5716b205e459c84648c4f0ccc297460f8492183a28ac90d0c4e167428a4045808a242a36ec5b7114a2122369c03904491ae612681628d1b1bfc1ab45d1808e1742341c32f1245183e194832083d72e740f58b9e8ae331b415d86908ab3246421685528a1315642848b9d173e2e544b88b8881e714f4079853a8683003c00a82bf04560cfc176430f8ae20c3a185c341061d0b8e171830a85bb0b745ad457584b22d72187c68d0ae90a96187860f054a312a327c30f188d18de1878c448c0f0bf448a847f0c7618dc1c943f3914a0fcc48741f783ee1ae4486428d8896244c428884d115a08dc146419b8026181a04dc09b0da504b6096819a8c831fb4382409f813e1b72051c64d1232193c05145bd824216f217dc0a905f517563c184ad0f1619022cac68312290d761ae82c104621312266c6490b2a175428e442f88c210bc45d841687b3139426643d587b20f54491470589f61c0446b87aa866b333419a4703808e244a08dc90f114a046a303c58f0c0d1bf6486849d0a251bee2cc851c82d305a40de46dd81321e4438886dc8def0a7413f46f18e1618640de46ef85f606ba376c36506ce06b2375c49b04490bee04d80970c8a0bea2b9c5710ae51ba615682af12451b9e182832d08ba05e459c46e5803e005c24380730b9505fe5a6817f169d036e06d890a8dc714fc4d185408dc3194c32881ae8dbf2b2456380db12150abe63182af18c91b7624a86f90a990ab663282ad18c51b6e631898518c91b5e3a68c388aa72464180898d0aa50e76489871307391b56486814312760502323c6470a1617c2169c8a305a51b4e1bb84f2808306d402081ba8da32e445d346cf86a61816346860489a7134c32f448783a6121a366c919088a063c20a423d922608f44bc84628ba312f42e886c9893a0892362ccbf1a3a333468783350d831a3468146bf89ee06f2354c0cb129603322a5c54b122d1a9e42989bb10991a8e03f82f08d3f1abc27d853a8a97152c4db84708d331f9c2d3869780060c1c0d946958e2215320e3c1cb1286071a349c07f01991a46626891318da31bc1f68c3909c1061e5a68b4f0302061c0d9465b8696195e03f82ec8a2724342d0888b0a25190610881bc8a07031416d4357922a190429c42898a06195c32d8c73190a31b4144425d86ae2cec487890d164e05e412e8b4316ad090628186570cb609022ffc5030bfd15c632b857089cb0d5c27244df8c1e))) (q (q (ReplayFast.packedGroup 6 0x32d465b82890fce318c62d855f081630e46508c41058e315c18685d5051106de00382c3050e111c391890a836306dc4ac81b8800f0b0c23d891111ee001c21683d6800f244447b8d470586244c124847b067e0c84193832f0e0e322c00d83f107ce331c3b287050ffe07640c784470e560f5c21d81fb07fa245c2408cfd1226092415d8c4f121a227461c8b2705ee09644008b831a1632842738d25020603fc0d88b7516fa101c48b848119fa244c15d8c4f1872342c6508b2705ee09642738d2507c212d442e8697000d101e44f8307000d0ff61fe814d039e01fc48540079762001a1fec327065e243432b817703e21b521fac45d16fd08ee04085ca8473172c096c065090d044632b827c81ef149432982e5121619fc33e8723046e2122045c5ed0a9a08ba00dc911047211ec488890f0bca0fcc161818f088e101c00d87ed11e623d447b842f0b8e1e9448b88890e022204245878d091a03dc23887af025606f42788483094a1dbc09f85b30d36188200dc2c3031e111c203847b12220fcc47988f511ee17243d289170036022c48785e50d8616dc11f85210aa2242c03f872305e208dc33786dd109e19fc24185a7025a229a045c90b0686022c179401b831e11ec48888f70f4a245c2408c3905861d945938b3908ca331c17b825909ce200438287ff17061424685890d07e63494489833f04920bcc19080c5066e2ec417a855d0036244c0c788f70f4a245c16185c7088e23d44798407121e179436185b7047e1544088884f046e196c485401b971218ac3cc801a847323dc48c408b87e601fc39180a5014e019411b828700ba06b411c80530476070c1fe808b07e9229e27b851a8f332ef43cc46c588ba135a290c3431215044642b81110b4d107613982710a410e7e223841c820f243c083839e8c6b31b44018c948adf1c043b642419226089c14d829483d72d345a78187041e18d200dc4470ed633f42e38c8b1872351c6508913189e0aec2b18c5b081631c4144817318ae07ac620801700360b8c0c38bb908ba1dea0f5cd4719421dac20b8cfd086209046458803193218bc65682e30ade2ee42b981eb0aee0c1c36285fe91432ee417141eb803a00840f58187174e11745bf8b90913f00d4150827a880f207c40c84068def08ac10c44d38d5e134a21dc43b0846105a13fc2490ded086e11b829483eb07d410d427d84fe24ec13e441d8dda1072314c917085a04041ed86ed070505a63148168913b207c40587dd922e0f6c3ee4895831e1e12449c0a500f6032a301c5770d82180c2ff4891904a1152446c3670dda19b4017414787620ecc0d9411189ee123c0888291028e14fa442c23705d9156640589c1114612ea0fec9190dda15620e2c07f0e5607f40e2487f9a2e217c68c45b98b6a1bea257c4af122d16462c885ab0ec1164e0cb8592895f235c2dc420b841612ba354c8db10a50ce603f86a883f307e419c821a90fb16cc266487b91aa234449247dd8fba245a275c4e109d51bd637a86948de323a448786f10db921e6198827690ef1bfc420454d808e1532439c8f7122117462e180588b9b318c2e68c6486470b0c1988322877f244447b83be8047075c0e886570045145648685d3111614521c5c38b122d0f0604a85d086f30b0c1bc43bf92320efc1e082c30b91142e329850a90df236c492486d8b5a21b43ae4717866e0d3c38b831b1216029c1c4486b937a20d2433c44910a520de59c8837121d2196073853e82b30564065462f989e244c61c82bb0c5d218e293868b06ee20f2430c7130fc10576023815c8a17142c172484784d604f2421c80b0b661d744158760907f07dc16d4837899620da3c7c37f09ee123a112c4bd04490c6e19b831a8c771f3c1bf82e107f61e3c31d415d8df220540ae483d8df205722f3c4fb0bcd20ee47b8910860f0c340d98cb5060e32da41cc19301e920de22e860d0dcd195662789131886315c32a4835815e02dc2254697996a32dc186869708fd208605680b508951c3e48b86ff0f19153637c870f0a99205e3f288138d1a1afa31ec6f9091918d631a863d037912c625886eb845e1bac0d7444b8b4e214c22587090b5e06f207ac0f901e920361618244901323a416940e9900e150406480e90aa9201e06880ed0aa920162d7844a8ff71c7442945e992320ae42f4461b8686186a3d4c37f0f551e863d083208c7718ec10a478b8ff606ba3c0c783037906360c2818c8d0b08dc42789bd046517d634386850c2e1e040de44e381de17d2212c4bd0da51006271840080d7020c32b892300d60c8220fc41f084a248a3bec43911ae0e0a269c4fb0bc612ac09d44738f521e2a163c2c708e6134a373c7a90efa1b9a003c2c708e6001a144c2c708e60a2214fc7a90efa0a7a120c473048117fe23985fe89d70b1c2754567858e159a205c2c70815090e3be824284bf1ea43be825e89b31df43d484d888671df43d4843289971df4265432d8efa1ea419643058efa0c12060c77d018111763d4845c88431ea43be842089db1ea4276400b8f52002c5b88b86879311cc1e4440188e61002401c2c7190520063d48b6e8fff1ea45b64173858e3212034c65712460cec190402384fe008c0348486828307c40b981408a9712ac2a5827e89571fb4255853a8bcf1fb42f3438d820210b41c647fd89f61abc3f180e70a75) (ReplayFast.packedGroup 6 0x62c04f84f707c211bc0de8549084a1e0c13d897f04e91b96418882d06ad188e6a386230e7a117463884cf02e62e9c64c8bb90ad60b8c6208c5718da200c64a8689995e1b92335c7e506fe123c27b84f10d1216cc02346458d7a19aa25bc68307a61abc27d89130e261f9412a87390e76011c13e876909e613fc20381bd0d7a12dc32287c710a51b6e287865709060ae443383e28d6b0dfc2d384f70f5508e648987130eba214c08a88eb038e242a0d8c239090d0016486824908c20014199827d05020b0c190400587e6000c48787e51a4a2c9c27e8911176223dc230890d0e0e322c54e87650e0a1ffc35a8b75031e07645be8c3905ee09644008b8309322ef4302863709ce142417a855d05761584205877106fe09240028c8b18720bdc12c84e70a120bd42ae82bb09322ef430286370ac2102c47b8d4708c2331c1f9890f0fca2ce43b2846509fa34941ed8cfd0db602bc31184d508ba133c5d38bb905c631041658173193215ac2b98641066a32fc2118803058e137c26e84331565001640b848f113e10e403784f7037a001424381b08ee32ce454e876508ca243c61c80af0c46135422e84cf174e2ee41718c41059605cc64c856b0de6200c16384df09ba10cc55946f39a8e331c21186e5997e0cd418587a50c811b6e3f2837f102e123c27b8549037a059c47582c30b891ad63838249121e195c199827d05020b0c19046578d3e143c07386b48be7092432b446f891e164c278846e8a930dfc2d385490379138e27185f301d6150a35ac8d7102d1a4637985468d07235c346440f8c86103a33ec42d0dda0c0232bc2b906521e82211ccaf084632522e8c4470ba1191642b83fb05c21fa424746419a16245c67e84810c05188637687f68c1f1f941bf86408bab117426744d989b2076426e45b9869e0bca2d4c2b90c1d036606c80d28b27208c448458b9016245a2c4c8e90e22206c36e45498e161bfc2a44571846e00b22a6cc6f100512be3f4850e88e7310414343e987d22e9a228c329063d108e3838c8a81c32b240708ac684bf097c32a405182ea0142207c6af080f270416d43ff85ca06ba1fec8f7123104e6397825502710a4648b888905210fde48c82c30ed50a4627d87ed122e1c0446b864108e2215c24187b50a821ad42528291095d016e02d890a87d314045c4437386e6137a1dec8890e910ce619c890a83c3045442841dd8242164a0edc5a90969018648c82c30f4a168c0cc8060822309240ed81e103ba04421dac0bf015e02dc34441df8b3e12d20eecb9d173e077c0ee835e870f0d0c3b84375818a1e7c17942d9808a0b62155c7830556137c0f583738d8a137219dcc6d18c62c9c48682c718da137c63284dd0f060aac0f58432864719142dc431d870e26541c040a1953a2c9c050845d000a11ca189c6ed09890c266318c650e7a1e02163cc390ae10b16432853a85532c9c486890f167605e40ea428990061b6c348428798ae017a120c1d9174d07e648c8443101907d610881b28007000c48888f71232110c23082c3073209120ddc5110f9106e65de860482730fa4202413588b20cbc0fa4133820206ea05ccb570ffd028654e8b27121a1174373861d09a9022639581b8810710c4207406388a22d3a02fcc6d1005000e001891911ee244202dc2010589000e488813911ee000c2ac8917085a118416183d6800704e4488890d00060fcc01b889d08c2016c230800304aa0c8c485405b83160f8412089c111ee0b0c43c82530662093c13a808300b6018c090866d0142017c485406387e60fdc1ff81350265016e1278331058607e4486803703e604f42c4866d01420654031831d017210ec044833b00b6248a099c133002a01542d1424185060a14192423985521caa0eac46508b906de12a801a8343064c0ca81ac8273118400189130492244c00dc2c30679000e488800311ee2462001c911003611ec0018139085a0b0c47b83d6831727044404139827223dc48c41719112202c4e0888082730b0c48b855912260fc41f3893d067e1c04124824106420cbc136832704e609c414a822b088e23dc16189171112202c4868139048a245c405817102ee162c211843b061207b40c983bd06e6217c1ba8313076904e609e8121024606b40ca843b085e01a434181f10271000e488800311ee24620a8c18b029b04342834147828e3462001c003085a0b0c23d83d711ee244207bc343000f14441794003800e24341618c3908f6006c0bc8911198e2c9c17b825909ce20043b287050ffe2e0c2848d0b1a4a245c67e8481036e31340c78447000605440a6815717622cec17a84650aba11745bf8499177a181431b88f70eca119422e81d91a8e171c1eb8c8b050e0b8c5dc8ba7099e242c5ba807f0352073a001c47b088e0b0c48b85c5031e001c486889d003624441f980f700062444161847b11ee171a001c90b068608043c2807f0e461b942428115021a08e417882370006213c34c85a709ee0bcc2888627049e1fc207bc447031e245c16183f301ee23dc04583d70b92068412a824f11020f842d2890b0686080403f82f300ca1444243810d039d0686223818f058624344858343040201fc3e48723014e0194052805d035a03e408681cf03aa06842c586d484c32434631867104c2098c0b8851e850f316c2af840b1872328462082c718ae)) (q (ReplayFast.packedGroup 6 0x120462782bb18722c9c17b825909ce2004018825d0ffe2e0c2848a9d0eca0aa45bf84990ab615742b18b3b121a00140bc8d0b09fa3494321850108c223d42f9848319161a0c3ae840b0b5e13545598421174e050467e88330dca17ec33040fd97121dec5df86050c6e316c63881730ace09ec14088f508c217cc6458683121608040a0807319fa0d7c37282110faa0b842bf81bc80fb244c002890d00fa313c48982bb18722c9c17b825909ce2004018825d0ffe2e0c284876505522dfc24c855b0aba158c07e8b75099e09045df86050c6e316c63881730ace00141f383f11222000c27e890d1a4a054c5c48111031e135c26d82e30c5e200c64d856b11ee1184379407d922e1f74230890b004f09241a2814a8047245c1ed842d02020e0409a8249113e0f9c1f8818f00fa008c09985cb03e2009c13f83ad075606ca0a9cc4f12260aec61c8b2705ee09642738801006209743ff8b830a122a743b282a916fe12642ad855d0ac603f45ba84cf04822efc302863718b631c40b98567000a2cec48681791222000c27e83f31a4a23a447b88f311ea118455981491592120c3ae88530b5e1c2c26a414b86ce0d942888317059e0e24091888c8293244c3e282e30c5e200c64d856b031e1bca0a3c6b30d560fea08ecb9d173e07bc0f3827e81fb244c002893d01fa03140a540fd9226000c48888f71a8e092462782bb18722c9c17b825909ce2004018825d0ffe2e0c284876505522dfc24c855b0aba158c002893d1a1613f44868d2501fa245c67f83db0fc6227c0a38913049203f448b891100060fcc474864708c2242c08e8913068a118412480c70d3e0ccc1618320823b04740a98677081d051e5c4877b177e181431b8c5b18e205cc2b3890b068a0804039814708c217cc6458140828f051c68b4141998e244c15d8c4f18722efc302863718b631c40b98c990ad615cc2bb85ff1a3a343c3608335197e108c40182690c5d0476474878b035e08dc10682c303760d9410c40fd82ae244c001891109f609240188005127a24341f988d70282242c1a2820111e623d4230887102c201cc24180fd049206fc063869f066609f4190835f071204840b640fd81fa053c23883db0be6123419983c50642029c25b40fd9226242c1a282490e7e1da43a083590772235c35784fb09061d740af84b5108219841ed86ff023a03f40a481bd08321ff428183c482c3143c19982c30641057e08b859f0a6d05060ab891300062444357824907e6190c191846112160d1447988f50282244c1a284610492031c34f833305860c820a0c1410906143c3f4831b07f61aec2814157938224420a5c05b12250506474864708a6214a039c90b01b601ca042c59f06f500de285878a80630014488890d07e6055c0b0814b010a00dc23081f3027a1b541f080f903160954018838f013a242a042c00502b6000c04288611216063c3c2408587e624442f2815f08c223dc44083e1000a052c0ab890d12260fc41f3821b122e1f7409e8135020210b41b38365006605041c08389035a09fc0ca8085082d086e488815f07e61794230888107c2244c2f98005029605840ab80030436057c001809f1222244c12483d30d1611ba10dcc8b189e244c15d8c39164e0bdc12c84e710021d9438287ff170614245ba8b7d0932156c2ae8563081623dc23084fd1a4a063c2a583e1027a244c124821b0a3a09ac16183208a972e243c38bbf0c0a18dc62d8c7102e632642b586f3100618bc1718bb117710fe60c781a30395057e001815f12262184002818f02b61e144854269976222820afc0050006057c0ad8861031e1e14485415f84aa24342a5800507ce0fc412a815b0296057c0b0815700060cbc19382690436063c39583f88a9709f4140846105860c8225bc2cf096d086e3f0851d043509a613488468a3b0d1448543c586660f1418d446f8006244448683f308de09f4140846105860c8225bc3890dda0772237c3330652195a228c37f05c21aac2bf853c800b24442288005066211841c3890a88a323dc48c43e989fe13ca1c3c2c3070d001648883e9121a227400243e991ee246213dc54b04f50cee141854b0e190016488800307e60014062833b122623dc23086a508a2243c2f2846f04aa062c43185b307d21d72237c90b018a1f22228c91708a2094c127806088a31f24485443d974e1efa1f4c8270a390cee002890b018a092423087c884730ae422840059222001448b8461031e23dc3d240a187d21dea03ec07d07b604d40c78249010e10f4011827f03e204ca002c91100060fcc002890b11ee351c23088f511e6244c6638c4d121e1f9461c8b2705ee09642738801153a1d9438287ff170614245d882f50aba2ce423284fd121a34940c781d90142244c389890f0fca179448688d70db60ccc11c82b9088e0f8a11cc4b70316220c19d818f12261c4c41288530ff208e447581a90586105a19dc35706fe191417040a196ea2df424c8bbd0c0a18dc62d855f08de0ccc05082b90b8d0286645840b0c460dfc050825505861fc2050c18b156602842678ba717720b8c62082cb18ae05cc64c856b0dca33f42b98641088e0b0c19a842f197e1a3465784d5192a0cec401446f83b2063c23088f71226331c626890f0fca179461c84fd1a4a11bc23088f70572171a237cc8b0816188c1bf866b091e) (q (ReplayFast.packedGroup 6 0x11ec48c818f13a6270417284ff01ce13c448787ed0fca047448787e512321fb4355869b0c7603a42478549037a0ae41f1844902cd047612584a50e861522073c7a5122d01be0d785b30eba1d84081812b01ce23dc48c88f511e61fb438088430906215c35a84a5027e150422881f700de115421881b481cf1e9448b40cf8906169c27b87b4813f1fb429d8747094a1ea2017c7350e6624643f686af09f61a7c1488747094a027c252860f09f61abc48c87ed038217c41f48081004e00ba04fc1af041a16441bf8547057210ac3fb83650083242c28883ba805f2464080842d031e0e143d3886d0bd5009e485834506ca0d9c3768511007e032c1048406800b24340028819113a2462011c68b01a21baa002c911000a23dc48c401b84a600ba002c0231222000c00d80c5121a00141f984610082009c48585270a4a1c4c47480330f16218c00089170fba0d9c0454027831e009a045c2c301ed010648580c504aa1f22013c90b0686009a019c5b5101100c60cb81990cd9008e011847b06620e1c48540279216080403f81590f09008e2308911004623dc48b818f0f49008e0118c4d18722c9c17b825909ce2004018825d0ffe2e0c284876505522dfc24c855b0aba2444001801b004e2dd42678241177e181431b8c5b0abe022c61c8b2705ee09642738801006209743ff8b830a121d941548b7f0932156c2ae802716ea133c1208bbf0c0a18dc0118c4d18b6157c48880030036331c38984fd07e61cec39c88f700662e240ec84d709b603f417184df18820b1c165880302e6326c2b3856b08f60102045c3f303162dd466384fd1a4a23dc47a846101162e240ec818f09ae03f426d84df05c6310c16382cb100605cc64d85670ad6044464a8c8b0572111c1f1408b910e220c04f871311d220243fc850b006620842da88591046209424184b108961ad41bf84f70a0a146c038c7e90d1e2492020c18f09fa34940888c9519160ae422383e2806f1d7442988eb097d00ce4748036804f008c4888003003600141f98033023a1c4c0c5809f07c201044438883004e1abc27d88f7121a063c038864b0c9219643b4808b096223d4230890b0402033c100818f09f61c4c486826301ce063c42e84830b4e0dfc09f851b01860204291807d03a60ac2067c27500721b4c2a1804509061d74429811511d6236c0e384770352105c18a8311019d01c601387130316027c1f08041110e1abc27d88f500e2063c1f08713121a098c485820101ce221c46b86af09f6120c413850f0cc21fa41fd8131080d01c613a80390d3e150c3f48070823b0fcc001891100361c4c01180330316027c1f0804108c2242c16187f08223351c34440e78eba214c08a88eb038e0fe40d3858c80e3120c42988db092604dc203404191ae1abc27d833312fe0ca434f848f091a1ff41bf882f104a04bc42986610f5a1da40618466806721c4486825507e6000c488801b008209f447b8713000a23cc4e088f508c200cc1f98027121a0f6c1f980410e761ce43b4825511ae1abc27d8713031e01c4023820d0b321bec25a848b06f62114241850f0e2e1e6c3e68447047500ce3f18277090600cc3ae885311d6063c39d87390ed2044427980e712150446023820d0b320e243b584b481cf080425f4071921a0704279890b010208043f88071059a021e09181210359010639d87390ed2235c38983330652010434f850f0be2039c0238591102501c6486893b07be01c40c7807d0346069c0a18175028a06c404381c280fb111c0e4404191ae13ec19983290d3e143c24780e70f621fea013c8d70d5e13ec38988e910121fe432188350c8e16d404580471102027c413878b0cc212c42fe40239222006c0018713000a24341f983f107ce0a14141827d065e009c011891100362434142828304fa0ca46458c39164e0bdc12c84e7100200c412e87ff170614243b282a916fe12642ad855d0576000c0138b75099e09045df86050c6e15842058333000a0f9c1f884fd07e6349403e8b890222063c26b84db05c631041658173193215ac07e84df058e200c47b84610de5008e48b802307b6040421688e90e1a227c1c0885300660ecc1d883af0c5206cc13f819503e2010207ecbb109b901f638988e910121fe428588210b6a022c0238881013e164c3c584b106fd009e142828304fa0ca4199869f09f61abc287833b01ce0f841ed891711ae204c38e81de8037009c489824908c2006a013c07d122e244c002890d08c21f74013890a80fb01f44898249000a2444001890d013e03f4062868b121608341a2846105e600bc1c440fd87e6244403e818b110e220c00183e1189e244c15d8c39164e0bdc12c84e7100200c412e87ff1706142454e876505522dfc24c855b0aba158c00283e707e22cec48681791a4a03f45ba8135099e04745d38bbf0c0a18dc62d8c7102e6159c47b88f508c217cc6458d4712260aec6278c39177e181431b8c5b18e205cc2408d0b09fa2acc0a0814919fa2b2456386e50fa611da017c123005d03f61f9891100fa062c4438883000612041f089130492313c15d8c39164e0bdc12c84e7100200c412e87ff170614243b282a916fe12642ad855d0ac6001449e8d0b09fa243469288f709f61abc3f18d4701fa000c48888f71a8e235c1f9807d03160f8448982490fc61abc27d88871106) (ReplayFast.packedGroup 6 0x95e160825686930a6c1a44357881615a218ec18f0b950c0e243831c83870a6c15081c2845308a414d82988407245c2ce885d096907a61018302838707a40e14349844e0a5a12dc80f04b50d060d080e6867b08dc389871886770a8c231432b922e169c28b870f07c9035619f804300fe080428880d482f705ec0d943238076118a18fc511063d07b60d9835f00760a620f4c1ed03d206ca18ec109039d064e0c985bc81db128c09f80ed0a9d0c6e2e0848309ee1b8a18cc49d027d0c560c882da86230fec42a4303887e0d22180c6d111410bd602c803b054208f202dc90b0086111c02d807f06821442177c3450f950b9623088f71231072e46b85990df613ec357811506f6072a0a1cba702850b8e376891685bb0f841ed858b031509c642989bd109d099616e826504e21faa16ec26504e20c62105c20b05b10966056859f04b10b56444872f0315090640582408427149c109413b809a04ea13fcc4304fd0b2e4ea8774858f31c40ab42b787da30e212bc2570ded0aae3bf85f485530cc43f842a58d160482143c913189e0aec143429189ee05d2142c76f09710a0e15b81e485030e9c01e427f98ae18d213ec43911921fda135c2c304d5000e1df800284f308dc389872284d70d0c12e4269833e067426942638c9e316a12fcac908ee2b1a12ec4470d45053622381970299096e37c869484b3190c2fe866082b3056417741df8b6e077a120c86b076908ee48886430d860b6a117cc3900be15346318c650556138210dc2b50799086631886331249084e3f6849f0d3d07de27c85050a35078e2f4899703c5047640a811c83e7030423241ef98e2052a0f3c2b903cb0ca43f8400380060e642308003122223dc0fc41e385720f320e4c4c30391077e47487130e6107765ba8b7d099e09020ebccaf197d074e1ad842d0d99071e222818f0d9a06a40e341cd96ea10cc0ec84a8836f06640db41c98b0214b20e1c1e503c60a720aec5ed02ba08ba0dbc20100f106d605a80ab0d7d06c6292850a834f2e745cf81ef0f85018e0318b4c83470cfc202419b87120bca0bac1bd06fe146a0b9c527012a12c20b6c81d0c9216420b3c55b0549058617a82a482bf156c2ae415b85ea15720acc3c90605055e0b9856682a705cc64d414b82e632620a4c2dd1001051612c880082872efc302414196b21ffa09cc18f073d04d61618374826703143f9413184621a12097c893121504ae21d89188107020c48c4121881e244208ec7911079046604b83c0822f02543d14107881a246204dc095013503f6007819a81cb0d9c0ee40d790220c8a04fc3df026901062038910805f179c48a40058ca220442da85ba80072444002802f0006156448b88f708f6063c3d2402789b2137a001c3f312220014017800311ee11ec489804105860cf412d802681130c7448b406f921e1af43a240419226245c0db8170805f23dc48c402784ae0182001c0051222000c06283f311ee11ec48c818f0f4a23dc48c847b122e04e40b84003922223dc0028003122224642ac8917031e11ec3d240038006202c48b881f122223dc48c847b085a063c2a94003800a0fcc488800302e2245c47b891908f6063c3d24003922223dc002847b11ea23cc00183f3004e064434e87a513a624643f6891701ae1dbc278824b0f6a1294241875d096a04641bf80e50572171a013c3f300062444002802f0e6a1ccc4e9825511ee11ec47a88f3004e06bc07e83f30006244400287350e6623dc47988f508f609544e9802f004e06bc020891307ce0fc44868179123227043b287050ffe2c9c5d8818f0f4a24640c781d905ee09642738801170614245ba8b7d0932156c5de8605054a1aac0fb8cc7189e244c54e84fd1a4a245c380806f013e216c1fd84d504261f3c15d856312162acc37384cf04822ee4171864f18b6197c0b98567020e063c15c84310fe20b541958088820f322c1ab8c99108620ac2b5811116761c9c64a8b8904be200a07ec0d711ee11ec48c818f0f4903963a3854681af245c04f8483019e129409f409f8eba045c25a406f90ba16ac3ae40418e6a1ccc0d7820d11ee246423d88f511e61fb435784fb0d3e0a442c88747094a0dfc04f854708720ae43fb83650081009e48983e707e224f46278b2705ee096427388010eca1c143ff8b830a1224341f98d250382142c27882e5171218ac040890b0ab60d1410080cb019a2ec40538bbd0c0a0a9406b890b12321fb4357850f0522009c07180e5096e01ba06bc78717720b8c3278c5b0abe197c0b9856701d2035c35585850f69035e48c818f03b22dd45c48cc712261d943f684fd122e03f4380818f04020f9c1f8815b0fca18ec0e6854703ae074415c827901ae248a07ec2a909ae03f426f86551006326c2b58111192a322c15c85c681d324640c784b70cf9039e216830081af0cac3f8406f883e1fda017c7350e66331c47b847b11ea27044798c4f12262c9c17b825909ce20043b287050ffe2e0c2848d25121e00bc0c887690dc22ec434e86a1171218ac17a8bbd0f0e18145dc82a505c6193c62d855f0cbe05cc2b3806f032224643f684fd04960aec36b8c4118ae31b44018c9b0ad6044464a8c8b0572171a037c1af020e16cc3ae855101ae033c3d28916805f243c39a873311ee246423d88f511e6244c486802f031e01bc47b88f311ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd2e064854285af198c26b420b84160b5a024c913046a0d2c02444d78cce17f43848730874b204437d43a187420e940b142e391ae0b8c13e44b1812e02642584373971207641b944d3857607ba180c301124913465c884b983b21d5a19cc90b06860ce20a4cc410291103e357840e83c7011425c407b923206840f1406780f6019a267c3370652123216fcc4305bd13061df86c50dbe018a114c3ef00860d14114402d888600b2184c3090576244a22bc14108ae2c9a0a5c1ef02960f3e3dd8c56848f159425583ce8283091c05c81410e4211220b1c163121d10463b58411122e207c2604445889e111442944c9837a169c43b44c38baa07643ab44bf9216080434944bb922a235c29c44b9808611e225bc33702d512c634586b109a11156211862a8603085c3ed87d903790aae15585fc85972e240ec8b91028507ce61c81ef029619c462b801d0f1231041fa83008183030405c81410e4207ca017c02f12290a2614583f5164e14341448b24805f1c0446b82cb005d09ce276845482c30f6421185090c560582121c2730485052e639814a82a731cc0a9415798e6055a252cc7102a51136327844c893f193c62e44918c6e11320a4c63718b9002e0a4800a828b05145c04423828a2e0a1ecc14500150a7e14f84ce877f0a7c26b428b853e2dfa123c76507b108e63b284e4818303041ec41e9851624620e2c4470845059640d8238812722940b2409187e207a2047c247077d02360488093011e02340e24173812e05ca247c7950991122e47b891088e3003c23843b18e660ec212dc79104b50a9e4898249054d1156284845482c306e40b0445588aa05821efc8a909750d465c481d90aad09ce06084e480972e240ec804a849b09cc61c414788ba051a11cc7390d29059612683f3121e05944b083de840f092411c4009840e0d4400443918dbe038427484d4823f0e4408f4489903e2064201434d922e235c1a643cf879e243206ec0dd08cd121e25380f2851305e44874287850e0a2402f44218b6e0c92006c015001a004448c8491084111de02f854d0f761382238c917002611c20cac917032a0684238c21d0c5111be40584c0842b215c10a4347889e237c1a3446595922b1c36f857d0ea9117665a87df196d0e7e12a81e682c70e7c0b143c7989e244c15d856286f3246422f837906de0dc41e381ba854f244c19f82a688af243c59c850d084d115618b81b885eb244c19f82f48517166c14541d583aa135a229c6ab0d6624921b4c015001e24641b5836888a30bb42cd419386da064a226c55f0ac21eec62d42ed869601fc11582ec88931d9423242598892151a069c6af09f6235c12c40b38166034a224c2210ef9066e00d819a88770b0c391404f8572013a21cc737114110ce11b827083eb1b7c07081f509a9109e5a180b887c70f8c48b437988be0de2209c913003e00842094423858609e20f4c45b03d10d3648b880f0699108648c845f0b360de2178c84d13b6212a025cb95175100ae015804b05e1107e40588a510a1104e19f8296881f13ec2a241cb8bda202c06b81ca881b22942ba44078b4e09c2202c2c311ee2462201c37912310fe6286890c81bb037429543ed837a17f4282868087d714d4299848e821f243c08783ef02c50c8e48c8445068d06ce489835f07de0c8c0d943e983621e2a004c3f100110f961f0888b0b490f8e23889b90a31035e2f680d687bf0fcc35c43dd914a1f9214bc91304920a5a1e8c25712250f36161813887930cfc190423d87e6228c11e43c1821a1e121dfc21d0ded0eee22788df0ed507de2fe837f03ee06f21d8c81b07610ee6451804711010d2648c842b06b60d220d9c66503650ede124839c823b1ce408e4065822a16d42d98895121d00a6485844700fe080403280cd005206ca1dac6c308ad0bde0c785d083ab1d940ea429f853e1b9c48640e781ce246215fc2bf01ed09de313822104ed0a4605b80ab016a0a420a4c149169a051417b8b27164a25945a7432d922e0f7444b42d780720b5a17ac2f51225072e32481ca81db03b448641c7838e2462050c32d01410d061a08918854b0a9448843b38cfa246212cc0bf04b105ce04c8172851f228c14742dd87a20b720f1c1e31231086e10d8918836b02dc0da43b18f221bd21a3c91908061042065c2090195074e0e9891883631e540d8417b866e0d1a00ec021003a05ea1d7c5d3098104b609681ce875b1634486405780ae1d4a0eac83703a90a5e1af829592260a5449e82968657222c19543ab921a223c25383ea815f02dc05788a50e590e9e48686b70a250c7e1a2831e873f25840b2404992260fbc02180490e510d8e48686b10b9e1222176c015001e0d8c22382ec83ab2ce4487890d164a14340ea4399903a2294213432591561cc2050c0a1114109ee192827a85ff0bfc48b438f8d7a1b2c1704349869224621c2c4470cb50a3e48983f3049a104c024c97d051d00a6024802905e10c5e5be862b172e187a0efc8ab03bd08c60628316805b08d401641dd8ade245a050c76509ca2d0c05c8b7f084202840ee4187846211320bec7ed049505ee5a68b4f030e2434286890f02fa05ea065c08101950e06084850683bb1d942728b430172119422e81dd16ea10cc0ec87be869311141db42f58b860d2417a4359866e1fc2160c38905dd05be48b86ff02dd) (ReplayFast.packedGroup 6 0x63c48b82e507ed0d560ec814286a7140c1794215842a32521a8c8f712210d3648a8911069a246415c82e50b8d07f610581fc80f7246403d81e6869b23dc4884341953a0d04362422f989a30e41958b7d17221d5c6208c5712262ce4487805f045e1194265434b989a30e46208c5703b22e244898b75042a08bc1fc8372868318741df84c1016e135219cc0ef0a850cc625e81ce865f161c236432b8472115a17fc7931a4a0bfa184c3350c6a075a178c30902810866692835282a7098c620821918ae15cc02f857702a60bc2184c65d084d02e6060865d017107f62b486130ae607f217fc2b31a3a0bfc0ac42f185660cd4178815885ff0d4c15442f18d9e0aa2173cc4d1226158c15b849085c732b42b642d9995a3302169c3d90aad0ad61ec85088567351c1aa42a99a8e100209bc815026d039e0738918853f0ed4488404f809e2462114c2490451073e29381ce844f089c489428b84860a7a0b9c73b02e50a1e23d8714825f04bc105424382820a2a03dc25300f5081e103847b06620e1c48540b9848602e2141c80b1106226c0c54279881615aa0dbc113036d09a617f891684bf2b2412f84830d51095e133829883b7116c2208008839f1764364400b80160d4202dc8f700b6242a0d4c91711ae1c3c2d381da80b7016c48c818f06f1065e37f84b281671194013405b91ee246416184470166242c02d820100fe0b940868197082e06a40e741539942054a03bc32f08b20c82015c0770056172a0a9c58302a632b210ccca10ada15a465682fd191603620a9c4a5079e054a0c3c4a108ba0862059c8f71232118447b89190166245415a85c6816702cc47b8461123102ce05985db0d5a23dc48c8913026a13ec0c389170b42222c46b88a308de0d3439d876900820dec3308669063a242a0c3c8f71232111c0c783f68167244c12b8917114623dc48c82c308c22434223890b04f20d0c21d801b01660bcc0628187029a0afc02e818f0805061e26d81208167246416183430036061c059808a84af23dc48c844708c2063c1fb4067814a019a10cc2190c0d091e0d0841480f7005403d420b989a244c131820a844f089c20942159886315c143401f8042007c25640bf816e02fc1844017802e0064256420b83de0adc06c420791ee24620fec3351a8e180a0d5c89b11060852092c8a30ff1040600d8388808b040404e86af008a192c2928040820323dc48c404585ca0112058cb890201011604e8045026a0482022c135013a1abc103890b0d5e02740208649024a07f448a8045040202c4357809d11ee06443d240b1922e04740d780c311ea23cc05881fd122a202c38988a30d5e13ec2a18483109e04540d542079216111c161819108760f04020808b00ba028a093c7131146214c09382d2824b0b0c4858913049207f448a88f70d5e02740c884fb0fe204941a2833701860bcc02080a5014e19243b482e306ee123437c83b3122d07f602281fd018a242c100861a83fb027435781fd05ca1abc04e82b9008219342e341fd9232193402041918322010201bc5a7006d06ae0c886430f0a242a0d2c1ab10dd0276350809c802b0054009866d0505067e02f8152833b0e843944165923210ac310415d868a081a092c2a9024904ce0998124826f23a41fd871110a6024e1788115012504be13184d281b3310406c412586b214ea073c917032a039a091c79102c904061fa84d081c70fd42ea40d181a20d2a04ec2e50139036e2f681b106ee0572067c74707c5027604e89150566122c2e340b386da07a204ec2090d5e011405987ed01b6082c09b880b11ae1c0407186c70f6e02c406786af09f608243db80b1095623dc04e890d12160d0c0978101033e049409180870ab21bb40fe8913033a095c1be83ac833f1edc47b80b1080a242c1a1812f09f61abc0cf80a70dda07f41a0819d04d2091c1be855907a1067e4858343080a0bca067c76d11e6033a09bc137029723dc48c413791ee0b0c48b842d07ad038e02282090166036c3f6820b09f6185435783390f6a084c09b82d908121b640d2841881b7242c1a18209008a031431240b38c2a0114104890b068604bc27d86af0296036c47b8919058602c4071832b0d761b1c069819f01a20b9c059869f066e1fc41248913114613620cfc8d71016242c1a1891905860bcc053814b0d5e143c09f83370fd21fbc05987f107f61684445824f033e145a195c0e311ae202c02282091216052c47b891901620b0c1a1812f09f61854357814d079a12fc33687f1066e082c29f869f0afa0cac05942e791ae202c2d0888b0cc21a1c264419f834207f2071c90b11ee24641a182c305e6029c0228209016204bc48b86ed07fa2464161891712160d0c09782f3014e1bb420d8341048a10b40fe824f043a131421f82e7033e1fc41c180cd064e038c1ea43fd92160d0c48c82c305e6029c0a5850f066e1fc41278340879b242c1a1812f12320b0c17980a70799036e485804504120d0c09788f712320b0c22182f3014e163c1224075921601d406d80cc8167030c059414b826a0ff206cc49f02950276253890b0fda178c207809d01b102c648580b1070d079615981e489b719ec33b873089b319ec33b81c50e61135e33c86750e610c7603f84470639082e06880c9081d02ce064820a816302c405942ff86ce0bfa1f1c48307c5)) (q (ReplayFast.packedGroup 6 0x12440ac406391ee246202ec91105ca017448888f70586171a02ec91105ca0b0c485834305e604e4488805b121e22942f2832f088e242c161834305e62acc0aa843b06ea23dc663891719fa05c4240846f187201745d8891100b6243c2f28b3919421abc10480bd05b62b1c05182f100c501762e4805780fe017402b80f682ab244412a890b02aa0b940f3415592220bfc172891509f6242c12a82c300b6243c2f286af04320dd43e48133066e20ec05380c705da114422385a307ee0a2c48b82db0ed205541ac42ff92220b94488805b121e244c39c873b0ed2095416186af06ea20ec020844705160912140c9170b6e22944748861050218fa0f0c44f03c10bc61cd8d0a85d3111c3e085de856715cc15942c996721124195890f0162187459c8a9d08920cac5c4843901620d3417442b7830a01b2047c3650592023a15ac917101606a212cc57304b1055e1b9875102ad0ace3098259866a0aa210ac259122902ce4898a9d042a02cc31a425982d60dfc12c4215989a0852154c91719fa1204178421984920f220acc14902b1018e54e8239164e050421182b5048606e41738c4d121a322c3bc8063060a0cd41bc830b05e1018e5938a9d047205042118243037231343bc890d19160c144898063122905661ab83050ae6184c19a87930af20acc0ac82a910fe086202fc05f056e0daa137c2fd04f1099e370826e8007099c00140b7816a02dc19f808d06660c82178c57705fd07364878b3b02f20732065c0cb1231004e47b8910801f003c009831285c708e4178832a8433347410c42b39a4a0aca0abc15705c50de620582e2858f0b1c2b5437382ae15aa121c24309310dae23b8c9680bf017c64b40d58c860352145c6c306e509de2ca8276851323dc488402b8056246200ac00f002902e605c8b3b09960a24145890e85cf059c1734369837209cc173428b8baa1974145435d868a16a20d6c01b00ce06b21adc66d03cd095e0db802a81b717bc06d41f7921a176c48a80d3074e095c251879103ed0d6648a88d70c790cbe48886c3026a0482046c08d1229040648b835b00360404073426f865e06ba12bc643122a13ec35888d70b421984069888b0362176c38d86fd04de12540d785fd06fe10dc37f84b30cc614c4090422d868a092410d822d0fe107e6486819303f20dac045422d87de010c07e822d04ad07de48a837f11ae1a341f581f6869b00741c841c98f9e1fd43f481c885b30ddc168c68b07fd0af6161835d01ed0a4e14982bd05a1032e0fc836d019504be09780d9189e0f7c61c427784ee14e2050c90d0d6e0d32031c61305b232d465b830d19521f9c3aa8063192a02842394353893a17821a8c235067e16fa05cc0b906550d362ee86fc869716bc474834190ba228c405863e865f16c421b40cb83f20dac0dd4093812609c201fc03f01950c8e486859707510c7e27a857d0a7d02fe0f780d9003e02fc0f580b0860b08e40a08423048612640dc80d903de054c05042e984862e420a8c5e3164d033e48b88890d5e0ef41e9876f09de033c3da406d922a0b8403640d591d216dc36183ec80db21ec297402b8b1e0c8a012c33f088e00ac17680430702054418e80d5063e01b401283e70e550b2e17e81d6857b0294053858e845f24543ea822e84bb2174402422f89ee12ca0cac01b032904060c98100834f2dd4592828b034d086e124801b0581069e0ec875682ff246405280a703420eca060cb7501822df4182828b09861d5c0bf81a6822304441728910840b051415a41fd95922b1c26a8585065d037e06f872a80a72ce4487890d164e112402941398586029c052813883bf077c48b41f3921e11fc0c382bc83bf10d41744111922e044448c842d05860f5a088c8f7122100360068910811b1e3c0de400d85ca0032029c6c50c1a0d02006c351121e014c489800d12160d640ef891903f20db41b5808a801b0b941a8800d1232063c48589190586100c1b4836d01ed003617283511232063c0068a9d04722dd40a2832b062e0ad45be82cb02ce0b9c1a88919031e111c10d8c8b0816243c4898b89172207641a6805309fa0d646268b391a4a156424483dd1872331c3bc8bb10eae023410584490ad62c940888c95045d054e00f80bf03d5003648c800d08060dbc045890a811b2dd45be8b89172224640c781d9189a244c3ab834b03e632542b5811080a70d4448c818f00a60de4485405385ca0d4448c82c300a607e41b6836b01ee242a029c23916ea05141958317056a243c2f2835912260d4448c88a90586202c1ef8c3902be04d46638d25069a2df459c8d0b090207f41ac890f0bca244c1a889191152202c1a680530d8608fc290890b11e623d416188a904ba0714210840704e219bc33f84f70fce0dea029cb75189a0d4469283591226243c2f289190586202c1ef8c391a1612045c4832b16fa08e40a283170596063c3d28cfd056a057c17385c71916102c0958b910b92111c04f8cc7121610ec03f805d176203dc25c805300ae054c04682050dd107f64868b2506c6143435883af023211242ea85150e720d5423f82e703fa1b0c29086e106a507f648c82c319422dd45c481d9031e171c36287a5191610f467e81fc845f2dd40ec822f156507f620581fc86f7120c28d4373888e0824485843b00fe1f2402e80570a210d661a88919088e) (ReplayFast.packedGroup 6 0x1184197400792220b94488800711ee242c0138249011e1f5a013c00712160d1448889150072084c293824900b613ec357891711ae02840138201008601743cb89d502661fc43b9849b066e088437f850f00e601bc48b880b09f602d41088065035101be48886af037a0c7c25f405d9216001c0138043040200e448b80a1122a0d1448882130a4e092402d805d066600ba02ec915122e235c27d86af0a1e0b140b5822300e60174108806586be0f8413d4027800e009c199802e804f2ec454e8239065611540dc890f114a245448589110072149c5598917014201bc59c88d719fa001c1a28213187217bc0df824905762e2402d88f709fa13ec6458cc70d5e12c434f82c5164e031c06182c905ba0a0c06c88f304f215cc032879713aa02143b9822104f60a6c0fa81eb004e0b7c31a81d7066a0aa4685829301fa166a032c90f122a05ac297838f023500e64888039041a019448580070492016c48a88f708c2026c3cb82ef06ca10b43fb409b9222016c003890b00ca00e423086af0136028c486816d0492245427d80ab059a0d9409987f104fa128c25b40ab9222001c485806508c2092447b87d6814708341a288f70036066c05280e88137244401c881d121e21f448683d308e224442308065000e242c12488f70fad00e648882e500ca001c4858249122223dc01c80010fad01f648a87d10d2100e6488868b007100fe5c481d905a500e6488805b122a0ddc032800712161abc3b481af05a201040e0803f0dda245401c82c304f900e648a84fb000e00e402d403f868a029c01f406f84720cac22a81b902c2113424882c902a230e2032c06505ca2442032c9171216244403785ed0c9201941d2406f922a016c488837700de245c48a88d7000e13ec37c84cf005d01be34581af00b6245c48a837711ae001c48884fb0c96026c01cc02f0f66189a017c2c30431002e67e82790565001e48882e5000e244c39d89110a4e00e447b86af001600bc4858039000e002c02d8911012e01f2017c90d039e02740c887a48017016c0038ab3122224541098c3912261cec2f781bf005e2cec005823905c611545d881b905ce00e448588a3189a2e2447b84fd1916331c48b8cfd014211bc0bc8b27089202c4105862d04f202cc2b981d7066a0aa46858113036e163c0e3400792220b9409a806f1222016c48a890b000e1e541bb846b00ca1332037c90d0072242c488805b122a244c003879511461c4c037846b032a0ba2037c7950179001e48882e5000e242c051803100dd028e48888f70f4901f648988a311ee01f40e080a5008e028a031c0d10155001e09a891100b6244c48a8917023a1da4485803904021abc020809d0586244c48a811d0ed21c4c45184fb0d5e02ac072824f00620e74031834f041a001a072c915023a1da446b87f1066e063c409816d00c502ae16283330fe209541b080eb01de04fa017c91105ca016c4898713114600bc055873b097a1ee423340ab922a016c01787950f2e244401c890b12261c4c47b837708d60f4c43e8447122e24343b5801b07b606642cd86ed001e08741c583970f820e62017c90b007203dc01740a392261c4c072819b069e119c0e98044812b0d0c179407d803603a2037c1390f9100be489805b12221794451891511ee245c40583d3036a01bc04a81bf0e7605cc08b80a10772109416e802f07ba044c0db858f038d00be48a88d70d1a00bc100871309f602341bf8333097609dc1108825006209d42228485056101be48a8913036a0f4c08e880b11ea1c4c45184fb0d5e05643b480ad0156028c0e482d9008223cc3e386bd0c220c4201cc91105ca244c03e873b121e016c4518713097a119c3dc890b01ee244c02d88a300fa1cec389890f097a119c3fa89110bca245c14188f3007216b408d806f034a0d0201ccc8b00b6245427e8b39001608e41958455176206e4173891300fa1cec4878911066224341098c39164e11246268779017e09e46638cfd0ae6179448b874911ae1a344058ab312160b2431688a305ba149c1128039022e05cc3898b8911ee13ec046837f066612ec13b8221104a00c413a84450562007405981d7066a0aa40858d0a82a72e2431a8153016503de161819680fb243c488805b122a01f41bb83d3122e244c106890b0e2603dc3e082bd073101f648882e5026a01f20dac11d07a61a2a03ec0f7058601f207bc2e5122101f6488890f1216016c489891509f61abc03e805b1222245447b84fb0d5e09543f8833710e20b1402e842d0fee0d9c1b280f680fb01f40ac8917032f244447b8197014a029c376842d0fed065e1a182f282b32454357811d07a61da40208209031e018a05ec6af023a06bc3b48041031e082405e415581ae0d640d740cf81ae096c0d740bd888e072a051c0d10a5203ac19c4085922a235c0cb40798e2618fc353811500f200aa040c257008901f6489871309c5018e48a88d709f61abc1bb82d9035e1a34040848f037a021403e405d922a245c15a88d70369016e488806312220b9402e824902aa2ec41618cc71222016c48785e5114a2a741958b3919421abc11c832f0e0e08641ba81a308aa058448a8c8b066e20ec22381b909f60b1447a88f312161d6c176838505de029c68585a30b36015c40f83670516104405e891719fa033c0f9890d164e2acc5638c390592))) (q (q (ReplayFast.packedGroup 6 0x92422382c30b8a242c0658d0b07ba0aa419a81d70c6a0b7c2548ab300a607540b784d48027244400a82e5002500560008c3903b208e45ba814500962e2419585f902862444102816709220b9400a40138586111c0c780130ed5005600081d904722dd40a2804b17120cac2fc8143121e24442f28c8b0222202c0068bb10eae04bc1618249198e328448a88a5026a00bc19b801511ee244200ac5c9051623d447980070016117425081f3030e03c4403855503560324229853c800f0b0c2238d0b06a10006488800111ee2462000c05b1222000415c8007121600542938525018a1c94235815d1226228c018805b0002001c4858911002a03140ae89131146149c292846b05720ca4172828703ce0bcc16e834f076e00d448880150a4e14942358001000e242c062815d1226228c15c8329050e016c17282f3069e1c4c06e81e7076e1c941a5803711d2103442d80d4806f243c03d8044806b245c10f828103be01144874031921a176c17d8047077211bc17283e1122e079c179821f069e0a041db890f008a00f41ca804e802b001c485805b00020ae448881210d86243c04e887305ca23cc0f3801506ba00c41ce8917069e05fc17940318002001c485835d1226016c48886c3121e02740f3839d0fea1b1c35d83fb00f60492003c91105ca001a015c2a1006a0142003c0070e0e0002013c0d90015001e00380010572016c488891311461c4c48581e704aa094c01880270002242c0f3803104a6095402d89130e26228c00389111016062c445890d11ee0204233834f002205341ad4027922e23dc040816508ce02942dc400792220b940008911121e001c486890b004e245c0f3803111ee1e92013c8a510160b941cf83ae800f2444000800705ca1c1a003c91105ca04d448580011076009c0f3801504a600dc02d89130e26243c00089111216009c0f382551566001c6468031107608e401f832b08aa2ec40dc82e7189a17944528b390572331c40583bd08de1d2461c8b270ef20b2422480bf0c5a09bc0a982cb066a0c3c0158349077620a4353403780c2245a015c1e704a6005415c82a91a1607a41b6808a804f0b94488400789f6243c41d891100b6242c48988f50e261794452800105721abc0f3801500c60954129803105ba23cc00384bd02321b4c1ce834f0fea0bcc052851102ca00ac48b880b05061d2401382090d7a069402e8078804f1554013844f11b60d1c026849300aa18e428f40278d4e0fec31c85e900aa04f2003c1e70062094c12a883b0e260ae4003883b114a1abc405825b07a61da416c81af008207042478209005600da003c91702ca029404a400192222454003890b004e000404b80990a4e0a94230809d00da2444000800708c206fc013890b11ee00e41a28065122e0044074406d921a0d4c0e7833304aa0b0c3f84011802202940cd4065800e242c488805b004e00e402183450492245400085270d5e17bc11d88f3012e026415286c70d760824474880b00ca034c363820908c213ec451871302e601bc16b8241024a135c241817480cb067402e8093046e0a3c33b875c80bb120c25783fa8073244402d8007004e00042f788f3012e0264152809d0d8e1aec48a821308c206fc48581b111ee244c45187130e7605cc38181cf08ce0aac3fa803900b623a448880d311ae0a0c1fd8300807300e440f82c301cd00e602d89110362190c47b84fb0d5e0ee40c4832d10f6226433081010796041440440019222000417281348003244402d8007004e24540d8846b1216048410486bb0d8e02740328345008601b4032846100020ccc01740019222001c35788f308c2016c013890b003600e448b83db00ca010c1a2824902421b1c35d86c3041224540d884fb058a0004488800708c2242c02d8027024200e448a81b108d623a447b871300b900060ce807311360b84000820d08e2086a000c917122a0ddc0d7842d0a8e00041108269058101ce00d83db049211ac474891509f601f4054820d0f16086c1c4807280fb23a448a8377035e000438882c110920d9c07d85af042901b648682fb0dde0b94479837700da0ccc017406d80b61c4417d89110bb6242c48a81b109f61abc28782c5010a012403e889b051e01b42c382eb019901f602d891509f601f438888e9122221242d7816b037a125c468857b029e182c0c540859146011c263806d030a060c3bb4073846e003a037c01b00860fbc0b1810d071208b2032c0071222048436386bb00b6009c01c8915036211ac474864309f61abc48980650fd21fbc039891100b6001c013890b003601941998121013a00e448b88f708c201bc3f8824f073a05fc0bd4073921a176c17d86ef008e0ee409184c707c2182c110879d0f36185c3308217020621a4044406f859e0b341c486ed010e043441c40659226228c488805b000e009c090809d0d8e1aec48a81b108d613ec287806f122a13ec48886af058a143c02d89130e26228c00380270242027436386bb007206c4235890b11d223dc23088f302020192037c90d0bb60bec4798377008e1c0c26382b680cb244c48a803304e2049c1bb870302d623440c6405d914619dc08088488073242c48a81b109f6035c06781f706ee06bc12a804702aa000448987e90fde0d1402183c5018a02942888121010e082436186bb0d8e043c09b4027921e) (ReplayFast.packedGroup 6 0xd1444582c304321f244888231066e1c7c01e86b111e623d42a8831b0bee12d2004c0311232044440580071216000c4898461122a228c1a182c3019624443f882310d6223cc47a833706360714138400380622464485800303ce0b9448840039216005c1a282bb0012245427e8c8b000e23a411c800116ea05145938141062e24340188919198e044440582c312222ec40d8800f04e606e462783c70036010c0bc80491a1611844e082190f9200f467e80030dba2cec22480e30972098c01484d3058e30e42b9862d06120aa2014c0070222202c136823d109216d41424003846e0cf43de80030529006e485803112322444161800711d20444405890f0d86179430c84610432032c19b87e107ba02bc3de808c802f0024018890b12262444007c9190222001c48a811d0362036c2308713114623a440582c30fe2032c19b812500660fa41dc817310462094117844a801300c448c890b1222002417281e68013003c15d823900022dd40a28b2702820c5c018891912162ec40dc827305860d0c650890d013e331c48a8c8b0072010c0168d0b08c21fc43e48011064e00f400b890b0062003c48c84610f920b0c3f88327121a00e41a18011005a322c48a8bb11222331c08885591872111c54e823900022dd40a28b2702820c5c0dc82730922228c685890d0036010c48c82c30686328404f8009007600a402180070222202c65a8cb7061a0c1c34c802b04e202ec44240298016036455980290181005e62783c7002e002c0f78779031e30e4095826d08c60a541f383f1045601a40bb808703e2107201ec9190586023c0bf403b923210b404786ed048d00a60708028805b0b0c1a18229046a0fbc01681ec8073322c48a800f047200045ba8145164e0504018891912162ec4139891105860d0c00381111016243c45285b70d86179423c81e30c320054685846111e623d41ba87f103e600dc62783c7007224643e480a5014e0b0c3f8891106ea243c2f280070d860aec11c800116ea05145938141062e2ec40dc8ca1198e113c12286ed001607bc3bc82ed0ce630e412682ef107e099402a813a80731cc40b48237041e11f201bc337000e16dc452811110161d7c3ac87670ec60a0c1928271080e2374241846908ea114a00ac0311216244417280ca801f2444172823900022dd40a28b2702820c5c018891912162ec40dc8c4d12220444489855918721de4486800d0036228c1b482c306863284663800710160dd40f287c90196004448a8c8b1a1600d40c5873b0e721b8401b88f3002a097434b867103de002c0bf86ed07b60874007838d10be04c200ac919089e237447382450dda342c4518ca11016173400a81ef10ae002c25a82710d2e04a43a781aa806f244435d86ab008100d6685891112320b0c1ba823900022dd40a28317176206e462681111226156461c877906d23284003880b006a00040888883110e08e45ba8145062e2ec40dc8c4d1222244c2ac8c390ef20da448c8007089e237447382450dda005435d86ab0ce6010201ac25d0d2e19c40f7800b02fe20a4119800e802b32841c985cd002900c647b8910804b06cc2198296803f04bc0054017867e001c088880b196a32dc1868697060e1f9c1af81b3052e02b401d8237047a101a00ac1ef0015004e47b8918800f001c48888f71231001e4888007031e10c447b82e5020d001e003891911ee2442003c015022224442ac8913000e242c02189150fda202c009834504920ec400f80071216005408889110ab2005a00fc90d06460eac2ed86b1094e1a2c076817d090e0a142a483f30675005e48981db013e007a00ac015123223dc488401592220b9461c8007121600c40128911002a005a00fc043049208040c78447063a089c2e182f500b20f9c06f802a802b076c1a28043049208040c7844705860c74095801500ee0744034829d07ce0a6200bc91509fa244c6268039000e0804645862d006a18d400f801705ed00d63168001031e331c11c8b75028a012c102815f1916245400382c30bae0f5c09587a51762342c214803519fa06e42b1877901b2055c01b40398e26228c000818f000e07645c4811110162dd422382c3029a175c3c281350bbe2ec4045811511ca1d5c127875d0bf21fc40a08337164e1ac4479831a806f075c12c4035855a0abc00f801703f60bda018c8f712210096488818f000e111c161890b040210ec47b82e5002b015c201401386860b0c0c789130492024403b8024800f0004006891105ca1c1c00081111016243c0068b7517122a7419585f903b208e40a2804b02862444009820502ce229416a83c7000e00541ee8d0b11ee245455982bb189e24640c782e517621d5c13184fd0bca322c09782c711e623d466384470f4a0b0c2178cfd03ba15cc0fe82a903aa0cd4254827f03ad0056488890f002623dc08888a502e2242c12a82e50195001e645891511ee24640c78111114a05c440588f311ea0b94663874b0e9a17940ec8ca1088e1e941618135085e2ec40ee8757000e120c097853d028e002a009c0010026244400682e50e0d004e488801311ee2462009c911031e23dc17287a512220b9447b8bb119fa331c000800d057630e40ec8a9d04722dd40a2804b17120cac2fc81430eae052410281670922245400984fd121e24442f28c8b0222202c09782c70ae6)) (q (ReplayFast.packedGroup 5 0x32c0024015921a244448785e5000e16dc45286c30aa2000c0c080ff0016003c48581e3047e044447b821110160b0c00a801b0de21f843de82e5016d002e48a80030422243c452800712221794361823f08fe08e40008b75028a0cac18b8b39022223dc4858c8b001e331c00e880b19422ec413981b9002a002c1e3801705ca2c940d180cb089200f46858009003d002e00a823900022dd40a2832b062e242c5d881b904e6328448a80030422243c452800712221794361823f08fe16dc2a8800f03c62ce408888f71916331c00e880b121a2c9c07f818108920024226812f0036342c17281a3007a002a00dc345058601dc06583c3054e116c0e183a3023d005648580071222243c2f286c30c12229411f891511ee003c23088f5026a00bc06588f3006d003e488890b001e0b940f3400f92260004488800d000623dc4858019001e0b0c1a1818f0402111c03f81090259002607184b88007242c01889190006079c1728910800b001c0d8811111e6001435885db11d2202c2db8589051a1a2c13384830631000e088880b0006222c003890b006224640048015122200142ed801b122a06c41dc88f30d6223a41a282c30092118447a821904620cdc18d8023093a06bc388825b10ea214a011c9150222000c445880b121600c4004891908c21f2401e82030586086419b83450462006c0038015122206c400286b1008604fc079802510ea08f412d8023004d009608889150006222c48580311232002400a891111e60b0c2308219066e23d4358834504620c6c00d80771016001c00285db03620ee4024804304e2009411b833d00ea0a541f8820903fe01ac18a812a804f0a8c2a4401b802a242c00483451916245400081110006222c0188919198e001c4058a9d04722dd40a28205194200b41618d0b12222ec435888f308c223d410c87c904620cdc01e831b040612d41c88697003613c4329824b0aca0a7c3008c3915662c940ad81a70172090c1aa8491004d006e48a80010222000c445880b121600c4004891908c21f2401e82030d2e24444798345058608c447a86b104320cdc18d8007000a176c5d88015005a342c65080430576322c663823916ea05141dc8c4f0052001c088880b114a16dc20f827100360092014cb3b05c60c5c13981b90ac6002c0f78779187209b411e82848037113c2b840158012006c11c800116ea05141958317040a000c487850d1672242c01889150012005c592844901c60d540b38919114a044440584610ba6322c6638007194200543e48d0b12222ec438f803d11e623d41b184b903e6113400f40179232243c45281111016118400385b70ba6) (q (ReplayFast.packedGroup 4 0x23dc48840018002000c1b7825108be0dc40dd890a80070b0c000845f0b9223dc48840018002004c488400180020444405800304a6092448988a3049e068412a800d121624440c5888b121a002c03381ad010e0a240c9800f19fa331c17e8007000a0d2c07c826116ea2a7411c8145164e05045d8831706d231340b88c3903721de40bc886116761124004862d033e0b1c2b98283110e23d4389825f1a160b9455982a9039a0cd4275805f0595002e00081111016000c124891311460954006890b049e094c488818b111624344438005000e23d4141891504b606c417282bf041a064c0d7812502e621642d38823104a120c282829100e208ba002c0111216000c1248001001a0014005401185122462005c0010006092400681111016244c4518255121624440c5888b121a093c12981a10016019c04383e505f209aa007c6ed1052020c0f080f48017000c124800112160034002847b000204444858911122a23dc645880b0006092448988a304aa062c4458b27028224341618343001a094c66382f3002207e401a40038006052c4884005804200640c7800a8007003c001891106520b9401740039216001400180210032063c005c201088e01fc1814005800e245448888f7001e242c1a2890f114a16dc2f286c303c6002c00a82e511ea) (ReplayFast.packedGroup 0 0x1040e2442000c0011232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000880040000000000000060000000000000000880200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000880040000000000000060000000000000000880200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000880040000000000000060000000000000000880200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 87, 91, 157, 158, 218, 231, 235, 251] 0x8000880040000000000000060000000000000000880200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
