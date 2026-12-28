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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f542364079888a01e40e145f3921e188c4dd861c8b9b111c03e81c28b9725bc33045c9888e10422e3c6ff10b620e22e2c7910f2a11a22e1c4110b830b2c16484548b7f1dc44894401922a1e8420087a4857f094427e42bd857e0af422a45bd85360a8423545bb9af6362a26cc4d917f916e626c8bfa8b4f13645fc45a589b22fda2cdc4d917e912362468b148b1b1234589458b891a2c422c4c48d161d161e2468b0c8927124c583458589262c122c1c493160515f62498b008aef124c57f44c5898a2ba22bac4c515cd15462628ae48a9f13145714535898a2b82299c00b15b114c62668a828a5313345404519899a29fa28bc4cd14f914562478a60892b12545284513892a293a24bc4971485133e24b8a40891728cc267848b144914462678a20898f242426344ad920a12b211cc9070471088e1118703122d143e389884889fb0ca418c44eb858a1152272c5ad0c41138e11a828c89c315d42bb892489bf1bf442d872a89bb024c22a44db981e304411bc715046e244a26ccbf100022fca0b1c163121d00fe13b803f04fd135e486860b1346182226ac8a310a5134e52c8a5b00df13f40378914898b2b7423a8ade89272bec57e81158b720454487449195d6256c576448d961211e458544898a522442243cac9158e255454e4483956202fa005c00b15862ac4242800b09921334561848314e62a0c54a800b099a123c5618483158a2aa45558a9d15222a042698a70890b2a1c4a98a8889072ac4534894714d5002e26a8487099a2a142648a77098a299c24a8a5709261214244848d0922120c0058d891b0e279a005c00b13e9120e2418a0289231244506448d891a286a244c489145512162428a3a8927124c5244487899a13242478495092e2a6454d8a89150629cc53a8a6b14c6294452184d70916121c5118a25143e284c0ff8a1089af28cc517855089ab1334264848f155a2abc54e84d1152a2a0c53a84d394c2296449f8a5a89a32a74543894f1511133e2678a0f08de2842267c4871425133653c847714f5132624784c514c9123e26484cd091e122c2438a35146e28bc5118a25143e284c0d38a10899b125c52244c9892a294a262c4c5092e124c52344c5892a295224bca3d000628fa24aca4b08e62932249c485091e28e2242c489090a28a2244c48d09122862246c491091a282a248c4910926361c6c289e48927002c4f9449189062802247c4850916289a242c489090a285a244c48d09122822246c48d091e36146c189e2891f002c4f8448d890627fa245c485090e2852242c489090a281a244c4890916360c6c089e08917002c4f74489890627f2243c485140a121c2448d7f1afa2772244c00b13d5121e24189f8890b12142438d811afe277a243c00b13d912164fd8483920e27da005c90313d1002600489a100151206004899f001511fe004899d001511f6004899b001511ee00489910015001e0048973001500160028935000d11e60028933000d11de0028931000d000e002892f000d0006000892d000511d6000892b000511ce0008929000511be0008927000511b64848905124111ae4838903123d11a648289091239115648189071235114e480800a886b23f40054425916e002a20fc8b30015103e458800a881b201c005440b9006002a204c727000d1016392800688071c8c00344018e42001a1ecc71f000d0f5638e800687a71c6400343a58dd6000a1d0c6e700050e5e370800a872b1b7c00543898dba002a1c3c6db00150e162e6800686fb172c00343578b92001a1aac5c7000d0d4e2e28006869f170c00343478b82001a195c5bf000d0c562c680028623162c00142eb8b12000a173c519000d0b5628b8006856f1454003428b8a26001a137c511000d09362878006848b1394001424389c6000a120c4e1000d08fe26f8006847b1374003422d89b6001a112c4d9000d085e26b8006842b1354003421389a6001a108c4d1000d083626780068413125c00141ff892a000a0d3c4930005068e00384910009067e003848f00090676003848d00090626003848b000905b600384890009056600384870009047600184850001046e00184830001046600184810001045e001847f00010446001847d0001042e001847b000104160048479001503ce0048477001503c60048475001503be0048473001503b6237800881d711b400440e988d60022072c4690011038e22a800881c3114c00440dd880a002206dc403001103661ab800881a70d4c00440d1848a0012067c243000903361208004819708f400240c1842e000205ec215000102ee10980008167083400440b18236001204dc1190009026608b8004812b03cc000409381e20002048c0ef0001023e0758000811b03a4000408b812a0012044c0910009021e0478004810b023400240838116001202ec0890009016e043800480b3021400240578106001202ac05d0001014e02d8000809f0164000404d80ae0002025c0550001011e0298000808b013c002403f809a0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20ca04fc551013e2b445638ac90add027e49585191562121428c8ab11256027c24b8aa31516145c48284d30a26133c48f8511143a24e450f4485953a2a842428496813f2a1c04f8a88827704ec4864931814e029422a492f8d5e13ec29f4703894e1c0a317cb4d0c5e2d3a16fc2b305f20b7a1b1c36308a91f8e487862709c90a463ee87e312490116489828d0522089c022846a923f247c51845198a322aea21bc4371aa524b621b8d509257146455e44d389a62972482c90514d924a603f82010385229e69b88a71a710aee63182a318c9019e23982bb00cd1a2e5ce868b173d249e65a87d7196d248631e818708da0014235477d97ae13345ea470597522eac5ce8b9f172225c45c446d198c61df463246298fbe24922f0c317129a0c822ebc27f126e09ea0b5c16b121d151e159831c8a670c744bf83168a5f1f4c3e789248a5318a448c433d83a2072a192c325067a0c8228ac3ed024a0f2a268c5d70bba11a2266c9110da113262868558898b1c1448c4499921e16dc30c42938526244a249c5ed0bde11a2248c91706be0f341c1448f88de1262083c5e90bc211a2081c103020e2432246c09501821152005c49112421234249849515f2131429485150016123c26484cd15b22b1c56d8a8709a214cc5448ac90a5e296a299ca6114ea14cc5448ac914d6151a299ca8314e22a0454b8aa909062afa28ac515152214cc2438aa48a5314cc243852915522b040058ada924317c45914491966e2cd44908b2509222c9a490c49515ea16142c685758be22c8224ac5751242146456084950a522aaa490cad70a322aec5588ad51592255c5634519892a2a9c55284d1092f122c546449589161454549448b8a3224844938495092e247c245492789a6297a490c90514dd247e48f8a2d098628ba48fc913123e28bc2608a2c923f243c5178049145924765f1800717c9246e60e8005183d242e61582551859242666f834d19c122564858909122e34bc44a8d309217243469783e11a61242669783dd1a6110de21b8d4f0866353221bc917086e353c2178d4c886f10dc48c49079ad612046b645319ae600246ba45298a2a2a5c2988905099229ca28ac529120e134c28a4907920a29c22f8cb17122217c458c41ef973a07bc5cf490594d20204535490398ba31c46398c6318ca315c4c28c4c80cf019c02f490188da23fe23b846a91fb128c30648f98002093c47c47858efe1e1247cc21d04311f6e19983290fb614fa3c2c78508d923be445888091b3147c24e849891ab245c48986ff107e0f54204876c91971cbc463c88911012306489890f115219d4460870f117d2306432876a917f19d4234473d8e7a0c62120c90f0c3a0d1c120846c916f245c41d89c910791e7e3cf8914868f243c30c83470c3922d615882ab08d522ce48786d30b621862458c099115f01dc235489d996a32dc17e87e5122913ae16084ea9133015c02d81b6885f10bc44bc433122d105e20b8918819b0bb406682f0911b205440b84688c0f181c4864433918e10cc48c48858aba09341c5c56908d902c613f803f122e0e2c1c180d1016211aa43ac941037521b64868125121a03fc0b8814090d7074c07f81bc90d300dc4864867831a017a432c7390e7611a2431c37106de1152430c9150f4a27243d3424d8aba09342ac47a18f42245241bc42b06be1072419c837122d16060e981ca8133070c0e480990aff0754235457b8afe1604492457990ba216442b885b08da15e42bd89249057345c42f8d18901b1f843f3846c900f16f414a46198c32243a374c2b50dd107865ce81e1173d2016278853a900735542278d56900316cc23447fd92221ac43fe44379a9a353c21b88cb12291a36348868d12491ffe31089a70c3d1ff648885cf0a421b2436a416992be05a23fac81d103611a23edc4f712291f6614889128f532d4c5b4479d973a07645cf478f9352158a3bdc9110b9e1aa23bcc7a912291a0e42689cd10a10c4618886828eef165c2c747738b6621223b8cd3f08fa350217eccb505fa32da3a1cd171a3221ac436846c8e830ad420a473f856a105a39bc9c311811ca618d8987062d1c9e2e988808e4b321c64e472399d211ec67547179ab21c5a390c80b082a10b448b471f85860c5a38ec36908211c6e4c484188e330d7c20946db8db6358a38bc6db1ac11c5642c885712490d363ff834d12251c1620d896b08211bee37d855e8e071ac4290853c8df7269c2b046f3921e0e741cc81688ddf243435885db0ddb243430383550c091bae19f89128a3b147427346e988561052373c59d08d91b8e21886e1831e105a36fc6490b1d1b762188416874f345c1d38d18886f353421b8d4e8db7357423f8d5e8db3263c18f46d7897e1b1a36ac9c30d511b362ac89b10ab51b1e36485210ab11a964c583188d1323e4488468385d6181230dc619137e186a33ec70d0ed5076e5ce81db173d19ee489876d13a21daa304c6091229168e489829512f60a4214ac2951225115e23f8456820f041c2d189168cef243435885db0ced19e620a89188cef2434253888f0c0919d648785b30c3119be23a85950bae163a17cc2fb05f211aa0b3c167121d199e3b789cd0ee5198e3bd877908d91966489873d11461daa31cc3690c53111420846018fa21802311c3310632183e16682cf08a9182620087a50c03) (ReplayFast.packedGroup 6 0x17642ea846889431284247410f81f2043c49542c5858a02842c0497784f225dc13e49f183aa01dc0e349ef8baa1dda4f6c4f70ace14fa4f5c46d0cc61c243ba49e9922e154435486fd13cf167c23644038d52100c41949e5901e204423449e390b6217423649e1921a05d41b1c035027905a60e589490399059e487816902cd0d861b0836293bf07ec1018922806300c40518123005d0236047808d08211b8e371891893bb2464223841113b706640cb845493a3246421681930825273601989389393043449549c386da0dac22a49bf921a0f6c08089b18272258409d49a782e205d42354939843e0f6c13b458180fa018c2c04937921a07cc07c813a926b14ac242492184ba097c22a491f8e1a1bc248eccbf19820bf46548c8b1929246e6488caa92173244652490798d231fa482c4db18a5240661e8c5291fb30f462c477d8efa242a47dcba3176923c65d18bba91b316145c6489596f22e3243acb79172514d629a8b6888cb11945a2486b96562d123b8c465167d1b7e5958b3e8be3166c49c8cb88b37166c49b8ca68b37166c49a8c928b3715f448f8c808afb144c48e8c6a8a27136c48d8c5489b7136c289857d0b36301a26dc4db187d144e2f88513120e2f322f8c5f1120a2eda2f8c58711fa2e922c3c58511e22e3a2c2c58511b22dea2c2c535112a2daa29ac4cb0be22d52265c4650b0e2d02232c5770a6a2cb2158c2b10f061e2c155890088c718d40c0892088a3177c40884750b66166436f420b91f6132a09ac20b026908ee228823a877311941dc43b788c60eda245c48b0b09134e2458ab709a621d45674577891615dc4358ab8886f1dc421b493f927e10da4d0cd151a45267e6898d22933b3454690499b9a2634824c9ccfb1a11264667d8d06931f33442d34989996633124c3ccb1198925ee6598cc292e732c4661496f990e327a4b1cc891939257662f8c7492b7318463a495798c231da4aac58b189113665e084d892a72f0c26c494f97362eb24a6cb991759252e5cd8bae928f2dc45c2494596e62e1a005c00b16c116360058b5e8b0b2adc2bb448b8b0a122c547458595162a8a298cd650a6115d66b28d68813f027c5a44511813e2d1a005c09f00162d2a24ac511165d027e4a285750b1a161404f849515ed25162888b329283144459845319ace14c236dcd5b0db510de6a58436925b352449647719a5a1dc249fcd2b0ee116e669485b89213349c2dc45a799ba169a2d2ccdb0b491c8e66c87231212338a391c72319d924e66518937991e24d663e891f98ce2476628891b89b630ea2c5cc0d0b15162660585888b0730242c1490b980a15f226dc59b1216246c60184db1825246e48d8c209217242c61744d997a613622a7cbd10a9d145e5e785168efb2f2c289459b920e166c48e8bc90efa2f6248ec91d17cd241e5d98905974223f65c588f196ee23665b3889596a217c659e85878a6a2ca22bbcacd09a514d643a85f10b0e15dc5778acb0a6917c62f88b1a90eb2ad4435ca8b153d133e50f84ce8b77287426745318b7614c44838d708a6314c46bc45bb8b7621ac4838d6e90d714c46bb47718ee234f444a8d348ee31dc46a245b98b7234ec44a8d328b731dc46a145a78b4e242467345a78e4633c22d2c5a5121233922d2c72319dd162e2c585a509b6306a2d2c91b1851162e4858c368b1316242c584db1831162e48d8c268b13242c61a45838b06162426d8c168b13246c6124583921630ca2bec57d0b06136c60a45839236308a2bec90b1861136626c857d0efa2f822bec91d17dd153e2dc854f0efa2f7a2a7c91d17d9145e2d385170efa2f7228bc91d17d5144e2d285130efa2f6a289c91d17d11446288858b013e2bcc2c145118be22c7a269c4d30b1215f42a78af089a717c458e44cf8a2e24142698513099e144448f462989a2219423484bb11b1170e48c84430b8503d623a812d021a03d2276ccb5196e227431444e788e613b4273405f88e6018c02f486786621f6a404c90d0c5623f2402c1d301fe21d443546e98dd224623eec46f11b11dde23a87768c7311cc03e805e8b0311cc433457b821216022bcc85710b215ec2bc447b88f61f74404451d8a4a201226ac4730a3908ce118822b0466135448944df800a137a20cc639123104fe29e89ab0a8504f6486813d12b204fa20ac9190832263c20a43118622243236ac6d51221025e23b80968c3b187448748b988322462208c4111231106e20d89188dcb001c372461f8c3e243a310c621121d1836306890c85af0b5c48a46f180021bc241cc47d11711dae41c891688ff11fc478472b800a1caa240c76b1225119e24084668a3711dc28d47a78f4e24523d1c7a31229086600082188f4b1e9448a493388f62022333c66712251dd63ba89128edb1db4489476f8ede244a1c1c383122d24ae23a80f485b30b6448a42db85b6245216ec2dd122920fe239805e805f11bc01743818702245a08fc479023d101e23e840682cb059448741438286243241ec13d121901460018050827304e4486483b827e24320a0c1411219163e23a858e841f001c107428f851e244a41ac83b122d1aa641e89168c07180c486460b8c162432302c6051219154641f8916852f0a5c4894519851a244a24bc835122d104e2098918890b11cc27344718d522442004c00908e110ce48b88930866))) (q (q (ReplayFast.packedGroup 6 0x2e9a54fc90d094e2a7a577c90914732afc51c490392062a5a2bfc1d30afd105648c8445031e105241bc2b5088e20da4bcc9e310a10a4e489829312f21f622e8c4bd0ba225d624e848e830b09ec4ba82788307060c0c2892295db32fc68e8ccd1a1e1694575cabf1a052ba64ba82da95cf13dc2364ae58206125a571c4f10df211a24dbc9b7122d26ee42989bb10992b8603f82f095bf1abc27d853a95b324341e88ad8936f1dac4db855095bb1f9c4f18adb80060c1c2354ad9806e04ea56bc7110de1101e42f84069287072c4a181c695ab03e4569c1f303692b46626891318da31bc3688c3912012b3e01b83d704ed2b363f68337122a0acc1904187969a2d3c0c0818708d52b2e1a5807f05d90e2e2b3838a9593087c1e68276813704ec04d883c935b15744d68560958f12fc2ae4719921a168444586048987246421587188093012426189128a47148c29f44a18a5a176425d84a0954710c416b4a8f88f211b251ac48908e1229e48a89ab0f450e9e51a88a7074d28d648b88a71a2226845518a34951b14842384a67914e2a345478c73190a31b453344958b762cec487890d164e297424a8b4316ad28ee4538a8d151e28ea562c8a71469263e546898e8e472a3439149418b7625023beca450ef9136e2dd8a45099e136c62c4583948a160a2c4ca450b11255652289548a2316ec2884ac38b761252232c4cf0b76119204fc5bb013d144e2dd8a45099e144a482c4cf0b76291448248d98b76133c46c45878b76133c2c3459b899e29142dd859a8afb133c2dd8a450afa31fa3b8c4cf0b761dc229ac5bb099e14d2265c5bb099e132a2bbc5bb099e15da243c5bb099e121a2c2c5bb099e16145c949478016251a4a2c00b128924fe453893e886f229c21b45b9914e16e2484c8a71211264e547899293232a3c4c845a5951a16922d3ca8d19a6169a560ca8f19ed2afe5478cf8957b149429384688bd3044c0e5451f8a3e17a424f4abb8f3a2ea255cc883110e2492404c18909662212303c90d1012128c3158606956f11b44f18709109d27163d189c50f491836486860d0c0f26dc3034ab5921a00dc0f989be9567318c1588c64955f244c25f88ab09012ab626686d303910c06180830912452aae127825308a92aa64878913115208545194547865a151a370c919088e1b82553cac90ade2b1a552ca870a462a22245c915191a0bf42454aa390563472550c90d093a2a7e35b86049537133c2dd84cb0f5214d43178b3a853b0a7414f8922953316f41148296952f244c15d8c708e5b1cb43988468952b118448c88f712212a4e39788809517094419886a58d4a0c6a2c6c6f91065002e2dd858d15262ce45488a8b00152a4e288800a952329745924a8f99e6207c67a45bb95d6040c57644cf951e133c25485ba951f24342dd8039099d2a3666b833719a92a2e24a809e950b18bc5934a83820204ea1eac3d510a12a0611a833f05e928f651e890e8cdf11a43fa85b50cdd07fe0ff81a70ab129fe2af82110ab129f62b5856d124929ee2b385010ac526ae4d5877894f310141ec87a294ef11b425a888494eb244c48788a9097e041c4f94a738ace14042af4a7187d20f2a537c50709a929b638988548fe315ac35a85428d9b244c45484bf09010cde19b87f11229186e28686cc8ae7186c487406180e201821eac3d5109115c62b98571124929ae12c8a69867e1782533cc831477326c6568a3a8d03143434042a5854a11aa532c62708d90e9e68889a1146a347468f83a71a1634320becb4d02fa2d3a269c62f16761b7a245cc95195232ea243c48b090e134a531cc6d14c3310462b4a5f969a18fc5a74a5d969a05e45a74a5b996a0c3465b4a59921e16b4428837d0c41295e6808d0c949b29344874a4b921e12642db8a4a94ab2d3431e8b4e94a7292c30c4a5196ea2df220ec42d0839203665a880d196d0ade3bc82b70f41293e6468c94949b16dc45284991497084c3104a4992260d3433384b49477262448e898f199a26442d28a3a948f0204176483f911a232a120ccad197d0186030883e842b06240ac8215048129165ff82211801290e0208030845f08bc10c4a41865a0c6251fc605044a182a3b7c76f122528f645284989477266c67c8a351473340c51bcd0f1a3928d649f89090db624b42ba87170a611a1e343846c93030c744c0831893972df45c8476f8ede272c519c913096e22a42df476f922612dc454876e946313cc2424a2f8ff6143425f8558945b13bc2424a2b90660d5c2a84a298ac626bc2ae4a27894a15a42a04a25922e222440589e89447159c281855e944310c420943cf879e145244bc9150e02235c3d04433922e1c042d08432887310e444b4a1f9252287408a8848943b11340898928943708fc116853c94331e243c38924942f159c27a853e93d3245c4f189e8942b27e417647db8662159c3ed4a138d5a1dea508c4470821088e05080a308a9088611182211229283e1e8803704ed28360e3895f0391282e05080a31385282623485e3091d281e0cc81971241281648c84470989280e48c84470dc528064618919085e063c20b449f893e123a4ffc1d3021205a22f1c5e30bbe11a24fec12908a927ee2bc89e3094604fa4fcc08100fe1562191c343013a0c8a4fbc6bf0d9e1c524fac24d0aba08fc4f149f389021dbc1e982408b03) (ReplayFast.packedGroup 6 0x111c3744727911e1c9a5ebc91710b61542248c917043e12424fec12b13f912a647d877c807312a401c890c97ab00e429d43e384960a7449183e3052d252648b885b136d0bce179894905e90f4e1e9840913752f4e5ba879d16fa2bc25e8c42d03752f3e081876a979b027418f4bcb85a20c5a5e4c44712512a2619b832089972a1c5588aa7099515de2bb8a87950e12245444bc796fe2e445174bc5866e14fa39fc4470e7d2f0e35c8c5a978324543f68bbb89f61e7a5dbc42b06be130c4b6841a976b027418e4bb38e661cd42344baf888e0ad4218867913321b8a5d6c455175701f41764ba5922e22242a84ba3932a105a5d0c6490c9611a25cdc35f129d07962de81e505392e6622f8b2c8aef15dc5534ae3922a229c57188608e93229440588808e8f1d1c3a4853a8b1f17b42c749cf909e273c4284b93820604044194b8f825a04bc3074129825604a43074aa5864e2a92547c3070fc22a3a5c6c235089a2b2a597cc63116a3192522c517174e2ee24b8cc63117722ec632463b8122070a2f8caff1a0116ee142828304f5153e47e897085bb16dc42a408785ae021c16e44cf93d618ec2dd8a45099e17c4665451793d6145a26cc9eb12962e5c26c8ba912aa2ef44ae854f0e4a1ae44b98c5b131e31c44cd8c85165e2b123bec9eb0ef92e2e4f5854e92a727ac4a94b8593d61362289c9eb0a2524164f589048afb27ac2be4b7b8b3e0e2a547ca8f08d52de62f286c90c392686685858b1a1e0e9c4d08d01158a33fc4158d1c807b0ae4194873c805f029c01e802e965324444798a7c9473013402a82ec92c70bd402e82ec9207310462e811d12ae32144b18c9912e632b44c78cbf13362c6451c8ac4823b31744814119823a046448784bf16512dde0ca82cb00f6017a5b9c927194129465d487050d1629425b5c46111ee0b0c20d4641969a19045a74b69921e12fc364834696cf318c3c58c64945f1e745d3498d947e263430549d7945e1b4a233c42908cd212e42489d710952d8625b878b0ed918ae25b862b0c392afe55f891496bf12742344b5d80d202e25adc5090ab12afe57386088fa324543e88abe96ab278c385885296a7075c0e8892289cf13fc2734b5192260fbc021851887c308543b740ab8b6a163a054c0ab015209f21eec3dd07c2245c445890c969723dc48849a393ea268c4f64b4980fe0d0c17649eb978e07dc5e2409f93d6027c4b38b42813f027c5ad4967969a2d3c59d896716710b1e63d82c718f10fce1f988a31225127e293849e968f117c520c2b914812d1624b89d710652d063618910967f217448a89e309ee182259ec23d08d925a64b481b28c9f19343278919088a0ae422f871c8e3324343568718938f245c3b589c70d512cde295852d08d12cd64898043068a1462599c17702e6248a57ec4f10909025e1a683208107095418c405788d615fc035808315fa015c04b4b318652087c01f4b2f993234746568d0f197e2c645754b2d85660cfc5464b2b964e21ac4868b5716b2297459c86de8f4b0ccc3d24a8d84922a32594c90f020e18624fbc90f097e27da591c6c50a42157a590ccbb197a249c650890a8c4f2434313859d0c152c7e2db88a510912c4e01c848e95831b042b58562957f1bfc45344d1822e13422e8c8650ba12a961978922951b0ca419049f7921e1b4c24c49f589ee159c2a047dd9a3616e230dc7fb0c35134626887dc83d72e740f58b9e92e331b415d8ad0929f246421688b8919f233c23f494b929e252c5ce8b9f172a25c45c4426f8a7a09bc29d46d58daa118448c499395622a9424345a793ee27d22c1c5a71325145e28b85828a2314445ad49eb813e2d724c9cabf1325162e55f8d048b131624522858b18951c8e2c48c468d731624622463b8e462b022d2cccf0b4918de17e8915101a18ec31b84ec87e722941f9890e83ef07dc35c890c915b27ac489428d8d06244c428884d115a08dc1464a7982da2c4a0dac1190369223608d888c949324443648a8c901305b44044a13867e2922508c5210d7e15ac2ae49c5942624424d5c64d1232193c50844f38c9613cc49a410f8242043a2e3c5c7122d147e39a851e8cdf047433748bb8f0622d43c58a8e8bab271448a440587b2245420289ab14f10d761ae82c1046223e22cac6490b2a17542c7442f88c210bc45d841690d725044354b1d9232218c2094b1b90c6086258ccccd0b492c5e25f861896272c4c48b4b15894e12a413b4b1393c6167c3b54b11921a127438c4b0f8b32163a586c8191231147e25c851e96170f54236488d822e1e44388888c94eb0a7413f470d921e244c38686cc89ab13c426a470d8e1a29d2584c70b149a11b2583c66f08d12c161b2836708a92bce57989169323126c247466f82320444322866e931f263c4c84b03855a0abc49144c1899614d43d48a5d1671012602484c1121d015e02b805b03712c0665d8aff958233243914073804200642bf8073141905fe5a6817f169d2bf6043808b0371020e041808903712bee29f89a30a8129963158a6495f3194c3288468931b0df423642af98c60abc632488d911a1be437842ad98ca0ab4631498598c6261463248b99232104c4c688b88cb3244c389865895ef24340a1893b02812bd6323850b1459143e451850e95e716844458832836b17145184085836a02140dd4af19722)) (q (ReplayFast.packedGroup 6 0x7ac4cd8c4719c32bb44f54cdf9a1a32546808ca9160122be17a82f1044e22ba66ecbb90a2d07ae00f802303d6061c5d387a916fe2e4266dc22b05d9336601a82a104f5335e48981d50afe16f466ac22705291c8640f88190e410866115821899a710ec21184168d0f09243434cd192c616f2233c237052907d60fa84669617145c49dca63182d09f613f893b04f91076582841c8707245c216810107b62c141c14a5994b22c2a667c81f10162ffe48b83db17fd33360c78bc8946f266c5758a3713d51de64128778872b0d9c5828aab005d0b9e1d883b308d50a4627b886105ce0a441ca853e98572e8c4148c2a9997202c4654cc99016270445188ca998b207c4658916929f2464582894e838b01fc5a981fd0389325e68b885f1a3118ae315890e964312dc30e4a33992e32a45908a33197527262da8b0e891f2cdc23484bb091d0ce619c89168b2316442d5858e895f065c4e4433991ae2892105c20b095d07e60fc833908cd330e2d9859491a323444924cb988d232ce28484f2920b241415d89068e1b243c489870d097e1fec5ad4cb1966e09325ffcbff122d32ae5818ca79202241a37ac6f515ad32960248a3c99471e0c3ba4c9f91d2243c5848b1e993b0cc413b47298dfe210218dc31b0e521e92649c865181531ae48c82b9176d14e611e85388de32194378498b98d6262c629492b93fe22c207ec0fd125528666318a1918c9324625186298ad204fa191c2c306620c8a1e0c91111ee0f020ebc62908d103460eb81d101a118a6237862898f330ec63c40d1954a0342647c90d0ba6222c3134c89869a1782643c7090f061db22e8c10b0ba1172616185c8878324641df83c105862812642c38b027d320e380879e98cf194c6334c8191b6249263fc9bd187d31f648b846d13c60d5445b4c7b8892214a622cb39188a243a63ccc3f14ed31de10b853e98eb225447d4a63989e244c61c82bb14c531ae19b831898d31c4c600491f90ca247a633c50b15f931861a6834314ed317e135813c98b307dc2384c458ee2311262ac60109ee2182629c3370635247e37c8815123d314637c891e912f13ec44b470d8e1a244a49ac4f10a1224d2625c8f71221312647b8910988f296c2358307996a0c1c65b4c458f522a142604c3f8312067c3414a7794e629da61ec18914ed2b6e65a8cb714b62b6c4064c3b82da06743414c37922e1bfc5eb46f18df21c3c3784c3594ea30b63e88abe8c7b1be43d046358c6a18f42364315922630b418a811898671b245fa4a138f16284a618c19f033a0e2c2b189a914e530be3e88a75157e26be1c58809096626464d78562896312c4249899108d11a0e4f188530d061c242d7846c985b244c3fd890f097e1564121870d90ca1c32615c8ed0d0530a607c892a984f0b0c2624c25871614fa611c6f91741308623b85bc983f23a42874c1d842208f430e4c1b8b5e1a0a60ccb3f10a5288648c82b91441303623b846c97bf16d43bb42bf85660afa386c913121e12fc3fd824d0e192e1e5ef832096e324144834b63996a0c0c65b4b13842214e2562cc0d08d11dd648985bf13521dd2543c78308d928ce17e8c8a8cdb08dc42789bd046519ae336866b109124b611f8a32920712f45894717925a1c5a401c2c314d50b1e16388031205268640189a089832d8c54384c0899f0b1c5b18a87099d1366163880309b10e9e40183a694cf0b1c4018a6695372d8c5438a9a9477200c51d49eb90062b12483c2c7120d136e5b18a8713d6136a4b7c2c712dd1c96163872488cb2a1c2324905950e2d8c48248d9950e2d8c46c4587950e2d8c2c3459b858e2d8c54389eb0b351dc654387708a6b2a1c5b18534890f2a1c24347a996c61ea22c2cb63150e16124a3cb63128d002e5b1800b16e22e1a36dc8030db51c5e4018716982f0b1c6414b6f96c62dba5b6cb6316d930561638c8498272a94491833b0641034613f803f01a215fa5eac1f102e60502255c4ab17aa09fa255c7ed095614ea44bc7ed112d0e36080842d0719304627d86af1806085c29d4c038d5e24bc601813e981f1b141c5878f8f1e157a606c7f50b6a2122605c9130ff612ec240496d91d2202c38988528837246420d896d08253026290838b0a89200640089ce980f0c644a8c95106412f5619b8bd494eb16b442e89ce8d0f2a9453a46858d0a1a1a602c4fb0d5e14841c58543125e300e01c833704ed03ee07d892a980323a458f402f806600ba5ffc101085a0e0a5fec7fb0d992fee5f282c30686065c5fcc931062d2fde1a1871e97eb14843fd8a2314ed283e1a78385109d15f61988a0e8a272d8c1638a870a26241c5f3857c97e72d8c5438b750b0e1e7447849c5974227125f8c919098a064c2e04b79800e248a572c90f096618f45bc49d982061dac4ec8ae493e712fc12689f297df243c25f88a90c392fb6478851697d7045430c4349869200225f4c11302d12f9e6268985189d25165b18b6f12891c165cb870496cb23dc48c49a58a7e26942a145eb888623b458f41278bd6049c48749c981f627225b1cb6303222d9255dcb89172a2aea5f2c9190586111c5d144c39232117c15c84c297772454190833317752f8e1a685e0974724645d1841097c3346c6548d0d0be332ec2f84bdf850209fa5eec21f160a009c13b4bdb97161ae25eccaeb1a1d1ba648c835f1232) (ReplayFast.packedGroup 6 0x333c00e8911198e2a741f981d500e624441618a9511ee280a039cc8b056e0d0c1008bc900fe2d24039857b022a04341fe82f1046e000c4278add13c613dc29989310f4a093c60342b798722c9c561809f128a2dbc54e857716562db45c1894b1576254c4aa8b89189a20ac4868a5d1a16349426587a9178e2efc5c586b9056e2ec45dc42b78a2e0b1c47b8d4683ab111c0c789170586331c1f982b711ee03b46a38a030dc2281464581d504aa093c44083dd13c21d4c1a1820100fe14cc06689310afe04340e747538a421d4a0eac447031e0b0c663890d0a421d4c1a1820100fe2fdc5a480a7019a029405e845501f204340e781d50342269c57b47538f3a245c4158cfd1872243452e8b271586027c4a28b6f0aee2cac5b68b831296342c1f98d251562132c55386c50f522dfc382895312aa1d4c08180ff03622dd443a8ba7177e2e2c35c8c5b058e255c28b872517e60bcc59d8c3b10ba12fc47388dd0cfe22dc2b1888710751d4e61c8b271586027c4a28b6f0aee2cac5b68b831296243452e84cb0f522dfc382895312aa20ac6858753174e2efc5c586b9058e145c5d88bb89077220c53e47538aee2cac5b6890d14ba2c9c26587a916fe21d411c8b75167606b40a58af684c324346318ab304c2098c0b8883a858f316c4ab87251872328462082c718ae32d465b8a670fce318c62d89570e4a30e46508c41058e315c52d88bb14cd066e0cd81a5082d0bce6508ab315b631c44b98c15131e32644cd8cad19c1001e48b814505862a5400e8911121a0cfc1f383f1050e0a14596871f0642122419b832f064e063c2238b5316920bcc17680810ea62a9459989df03e2083c2b78007029a05a43628ce91645001e54a8b2d18722c9c561809f128a2dbc54e857716562db45c1894b121a007452e82c3028a0a1c2238b4909961ea45bf870512a625543ce8285067e1c7c244891106420cdc19783f1064e245c0c783e716a60bcc3a98b33154a07c44ef820f0ade24bc5ba8875174e2efc5c586b912c6331c1f980068ea7108c185886100de13ec0dcc1b712b206e2241c3dd116d001e47a89c111e6245c47b8d47066e322c4158cfd121a333c61c8d0b194234945528a53000e040c07f8483110613b4163851717622ee2241c917110222dc3a9875d0e2a15e456e8932828b0b0c54a891111ee051421686e0828b244447b8d470586244c1248a95067e0c84193832f165a322c38f801d07e20f9c4868a5d198e2a742bb8b2b16da342c5938d25122e33f4415879d031e111c5a986e1028a334c55289df03e2083c2418989122e20ac67e891304920aec627890d199e30e45938ac3013e2dbc5c18d0b19422514692810301fe06c45ba8b7d17ae245c4158cfd12260aec6278c391a1632845938ac3013e251469283dd116e217456d8a6e97af33646238a6e9313294c0ab8bb116761b7c3d48aa716fe2622537cbb109b1294e193832f121a2a9459981f115ed268662d8c71182922fe3d48b7e8de3020450643fd941a0fd6066857e86af2a9413e42b789e2194c5374291846e212211ccab1154e1612076c5ed0de2124a00ec91107ea2a54488890f0bca0fcc161818f088e1c8400e87ed11e623d447b842f14062f9448b88890e0222044198bd70f420adc2a8852106ae11b42788579094a2ecc09f85b30d36294a00ec2c3031e111c54a8911198e2c9c561809f128a2dbc54e857716562db45c1894b1a1624341f98c3911e623d447b8d47140628145f28c8b122e33f4415801d17622e144aa80ed121e17944fb40ed97122aec5de8b8b0d7208e41a180ed0a6500760c78a95122223dc5f28917105630e41618a9d0aee2c9c59c86df198e2b0c04f894516de2cac5b68b831296342c48683f31a4a244c19f82490a660c84244833717622e144aa801d1226063c47b8be5122e0b0c5018447085e23d44798721121e179454e86c30b6e292c3108291109e08dc5658ab1117d00765c48abb17b600721fac8f7123108ee2c18aff134108e648786c9121e17946508d2515622a9c5b48bef188a18dc5e38cf681db0fcc03f8b49014a029c0668237050e02f422a8239012208ec0e183fd01da0fd267bccdd058d2f6e5de8bda99eb1b2458b4cf38f522252678c2b305f222ba677c33f122627da148c8570522278a676ccb5196e296c5474ceb84e609c441e4c318a0230c2674c7670ac51076223841c920f24044b8890699cf310c62b4a8f8fce2a3a45fc917105633f42bb8b2b16da24345538c4516fe1e7459c890f1a1634946a38a0313121fb428f88890e020adc44085510f421ccc4f184f10966041e4878107117d2fae0408562838f2fac0e34ce5912a12a2671cc6d182e32524c4cc4f1226331c61c8b2d0576322c4c44cd783a6071a5d2c701174933565c9813a8293278c42741458292051251dc913044e0a6c14a4145922624f40ba814502e2335c0e780770b7a335423541eb969a2d3c0c384770c6900762238ba319fa280c6458c391a8e32844898c4f0576257462d872518e2299c60a8c5703d6310400c801d0a2e061c5dc87a9178d26265938ac3013e2dbc2bb8b2b16da2e0c3828bbd17161ae462d894512962e144aa895d0e4a328448684d914ce296c1838c57030e31042c28a4483d7351c6508ba3082e33f42188a3b1916305c64c8a63195a145c4c48bb9131e)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac15e841a99ef10b458284129927244c3898c92970f14344748a730abe29fc4f189cf10a616bc385838a95a30ae41948b86900b32bc5688c9480af2014218805699d3111c49545098a06146a26ac50909a9264642b87150a5e1fa44304885871626444424ce19a16245c67e882b146d33465d986f508d132ae582841a99471ea443a4c7d912a07ac3d44c7791b21e7447d4c2f869a14ca546c2b91519136e25c86188477243c53a8c8b154e2ac459c8c2d185e29543698b8909b6144c6368c17192a32bc48d8cbf19762c6411d477990461de2637c80b122d309e474871110362c7a3e4c7c90f8a212a5edc70b17af1bfc3954b7992261c4c5fe4b6396c62de42764bd1892a2db25e6c23712c52ed65958b6c975b23f40734bab98de305a5bbc24914d12d5e39c8ba095fb1fa44974ae5988210ea345c68b174d2b465968c8a959f08d466843f9921e1b4c1fc4a8f8966158a537c6bf1391294e0ba805093cf1abc4e4c9c108e123b657e846886131cbc12a830891c323b447088ff92320b0c5d1468b8d162e2241dc83b0ef91d0e68b8d190e860ecc1d888fe935b045442849898e12328a4c2ca9d164e24345588aa7098112be42d870910a5123609084ae86af279c45b41e186862f320eec91905862f944ee81990919076e12481db03c207741ab4959834606240cf8ab683bf167c45b41dd973a2e7c0ef81dd0b79248e1a18bb49177162c68748b598c61e1c63242ab8f060aac3be81eb107733cc47d46458c8a27223a9cb0511f11d0661c8913189e0aec653472198c631945b38a868dd71c3c557454f9872153a2ebc4b5135917366268caa89c331dc29d4463964e24344878b3b14ba0ed222bcc17130a2b4221dcc5701cd0ffe3ce8ba687f316c408c4303996a32dc181830b12450fde48c8443184d0dd659d815f1671001e003891111ee2464221846105860e64262433d83f60cf21b1c93117ed0c8e1988a0b0d490c365de8b8a803b243400e8363188d0c26375871e85970c3454741f588b20cbc0fa42c782022f42107c037193907e61a1831e829b2d5c5b6414389d62eb209bc4310e8104d62318b4e82670b2c5d5412787b60e32073cc6d182d001e003891911ee2442003c91106ea23dc0038cc9122e10b423082c30dc102ce0c784470e41001e1ba8911121a001c0f983f3006e333c23080b308c22434003803718720dd448881f31a162c9c561809f16de25141f98d2504aa0cc466382b704ee2b3c35282c3064631341ed83df0912028c2f08993122e33f45d8834d01d60cec595882b07f22db41ff8b83026a252c5c289550286049c09b8b4d11ee351c0998151029a055c59d86df0f522dfc3828bbd17161ae4370896b0862108c6458c13058e145c5dc8bc7088e2d4c0e78b89041e020436280e6828730e41ba800708c2095419886a517622c9c561809f128a2dbc191899316562db45c1894b170a2554486803704ee0f6c48b882b058617841a68cfd122212241ee82b7189a331c66781f31a16349447989c111ea23dc6a3814308c20dd412a8007058617841a6890d006e0cc413b83db122e0c8c48886a509120f7415b8ccf07e60c240a586c9097e2b945f7824d18fa111c50088d482872d340a1810301fe22dc42e8ab312ba0fec59d86df0f522dfc3828bbd17161ae462d8c71182a25bc1798a03191502ce1b983dd08ae270447b82c3193a094c198824f04ea037405983f702a205340908aab04460654031805f16ee173418e80b901021484362834d03f10fde1f983f707fe04d409941f98ade157a059c24f06620b0c0fc890d006e07cc09e89371556088c0ca8063063a02e466980eb067602cc49140e781ce157a099c133002e024c4ee43fb90b2215c36484bf0aba09341dbc4e113c50c26230800704aa0dd4191899316562db4486890f14ba2c9c59d86df0f522dfc1988acf056e0fcc16185e101d60fe41fd83b71586027c5b78b83006e09dc1ed891710560cec5d88cfd07be313413e8cc7187224446858ca1128a34940ba817102e62ccc623843b03de108c18482df1916136447b8d4688af0a0c14285d685530aa45a943b58dbe1ea2184c91718ca2acc58188b5055621740f68309076a115a16fc06d05bd15ee12a82b68773064c0ca845486eb118400389130492244c15bc2c314d1060e0508060803b32d465b8c4706160c0c0c140079222001c47b8918800f244400e8a95000e0adc21682c311ee1b821b9c9c111010ade15b88f712310b9e444880b1382220215bc2c3122e332448983f107ce24f419f8701049228ec190832f04da0c9c1398271052a08ac22388f70586245c444880b121a0adc2628917101605c459989a70846334c18481ed0326115c1b9885f06ea0ee41da42b7827a04840918455032a334c2178c13172607c409c40079222001c47b89188317062c11cc10d125107561738d18800f001c21682c3152a1b8447b8910828b0d0c039c9310a65001e0a2890d058630e454a801d14ba24446638b271586027c4a28b6f153a15dc5958b6d1706252c6858d25122e33f44158007189a063c223807302a205340ab8bb116762e1436f89550f522dfc3828bbd17161ae447b85770dbe1ea43ce8d4714061b8464582c70a2e2ee45d3887504722dd403f81a9039d01ce54a84470586245c500818f000e313467e8145121a) (ReplayFast.packedGroup 6 0x21041ed832b01b90396497833304fa0a04161832081c332cc4898249121a11a45d085990b2203942bc80e101b90396497833304fa0a04161832081c30f6c45b40dd849230142b485671a061dbc19482a304f9011e2cf85ca807f319c562403182322444003890d07e6055c0b0814b007e00dc02388f311ea11840f98ab5027a2bdc48b83dd020603e41b988b704aa00c43fd8623091202741fd40d3850a0a0c198827c808f244c01f824908c20ada01fc119000e243401f804716f231a40ad815f07e20f9c124828304fa0cbc193818f16a605a2023c3f31222179401f846111ee22041ee81190296055c486891307e20f9c023891717fe04f40fa8101085a0d9c1b2803317aa0e0430784550d0e06540708416808f244401f83f30bca118444083dd122624b408c814b02c2055c0038047007e001c4468911122609242288abd0475011e2908c8b189e244c15d8c39164e2b0c04f894516de2a742bb8b2b16da2e0c4a58b7516fa1c144a9895512ba1c9447b8461124e34940c7804707ba04f448982490d86119c453826b05860c82023cb8917a62efc5c586b918b631c460a8c9912f6341c60b8a630a2e2ec45dc403f800e011c4898c690232056c0a5815f02ae24341f98985000e011c4898c6904aa04640ad815f121a063c01f80071222011c4898c6907e604640c78a7502b60ccc1948aa903122f24619403f84fa037401f80dd031e056c0af890d07be11840db80eb01a62d4c0e6403f807e07d44c880dd18d2063c0ad815f01ca0aa40b44991836e03ac15481cc930b245c1ed8bff031e040421689e1027a0d9c1b283810066115423988650b66273c22383b10afe072a0e6c447039506de161832081c72ec466e404782322444003890d01c6148412a828304fa0c9c197833318d20f9c1f8815b02be0fcc0238329066631a453a8aa90312063c5e48c32808f245c1ed85bb007200cc56f818f16a604042168383008e0732071c119000e038c488852104aa24340db811907ce0fc412a815b0296057c0b081571222001c1f9832f064e09a4233818f16a605a20dbc27d05021184161832081c7243448b83db07ce0fc40ad814b02be055c1f98bff020210b40fa813d06ce0d945ea838100661154343819501c2038c1d781cb0b6e273a023c047036d1eae16787aa88cf1b0c60088a708cd09a61348c5e914f0d341a28b868db30ccc36c8c528477001c488890d07e608ec13e828108c20b0c19047ab8c1e2c14246423b86660ca45684119922208ec48780070f56046412a8b78847723dc48c41198232122411d833108c21a9208cc23b12220cc4230800707e61eac3e3811890032a1c3b747c78586248a3d5c23b08c2092415b423b92221eac4868ccf04751eae47b891889570a0c25585ba8477244411d85208d172e9c5f6423b922208ec48b8461031e23dc5f243d38d162f1a074c77d130a31d206dc0db07b607d40c7824901d210f4068868703e20b1a11dc911000e0fcc11d811911ee118447a88f3189a243c61c8b271586027c4a28b6f153a15dc5958b6d1706252c5d88b8512aa2ce436f890d1002244c389890f14ea179448688d70f560ccc1e982b9088e1b8a1e9c7c706e6220c453818f12261c4c412885312da0f4c47581a90586105a453c8a70c022644297480196ea2df43828bbd17161ae462d895710020ccc5bc82550586301a400c79d031e118447b8913198e31344878a750bca30e44938d251002118447b82b914052006645872514aa1804554886106e6223427b83dd100211b43b789030f0609ec4bf8274906320c441688a68233244c487854d0d92046252acd4714aa2d9c3d48c7110ea30545d38c99177225ec28b8c4118ae31b460b8c9515c732bc6824aa994ea180443084f709e22adc2d9886493231af455447c79a06114435784fb12261c4c53a82550e721cec432827d174228c427f89c908da1af45b089910f8e214a3d5c92f15a215e415c8c7b0dc50fe630089e309ee1eaa1e9c9130e26243c4e78853022a16cc47589430a990aa6154857e84772434124846104760ccc13e828105860c8211dc3f3000e243c53a8d25164e249c48885e5176223dc230890d165a322c54e857716562db45ed8b75031e1e745be8c391586027c5b78b830e0a2ef45c586b9128a252c5c289550576256c3928d090c02092461a8c8b18722b0c04f894512962e144aa82bb0e0a2ef45c586b912b61c9447b8d4708c2331c1f9890f167215dc36f89271a4a0f741ed837319fa0f4c52a87a910ea2e9c5dc85171882047460a844705860cfc64c842f12f6263c11d8ce100fe2c6465f8805182e298c2a782870e761df417b88fb0fae225457183f9171130d661a886119b210e403784f708da00142bf81b89a132ce454e85770dbe243c61c8a550f5221d45d38bb90a2e310408e8c15193225ec6838c1714c6153c3be88fb112a27dc5c44d079a8e331c4028d05997e2c642c18be519c10f4e53a8601186a218427b876f08da0f4c47582c314012f6e5968249121e2b44199827d05020b0c1904ad195be24bc10b8d04925b0924568480190c21de427888008edf18044f18bdb08d91c36496876f045a150a2a6c90f0d921c32083c54d020d341646b8c34935f06244d744fd857213f208cc5b30231340e46b87d093cf190c4f34cfb922e2224380883299f3)) (q (ReplayFast.packedGroup 6 0x23dc47a846102c22e243ce818f112a038c478877d0a2e310c2a7811d182e305464d896f12f6057c64a8c8b0572111c3714161910e220c446871311d2307c4b68c67007e30ec2da8859104620942bc84b10d060fe430084f70a0a146c07ec7e90d1e2492076c18f124e34940af8c9519160ae422386e2807f23a401f40dd810a244400380db07e6037444680ed0c9619245d08c9281db1c4c1b9888d07ba03b444386af09f623d465980fd110e220c35784fb029503f613a803915be150c3f480fc82bf351c571414b911a235c389877518161e1c3c584690b32164433088010d2a1a6449240fd8af2214c46d8ab907122722076c8d70d5e13ec199897f06522b7c43087a1182218044178825141e214c33087ad1742069c24040dd90e2243412a83f3000e244406d80dd11ee1c4c08c88f3138223d423080ed07e6034448683db0e761ce45d088d70d5e13ec389818f196621942cc8b0f116e20cc2e588450af224bc3fd879b0f9a111c37840ed980609dc2bc803310a623ac0c78cb310ca11d42cc860f174622da072c1230242115206ec73b0e722e8446b871306660ca406e8adf125e28b410b88650b2230b2070c4470391037646b84fb06660ca456f892f10c2085c3d88c1881a3235c35784fb0e2623a460f896d0c8630fc57a85b501da2194440888d104e2b1433084b10d09021648880db000e1c4c08c890d07e60fc41f38285050609f419780dd010a244406d890d050a0a0c13e8329191630e45938ac3013e25145b78031092a2db45c1894b153a15dc2318b7f0e0a254c4aa82bb000e03745ba887507fe2efc5c586b912b61c94199811907ce0fc449383f31a4a03845c481db031e225447885171882047460a8c9912f6038c3be854f182e23dc2308d06810b245c06883db020210b447485bb19b20e04429803307660ec41d7838308d61a1c0ca81f10109038e5d888fa81c31c4c4748c1f12da319c61d85b501da2194440888d0ef22b14258860081bb0a14141827d06520ccc56f84fb0d5e24bc255821707ba0f6c48b88d7185a2cfc0ef40db81b6244c1248461056d036e488852101ba245c1f9891101c20dcc1ee8c4f12260aec61c8b271586027c4a28b6f006212545b68b8312962a742bb846316fe1c144a9895512ba04641f383f11676243452e8007124e349447b84611a8e24b4645872501b6313c48982bb18722c9c561809f128a2dbc5c1894b16fe1c144a9895512ba0f744968c8b0e4a09244938d251806038c5c48bc701c9036e5ba81f517fe21d40a580db174e2ac45df8aa71716057c35c89a081c71b144f340dd922214841f9891101c20dcc4438883000e22341ee8c4f12260aec61c8b271586027c4a28b6f006212545b68b8312962a742bb846316fe1c144a9895512ba04641f383f1121a249c69280dd16ea07d443a814b174e2efc5c586b918b631c460a896f11ee23d4230892d191632644bd816118ce322c6a3882b1a16249c0718cfd105a20a441887d1139e1f543e9852f0b5e16d453e86ab08da03f423441619712063c44a81611a0d00be091802e82c323c458540fd893604fa06ec3f3122203841b988871106001c1ee89130492243460188f50af2273c2bc88d701ba29f41a787d311b611fa070c9110a42313c48982bb18722c9c561809f128a2dbc018849516da2e0c4a58a9d0aee118c5bf870512a625544ae80e116ea21d41ff8bbf17161ae462d8c71182a25bc08c8b3b121a29744888007124e34940b08c4f12260aec61c8b271586027c4a28b6f006212545b68b8312962a742bb846316fe1c144a9895512ba03845ba887507fe2efc5c586b918b631c460a896f02320f9c1f88911000e249c4868d2501fa2e240ed818f112a23c428b8a63182e326c4bd88f708c2341a0b0c91717fe23dc23080db15622a9c0af40db84920d140b040d1922e0f6c2168101070207d41248cd907ce0fc40c780db01a20b1c50681f111321a1c1d683ab08d503f66278913057630e45938ac3013e25145b78031092a2db45c1894b153a15dc2318b7f0e0a254c4aa895d01c22dd443a83ff177e2e2c35c8c5b18e230544b781191676244400383f31a4a319c47b84611a8e23a441589130576313c61c8bbf17161ae462d8c71182a092454e893d121a29746858927164e1b1455388a702be2ac45468c8b01c633f40b0812710be273c42981150b5e16d411b870b0e220a541c5846908de082409f81f7137e09ac603860f0242064c07e416186ce0d944988317059e183c091839482bf244c5f9851714c6305c64d897b031e341a0adc6b30d561c520a5cb9d173e07bc0f3868681c324442908913000e244447b8d470492313c15d8c39164e2b0c04f894516de00c424a8b6d1706252c54e857708c62dfc382895312aa2574493890d1a4a038448b83db1806052c48886c513cd052e5c48bc7177e2e2c35c8c5b18e230544b780e481d7075468b40e592262434124891707b6336467f8d0b0ad21d0c230892d1916038e66389130576313c61c8bbf17161ae462d8c71182a32644bd898f133627ac68e8d0f15d62c6465f8805182e038c53140e1921a04644898007122209241f988f311ea118443880e10d5e13ec124846f04122b7c3f8854306661fa438a85690ace09f415182810ede0c842cf87ab116d038607083a101ca235c2bc89cf0aa2) (ReplayFast.packedGroup 6 0x32fa40bc8dd08fd20564ea8bc0900331c41ef47f192320d6c22186788da31b4461c44b7896e244a3e7c6ff17751ec61988c06861732dc1858b628f5b056440647ab97463314208443b9226313c15d843a894313dc25047a79766231a331c1f3150512de33184b68f3710e4464841a8bc7243c25f87fb0bc6275c4598b368f1b1fec5c3473f85861cfa3bec921044618e23bcc5070ab11d1e48987130ff62aba2f1c6c90bbe178c59b8b5a800f0f040034743846e1c4c5a4473f86861a3a398c16d135d199e4898663115a12d433345a59976169238fc89110ae1542378c6ab0a7d136e48786c909b51b7646d88ce8db71c8c62d4699997a169225bc4b70b7d112646f84490b1d1a5648785b714961884319846c81b7056c06d468f888e2b82343c46913ca16644194239888e065c11c457d8df22b5a298c2510af90f562db83d487c70f8c298451b8b6e146a342cc7f12b11a0648886430d8611c2336c03310c50aae61c80e71756318c63282ab120104ce22381328ca30ad436e464588862fc42e14635983a11b2319c6310c662492247c90f183a2a3a0ffc50d0ff607fc24746239442265c2c7439f873e0e64208461b932e104a2e8c81505d516ee3578a4887c30f8448745ab890e1b7a2d4cc710761164e15c85918652301a003c00707321184003891111ee0fda2bac2c30ae9163e15c86dc80c7018c05c45899a8e0ecc4bd898f133627ac68e8d0f15d62c6465f8caf192a0b0c5018c8a8af7205c32885930b52163a2bac4430821153e25f86d30c35146e474871310950ffe5ba8b7d10ea0ffa28bccaf197d10561ad842d08290796222818f082a06a44a1419996ea161c3ce84a880f3066403c41e383ca078c14e45118bda247c2494079840201e2285c19d02b22afa278c52518cd04d609a8b4c89a3345c42f8d18898f2d3431a8b4e89630cfc38f44ab8c1e14ca250c46d0c02146a24ac527021612c2246c81d0c921642245c9530b11119e5c28588883b254c4aa43f9970a25521f1c6db0ae90f7e60a896e8767305464d43b1982a32621d7c51116dd027e04f8b6e875b2efc5c543ab96b22db21d0c82118550e561f1891285bf0cb416f4389831e10721c0ccf9123108c6118866c869f2624489432b99a6246209bc13712310c264f3891085d71e4462842c782221742154cbfd12250a165db891885072ebc48c42818e7e246213ac10b09a109ae0ce8a78836b042c0da425786ce123211dc8110c8907d61ef81f4842f2724488420f912e24520fcc9d9122d07be39884a083bb194440885b513dd076e02484c6806328cc2454007922200c40ed80071992245c47b8a95031e2f920dbcc770ef9001e1f989110062076c00388f7152a244c0ee82c314d2096c0db41e78fea33420efcb0519f1077648989170af60b9a0edc8f7123106de12b81dc82c30ae4196898082971b144e4400780622444003848907e623dc54a8919031e2f9447b8919152a245c18482e6800f001c4058917103e244447b8919152a10b40c788b8800f00c41f98911000e0b9c48b88f712322a540c78be4800f244447b8031152a23d4479800707e6052c0c8869d17ca274c48c87ed122e076c5d984f10a3a26942528579139e22dc195860103be0ae4501414b87e6001c48880310e6a1ccc4e988f511e624d423481e707e6001c48880310e6a1ccc47b88f311ea2a544e9893508d224640c78be5122e06dc0e6891710b61aac0b0814b15cd05863f68a2702c1079e0ed88f7152a24640c78be483bf1d1c3d341db922e07342bc80db094a04fa0eac8e90b6a1a020e6c9cf05d622da0a5c7ed0e2a1f3c3fb878d029506de42e85ab139d058648b89190c02218415c8a02829715e44998714823324640c787ab19ed038e216841281b715e44f184f7134900c648680311032333c48c4031922200c447b8918805f094c01740318062244429040d385860512068c5b5183d02160cb8199155500fe16181f880630214003891101b624340698c4d006204641f9803f0232021455a8917121a001c48880db0662034c01b871307e6034412a8373111a0f74441888704ea03b4555847309f61abc47a8c0b1742052a068c0db07e624444868085000e083c1ee83730e761ce45d08119156a245c46b84fb0d5e03440c789c9099a270465988650b322c3c2e5811502d100fe61c8b271586027c5b7849516da2e0c5ba8b7d0e0a00fc5c48bd3177e2e2c35c8bb11772145c47b8a95198e30e45938ac3013e25145b7849516da2e0c4a58b7d0e0a254c4aa8c5b12ae310408e8c1512de1e7419880e30efa23ec44a84630f8e264a071c9270a9e305c64d80e2807f0584389873b0e7200fa0b0cab5122e0dcc47a816082431b1453f40ed921a048449b40dd8a1628c2042c4611222021447b80dc81c725ec07640dd922e063c5f24085810a313461c8b271586027c4a28b6f006212545b68b8312962a742bb846316fe1c144a989551222001c06d80dd16ea21d41ff8bbf17161ae462d8957036e30e45938ac3013e25145b78031092a2db45c1894b153a15dc2318b7f0e0a254c4aa80dd16ea21d41ff8bbf17161ae40428c4d18b6255c488800701b6331c389892707e61cec39c88f7007e2e243ce889511e2038c28b877d1882153c08e8c17182a326c4b7897b152a03b20dbc3f306e62dd466389271a4a))) (q (q (ReplayFast.packedGroup 6 0x100a54cca9908d52c2e48788a50fc52bee47d851512192bd63788ab295e3092432c42db922a0acc16d45d18e72174230dc9190c36105a574c1150b6a16cc666890e95cf04fc1378b3c95c7063c674444d889a050a33ac90f097e22ac33a4ad792320da422f83f688bb117456b44ef89de26924fdc25113f52b8601c854295af0d040044025827a00940b348af888e22ba54dc12514e10ed62bb83b489832a6c260890c81c7038c48c44eb89d60512504c7a5044209da4e4c4a70d621512250c19f02b20674250496588d212e450445898b1224621d7c3af169a027c5618b27164a25945a744ad807212b2459c8b31225072e32481ca8ddb272448646878dda2432306c60d121907960f289188a6b1a1c48b43d38a6a0f4a534c53514d126064c08918948733dc48c44b782da12da322c6451231052e244814a892b045c24a46638216198a24fc10b093d0b6e16d891480bb008402e48eb91d624622ddc5bb122114561258514911b0f4444640dd8f2a03722c7c58f1231188e31189188ca3194448c471f8e3e245a2bac5751231275e64389128a17067c28546f58f221bd238dc9190e36104239bc737123126c61a689d684b7096c5214415882a2462278c79509e1134e3ca8cb285b3134c5da406b80d60b6249bc45f04a2164a378c023003e05ea0ffc1ff08d113762e988ee87eb00dc49b41c3899a1b140e141cf8ad61bc20dcc3f5039d00b6060802d09b9014e0258053037113a64f1846d0e1626ea0bec4e902f922f64d8890c8c77064421c88bd0825025604a863a8b3b2b5c48944d78b3a135a56bcacf046a0a5a469c8cd11a624921dacc4507692b4e2de893d92260a5449e82968ddf222c37343cf86be0f3a32ec90d111e129c377465b8cba196c4d24ad1833e2582565c22105ad1e0e0e98171023d09fe48987070cf61db43c1827e957f067c0c488a516a925861c5846d0a061582417c1251219127e39a8493093d198e48988a3192506161e88184894b20bc488431f868a0c7a09cc90d03e604043318961027105964b0816485f71abc29e853f094a13d44f142db80d60bec16d4aaf911600dc486428f92260fbc021828f16a124d649a8bb48c0f243435885cf0c0d189e48685cf0c4d2aa658d8454954322644884a87802e00442e0844705d92a0e21c88c50835179e2f38910876b2ce4487890d164a18bc1da4773903a22943b94a7f846e1c4c1774a799156212a534c3d319b9199604085cb0cc219945064099997a2bfa02ec01900ba0262058c087016106ee0f881ba9313262448c497d888e2b2a147c97d051d0b6648a8ae905b124d64a0890f16762d0c49a4a5196fa2aec5cb8a5094c704542db81c28a3722ac28d4a5589120c5a519c34d0639013e026804f062d28c619f8a2d846a258a2c2cba5122d01c6038845487a715dc4a08b43029a2dfc2c283d307fd2886484818689ff2464216835b08250ede4f183b7096a1572185c30b196912163f6851c830f10dc38b889907c505f627f848482f72d345a78187121a18bc487817d02f5283e084892893f70ca456449eb84460cb415983188cc7198c48647a992261c4c3fd84808b0f2dd45c4879d19c90ffe2bb89411686053436f87a907fe2dd42c3879d17d9279e4fe83d1079526262228678916727fc4c488b293b3040456942a7866e301a152c2a70549079e2e281e693af08dc3b0851883db13340f649d38c1e22b24e4ca3f0dcd26fe48b86ff129126f60208298918f01f44634989853626224d7c9171116202c4c649a18e4a25ca4cbc18f1419250e2bf89429327218c50241e385360a840f1422984520a6c14c499184460c62305c6ad0b42182a4c6c9170b3a217445b41e984060d220f1c1e903c5262611382968afb203c2be48fb91f623dc48c49858d7e14ba4c0c3b901c525fe11b8713166923ee47b88fb06be245c4458899058629ac47d82590d6212c42448c9106be0cfc19083371346207c37384390dc125be15187d891f7096444c833f058629ac258832109120cdc3588c9113460b0c47d841b122e10e4445880b0dcd25663ed8931869a0c82376c5210d621bb449846e7922e278c3548c370dcd2556550846892a7263435449318d62321206ac33f008601fc100893101a925462ae824d076d156e2b089b50ab505ee0bd846a928b00ec3ec431f92620c7a308c46b0b7a00ec14c412f8b8a32e2096c12f025907b608a861102c507a60f681e908d5250e08481ce821f064c087493589a624b6548814c8ecb1d943b088448c1b128c09f823d0c19247e4fd857909ee2bea02fc19500bd23ee216835f08be106a24ec49d027d23c60c8847091d7063c2238678876f215c42c83b6869310fc1a448df8092010c2ac48cf888e2802464c8d70d0d231e2228113038517a622285e891732df45788cdc8a2b0f4428a44d390d6053426983aa89931b1426448b3916200ec1508292915b0d145fc412d825a1152453c39f1a15226623088f71231072e46b8599161e13ec35781150b96072a44bcba7075922465828916911b0f741ed8c6f06e5211642989bd109d0996422826504e22542422c26504e20c62420c8890e5e0dca342c80b0d0920ce112813e906312942b4853c905f148418441ff8d8a07fa046c08d027520b63628a76904f129429e4821922e20ac67e8d0b14ce33846508b19124e) (ReplayFast.packedGroup 6 0x58e3df87ba828f0fcc024876909c5047665a87df196d036e0b28162818b24642228899031e163a047c39917b501764888919031e023c489834b00ba2a1c44c82c3151209245f840c1989e244c15d895c80bb2d744888cc7011e244c1a58c4f1232111c54e85771282027c00582d91706252c55d8b890d5e2f4c1d6848b031e1acc4d9889911ea2ec42c78a890586337448a8c8b085e1c8c493895b18b61c9454b83b112f6051c48c8447031e163c48a892717ca245c544881f19162fb469282c312260d2c03f85c3018202f40af8317180e0bdc64a80c7018a0cdc3eb893b0392017414a858501b6074c15285790239051e1248bf0823b1fdc499408f9232111c03f8cc716ba2a742bb8941013e002c16c8b8312962aec5c489110d5e2f4c1d6848b031e26cc35881f717e60d0c1618bed1a4a1a7444c869b0d3e2ec45018a8917ca337448a8c8b122e33f4391892712b61c9404785c3018202f4685831705ee228c665882b018e30e4070805d023a2dd42bb8bb5164e2b0c04f8b8314a20c3461c86b9128e252c24582c3088e1b8c48a818f014a029c58289c310c6349403f8b8917a633746208c5d12ae051c223807f012a031a0a3c0d3017a2d24493880504c624a40a38a0d0336053c57b411d98820764231811d0a12161c5d68588811f0b0c1a18bf1011e243c5aa8144975b25c45d64bed97da24625f9c919088e24440c789b306860b0c5a4869d11321a6c54480bd17e2023c4878b5502892fc6223807f06c60c5c063809497db117c26c836f17bb0dc41e3836297b70e6c28c48eb885a23aa5aec91916ba22644884b5d8662248e161892285b30b6459386b11221138e489833f09c50b6616c8c49123224442bb8a9d0662121c55882c31132248a2b2c4bf0ac90b061a182c1062d035e06b8b5c979f243c59c862f14712b76528830c8137245c04d813b15ba2f3a4ccccc9122515862b687f90ac120c6489833f116519e667a890e876b105c4cc867880d70be4035846a84770ed444a4003922e32d465b8a5b188e2b74001823a81b7036c0ad883086930fc41a449258d561acc4924bd5986e2cb448a4a2b922e1fb438089ed106228ac23645c3802e004448c836b0b85043e1b6810e978f0cb44c8495b92ae256c5f38c5a977f117c5df45c188aa170466d49f7915627da5dfc34d0586033a543c34b00fe08ac54346df8aee1b7a5d4c50d0acb1fec2b2467d89a6219433e44ab805e12aa5cac2c316912d1648b86fd10b62082517ca2f19b9298e11b8844819f24842f040cb8196033c17a46eb8dd6244a51ccb4302991de659b877908d1240e555833113212086410891689b3117c2e443e1922600840118bbe838f28340e34263962e05f60638a62811f063c45485e5103e0f1c12a88f708c2085c0fb8bb111e623d444083dd1a8e349406083430586111c663842f17ca1eac48b8cfd1872220c445853301a609244868b27013a11d4049836d011e31345618a9d1a1604ec04f86af0d56240c2bb882b04c6002c5ba8bb518c61e743718b8116fa245464584ed09b232845cb851b0ba217145aa84690fa205f41f0846c8e870b0c3a141e988b607a2177c2f505de0d344fc480f968a245a2c6c917101e163233ec9130ff619f409746979232117c4ed85c88d2724443628216870b245c2cf83850d2e1a4c55c86a885e32e545d4408b922608d42218a39178d016e02d808b05e12f1e1b689c3170e00a428c4bc1889e214640588a510a12cfe4548b168c83190459f4bbf867e2b4a5dcc97101cd20f60ac8bb88a8b26bc236448389f6151211dc90d14b60c1c67689a7006a2bdc41e81030905072e2f6880b0476072a5dec04904aa08d419f83ef0ebe14625dcc16d18790ffe59d890f121a2c9c1ff4bb787162e12566c25915990b7645282dc975f2ae44ca4ba793c621122aec55d0ac202040e1471d8e3a24625d2c9130e5e199a53bc85b14ed2a262e4891894ef217453b49b78c5e24322a8c34d151107e60fc89b70aa20f7445e4b858d5e2e125b6cb6d12192b1647b8918953316bc426c85d1016213226dc90f0b5a136a38dc90d094e180a31fc919088a1c6a0bcc1790c7e2432527c7310c2e184c4f189ce928b244c2de83ef128a2a624ddc4f11589142627b8508886b056c38a843513d900261f8800893730f7444589e084ef0f7455782768f771eec4dd48358ada1fdc2af480592260aec63883df189e331c6a38cfd0876315c1d98804904315444dc8834900b25ec402898f02be20845274b7b8d921cc246cc8d90f3a2fb211dc5ed0475265648b88d7186e2dec45b4055922a087c4ca8bdd00aa012e02582d687ff29741ff4b97914a29d25c5c33f19e12b4e489824915a52e1e060802b08a92c5e58b890e970b13d44d24a9f89ea11b2538c8930b422a7a49cc3cd14e10cd619a803712712de61e683ed07952b3619f8acc96df0f341e083ca96db129c30245098ace1f542844b67867e31844894b63867e0c825b0c4fb0a4518d65b4863496b30fcc451829296ab04345e44b518ff6132210cc21d04310fd61fa890c8e3b110c38e4b4f922e202c57946f590361bd25a6c9130cc61fd459e4b3f94be30340bd4b3d914621944404529832219342944b35921e22a43154b2b84a2279a1b0c259096103ee22a836101f52c6e15c845f1505100e48b85a11116)) (q (ReplayFast.packedGroup 6 0x23dc48c4b8b9232063c37081a917d1262e49a8a4e89071fb424142bf93160afc48a498b84a22a2c4c5892e9707117c5fb459185661642510c99b144115de2bb890c932f207c5414827940624522bbc5a10aed12b603f8447132d082e108882683b7076c10584ac869708342a1428f922608d41a5828e961f204458749ef902227ba141c18f05050b5e48a821f08560b5a5c0c43100d5224646b88910f3523ae47589188b93172448c4af5907e12a461c8ca715ea144a5bfc6c9158d2de654e8aa708c905261af83690292245a41dcb890f3a20ea5b0c45f18d52bb615d85a891731e7445c4a2195da28825aecb9116931e74522496596ea25925a3cca70fce25c259fc927194232a2551c06d15452c4e26686c3039113be35784ee91b3310446c44838d5e120a18dcbcb06352056215841a8e4f012440a449386be1c9a055c469092602aa1b0c45f06c102c6488864d0b7501ee48b891508560ca4058406780f6019a315c33706521e821e9cc39171224345938a5d036e18ac1e98add988623f231cc2510662117c4c8418d831a18e22f3c83f154d08a61f78043068a08a2098c1310bce243a480c4bf12022b1a56ac2510f612786486812507a2278254dc3d104c528b62218a2c8e431c8415d8912866b094419a4a97900227f41ef4a6f8a421aac5374a6b87562f3c59344a596721292527c5a9076227f65f38c5692cf14844d144918206168448b842b092115de486889316d90eae2bb814d0756259c36f40db81b6243a4fbc2c5155523be05c85210ade1e3a208cba30822245c40f88ee918b10e44628416938b113c22288528e5311b44f187289367245c37e8948931312a40bd8cf292cb328c3ce8a4492b72ac4553877092af05345488486919733cc548883e860b05d40b88b8a85ff269c17f8305166520de48a88d70f45205602186188c130cdc304460b8c16243218bc875157504b622f812d171e029418b46a78dbe33ca340cb890f3a2e4444b45c9877203ca243c487029a0eac4b385aa83df07bc46589191132092415b44a592522d0c1d58bcf164e16aa107c20f1229115e3dd88bf164e18bc22b8b24841f1c0446b8815041d0fe64a3883683df07bc1fc8b2715862ec441c86c509490fe634086a70b92244c1fc8c39113214b429588a3111e1cbc3fa8a8b11011a06356833103de2ec446589191132255c3568bb10b9e1a0441c89290f8e2ac24abcb3b001622544a58467061a2aec3218692907321ac43a894b157620e24a0c615149d11964948464876331cc1d843b398e60eca1efcc7307bd24e663883b28e471c8c4ad49358e46317235cc6b912b5236635c8c5c875f0ebc5c04895875e2e0a005c3af0015027e04f8b8090eb027c5c1486b813e002a260c4c110e920fe26088948f7713045bf45778aee21aa3bdc5771281121e243886a8e8706241658bd680d701ac48a43d387a623621e1c3c317b91cb622387428e4f092c5bc435986b224e226cc9c5122112de59b896484ef111c5b242478f76245210cc4d9123107a61f881e8838b222413b4105848e0862079cb9b123103c60ac84b681df03cc08280f101de071224ac11109291bd647b89188cc723dc48c44e78f2a139a2b1c8f71221032626680810192158a1dac3b512310e0e00883828c8f1ccc37a449f8222198a08bc117093d15f63c8857c81bb191c06e41ef8b92244c46583f91872255c49a8bb503de064432586490e5a244c44c88a90e4e207c544472795161c9a0f7c957126a2ed42e7891303de1ab43648331113224643bd852b115220fc44c8a8a907f20fc48b86a5010a2f924abc8991232121c55889238662248a2e4c9130142028c44c88cb12320fe461c818f17ca172448b8863199124061268634919723dc48844e3922609242714837929620da41cc30d08cd20de56e84668ffb22a446543f98ffa2c9c561809f107220dc5d883f8907320e45d883f8906f1ff45938ac3013e20dc5e886d30016252c5c084a516e91ff6480809f075e250459d8487156224443fe85cf0a421b2435889190daa0cc43e3493b97121e744a64901801624045c0894b17620fe213ac73b04e924ce59f890e9253121c4a04275897609d2480cb7512222ec41fc88390d8a1292471c36915350bc65c4879d05e120e65c4800b0f3a253241bc00b1706252a417c91110331b14252480591f620ba3f1c273187119d608e815a8bbf243c2ef890f0d9219d2291c3370a4518ae073869b15661bc40db4351841a2c4a103c90f115618ac3f1846c832701b421881928163245c48a821f057202c2004c20706a200220c9c19315a91fde24684688fe30b0c22f8a6a80cb0b0c5a38a0700c90e461c8811e8fbf0d0c2a340fb93fa03ea3ebc81f10322a223dfc9f7121d048659b81208f77235c64147938f3e1da619b83208e6f24643c988e30e6d163648b88d70b191ad625c86c9145109be253826e88af2974487443b8876115c07346b388be20da1bec35506fa22da34fc919085a0d6c0c789888d3b0dac1b28ce0802f005c00780131232218c34b469b81ce2eac5f389008b13080c1a4458787de138a231c919085a1fc21c1c917002a0e0a1d6c917032a0ee41c1c21d07050e9e40588ee80cb0974490822300ca18e217bc85710710b6637b8468854b33f46808899074d098e128845f079505962b586b516c1) (ReplayFast.packedGroup 6 0x2c646a38a3684b309642ba42b39136220c17b421387d20da410942a785d62e42152c6430295098e451896c8427049454d42118ae2157a0e4c35b171e0fa41e68262834f27dc4c84139922e24342ed888b0b42100c4a940db8a42069c09880af01b6072416184430d5e158c3eb81390c9a106447f82a70c3504e6357821681b70b0c0988443034e02bc0248c3904260644321864d0c92192c4d58a1d11fe1c7430d839f1712351c40f839d1562245c67e8d250872138c55384bb096a12fc09c89290422154c59d8cc71942297406d86f9040607ec1358b4f1762152c4068b27107221d455d85ab0a92076c35c8c41126a2a5c4b9898f04b22a741e981b711fa0ecc6568cbf16322bac1528aff006232ec6548c9519162cb421384210b990a9e48b843905ce210c2c2425986da27dc1914213815e1abc10b420b8b0e244a0d3c1a70a4202bc357821683931cbc5de8912834f04c4222864d122a0ae437141318a4222640e480af0262069c35784470ac60b0c3eb82170c9a2f9420b84390cbe33ea0e4c8f7123104c629081311232193405786af042d04c629081c9122a0ad40d384470416084c48b813108be12ec4d482590322193432589ab1742231400b89e506de1bdc13588a3174a0f1c4f582b284b302bc357821682f3328c5a44131888e245415a820b08be084c35780af034e245c0988acd07da01240e484bf02ce05e418282590985084e1058915015e1abc2b186b28417226448a81c9034e332448b842b0d5e02bc2b182810c9a085a0e4c5210392117c1d28915056a26ac40f81a712260724566864d03221ba422383b5122e10e44448b45054e0e2c401820a826304c40928576839322641d28649034e192c5d984470c9a06444898915056a02bc1408ba30872245c17388a116ee084a0bcc917034e1abc48684a71126168438d81c902f2149437e885b168a265c24b45258d5e2a7c60444c38d5e085a1d2c521015e1abc10b42fb8d36325215fcb4312ad09660d3888910160644664864d09862d1415c80af04b20afc25d836f06e22e8445686f705f62fd215fc8f5034e0ae412c8521015e18ec109833f0bc1084e4058889168a0a9c1c586af176e082c32d89a513d21fcc3f589c70caa084c2f442b3833e2eda153c16d033a27a20d3c2a7015e1abc0d3864b0a4a085a153c8f71231069e44c81a683b72e2415941a7815e069c2908308834f14845c48581191624546638c391a1602bc3578563034e1abc05785630b02245447b82a7057e085c324849f02722f9448b41a799420b0c22387d70a1e2ac4553892910d6069c25d84bf096a2cec5a1895710ea0c5c4a5841d03b61abc326821683b7351c5f28417122e33f421c882b1762085c186864917421ae410880010df21c9452e826b15e6203459389730b56263c45f899b17222d241798cad197e2c645758ce11a1e349468e8017030e18e42dc8a9d1a360f4c66f41a78d5e02bc2b187d7088e0b0c2c0891509f6244c124833f056e0c840fc83370fb6085c56f864d034e2f9420b8ba1122e10e437c89e30aae18ac0ed83a50c26185c427450f888e0b0c2b18b9516aa085c06980bd13550d4e38988a310a60d4c28742eb8f762a4445f42bf854e1abc0578581122a1d7c301880b05d6085c15f460391ee1abc057856317ca245a153c2c3054d152e494848712ae2c9c5a1888b0b422cec2c684b909b10846486888b0b42163410842a7922609242c0891511ee1abc057856309f60a9c2a58a230c2a202c4a088d7067e2f9415b832103f20cdc2ab860315bd185647b86af015e158c5f289168c07069c0ed454b869a152c19085e117890a9e48982490b02245447b86af015e158c27d8c07054e0d1419b81a70a66085c05280a70c922e8444885c50f421be452189168bd31b9438a45818a4202bc357858111321abc05782b9042e193450145819232193410b45638322085a2abc91710161bba0edc20d03b5154e5d084ba8a9322fc34043cf84b2117c1e742bf8c920afa229c453190114fe5c88b488a77039c1d944ef922e1c0446442fb90ba208216cc82108722b2a105c80b11122d14357820b0a7a2e1427782fb034e11b4410848d05b1144648c842b19550a9e3d882a689e7148415344838b96063c2f44087843e10ac043434b8db62bb2179cc4113150b9661c8bc3149e2d2462042a7854e14ea097c48d025d0afe25d812e80f7245c1af83cd04a201ea159c8bf16b909de45f8ca2842324342c0895483f308441a541c98426083430140af913202ba09cc5d1025d04362f684f10b8a1442057c0af122a0acc2b18a02815f1abc27d89b50a9204343f68483134a272401c81390dea1c04405888909f61fb44e4890d11ae2e4c35789a5058602ba09cc90d122e0f6c09c410d8dea1b145d588d704ee202c30a8b3b0016155c55889291686255c44a894b062e30e420e85530a9226d435f86cf09f6133435782c311ee351c5c586e1140a1b8c0c7842d035206b464589ff0396072467e816900fa01dc08a810d165e07e45558d0b058620ac4058cc716ee0cc448185e1122631341b780bb05ca2ec4451895d1a4a0714186872506e62f0c3ad82f310ba213a0fcc53f027e2b843f487ef034e1c540fc86f90f3213cc23440af96ee26644868125057e02bc56c4bab9756245c47b818f17c92eae47b89189737))))) (q (q (q (ReplayFast.packedGroup 6 0x16843568031073a244c0cb881f152a23cc66488a301b60e9c1048739174202a446b82b1013a02840518b050ff603d437642b180da24342ed891311460e9c54a825506621a92054c9130e7224342ed871904122e8412a83310e26228c40f888b0c161684356839d122a0ae401e85930ff60284051848914161db45828471030a1094226882105b21e1c11080a8832f23dc1ce8a95031e2a22036c06d08be0e72036c39d00da0dbc1b88223151506163fd885d081a169a036c06d0fe20e72036c06d0062244c38988a3030a036c1ce418592261fec33d406d873a00c40368afb12261c4c06d87fb114621f424040f589f2140c33082d50ab501b612883310062245403681250a6200dc1e8845d0a2a0cd4110821b030a0f2c0988913073a202c1f987130ff60ae458d826b14821db44c880a101460ac40cb80f480db0e7448a833105722c6c486888b0b4201b44078221154501b648a82b9066201b416b445d84260e7203cc11300f11166110853485b30b64354445394be2bd2206c40d0f0a140c2ad444d8d7e169c2298852887712d42b48ba8886b0ca415c84fd14662bc220bc45b0882002219cc91905722052182c9f914190b0612e82c085d717644ba41db84061172018c8f7006106a63758b368017002c49d403183b6246401881a915160b0c05180a110c628120edc91908be06a20d8c919140e2f920d6c09d0fbd00c647b8030830f1dec5a183050ee20bac29f403183522b5c19c8917035206c412889190262117c161880b0062222c20b8a03122900c60d4891908be0b0c21a8bb1153a1dec0d88ab116f20c1440c8317061a20e459384cb121a29740ed87230672245c405882b19fa06a412881311a162a9c290891908be0b0c6a38cc70d5e13ec0d68c39188224d454b8387131e266c01886af0a420ce427d81a9122e202c128891908be0b0c19f8321066e1f6c49784e113c621cc4ca40319226313421d8c4114ba2e2465084cd0d922cec0db841904b22c645758d0f1a3a061c2dc8d1b1a1a340457f8031194e0e941e98ae2887721cc1ea835709c2154441e44359406245220bc9170b42148435788d7192222dc373896707aa1fa436786bf08690f564ac824c86af245c46b8c3713c60d5a0d6c91711ae202c44481ac867306a448c82c306be23aa0d8c1a91232063c5f640f78dfe1e7a07ac45510c603dc07a41a9836223dc48c81a9058611845bb41a983521ab40d888f712320cfc161852108c209245968321122a1f6c64883391116202c46b86e7031e2f9219cc919122e063c5f241a991ee24640d489150362118459641ad968a28aa0d4c8f7123206c40d4824908c20ada0d4c1b10672092461c8bb111ee2464161833f198e111c5938ac3121a29746a38d2519422a741ea84170d5e148440c83ab1016235c67e831710720c3435c81a90bca063c52488f508c22a245968321035a322c19981db05e61c944978cad070e10ec4c7889d197e2c64670869d046a2a041b6844d0fca11bc6118bba83532ec45938a9d07562b0c40c8839067230e418b830d0d72105c67e83d5101614840d8824911ee2464161833f198e243452e8d471a4a328459d86df03b6310449a8a97070e263c47a8461165a0c8406d8c8b06660bcc4978cad0876227465f8b190352338212ccca104b10cbe19784590641105e47b8919031e11845f243d591ee246448b8461031e2f9219cc8f71232118419c88f70362246412482b6867323dc48c84610d5e148427d87ed13da289c19c818f17c9016e03b805b1419096648e825919590e1e650898712e632b417e8c8b05e50bfe45283d484b324e44fe83b283df227408e8524836323dc48c846111ee24640d88915056a280a0d8c1b111ee118448c41b18362176c35688f71232111c48980db0a4213ec0f789170b42222c46b88f511e6228c1d3880b0b1a1cec45b8ba1042e172c330818f0cca19a41c384ad0ac21c520f7c8f71232111c0c788fe836323dc48c84610586209c4898549122e332461c881917622c9c0f78a9d0756243452e88f7123211840d681db158620e418b830d10560b0c6638d471a4a06c440c88f71232118429080db035106c668584c31406322a0d6c8f71232148435786df09962cec364850e8353044c48c82c3121a111c0c781f5140a1b840d881a9035a27c42e1839b02d22834266820300fa0bbc07282ff15ed07be47b8919058611842a988f71232118416181ef1406322a0f7c8f70a92246423089c1122e09646858913199230e45d88b27158620644918ab1090e0c5c18681ef121a00dc415880b0586331c52e84471a8e3494261818f03b6105c2d58b3b08a216ec3258b3d07ba07cc0d888bc8aa7280c48a42599232063c12c44c3989a310462b8ca10d722f0c24b8725195a33f46508987131e130c533454b918e0392261ccfd122e0e941e68c970985152647b8919088e11840c788fe80cf029403341e186620782292c6330c6d130e6768a20892f313448986db073d0f8601b83db043a3272113c22707c110ee48b85670ad215b42b589e3175d00fe04e803e884f1b143bc44199886315c21d44038da22dc2180c8af06020bfa1f4cb9f03b22e721e9c02300422cba1e6c15902da1c820d1c19f03461c821d2c01900362cba067c5470142033a1cfc5a90da20bca1cec8f712310c1649683aa85ef) (q (ReplayFast.packedGroup 6 0x332466380ef00fe2ec4522849712f6057c64a807703a60962163c3d3034607aa155c8ab1232005c544881f06de29d40698c330ff612bc3e586d684b32c4c25f81c681df243c364890f122622ac18a84d481cf243c2f280e7068e246422f80e7068e2b5c48980ef0f7d08ee5588aa7047503be663890f068e24640c780e70d92169c2bb8a9d0ef62dd404f817714a22df434082831916244c2d08b890f3a20ac4558d0b17da2a743bd809f02ee29441e1848b08de1c9467e8b7d17223284626891315622a9c5b4823b0d161b6c24b8437131e266c5d8817716fa2e4411d868b194231344898b390952310c20c8259192a2c646548bd91a3a143c68d8d0d1a02166c5808b27166a2032073c899068e24642d38913121e22a42f282c3198e148440587fd01ce0fdc1b6836b028a1b244998b690b6e2ce454e8ab1154e1dc41a3891906b633f43bd8b75013e05dc52883c3187210746508577189a2df44878b890d021e740c78a03172208ec2378bc319161a2c3928c41070e263c0778bb1055503be64a825919522c6448c835b19fa110c415839b089a123c267880d0929039e54e877b16ea027c0bb8a510786243c2f285a712260d1c48c88a90586202c3fe8c39083a14846638d250aee2df459c8d0b1056039c48785e512261efc2d3882b1a162a743bd8b75013e05dc52883c3121e1794489834712320b0c40587fd187210746638d25194215dc6268b7d17121a043ce818f14062e442378be5191633f439285d901de2c9c4d7880d05ee125c5d88a4481df2dd462683471a4a169c489890f1152179448c82c310161ff461c8d0b10562e2454e817716fa1dec04f8a510d021e740c78be519fa0f0c20e846f1406322c39285d906562e44502844703ea331c6508577058e2e5403f80bd176205145a48091012a1304077820516050b1e54e817716fa2e444898ab116d215d440685e681cf243459286070c5e1ac426e82c70dbe328c64787390b3e203423780e70d8633bc57c858a81cf24641618ca116ea2e243ce818f140633cc5f28c8b0d1633f42c04077989a30e45ba817716fa2e443ce8a451882315c48980e700ed123e4878809091e0d3452345818e4a16022f3c68b0b01176654e817716fa2e4466383cd09822ec452245cd989a244c1868bc3073e0fa452244d59226243c25f849f0ff6177c46085c509a9169e1a38919088e063c48b889911fd168648c8447031e10b416183b48b3f1e7444b459b994232546548b010132296c183890b02f6100a2c6c90d164a18bc353458b946a14ca2c3c41919290d1e47b891080ef243c25f83d3074a2acc597857f068e01dc5564577922a24442bb8919057222645014581892e0bda2bbc8f71221159629086c90ac915d654e85e68acb140c2b385648a272a9c28942ab989a30e46208c570f3a2e244898b7508320aac4db883a8ae71e745c48b75153a12a42f34571847e150a0bccb4902f22a1412d4403989a244c20185128ac7243c48989f28ac320ac226455f84a213f22adcb010132296c483890a8aa716b45364377921e16dc45584bf0da615ca180cca9089505de3bd8a6a82e7225455d40eb9a2e03ac1bb8b3082e305d40b8817702e60c022a8cbd9098734942614547869a151a29fc53f1631152636086e48a7f338c28b453597c2143a108c85910ae08441db4501860611f427644ef89de0eaa108c5010421133e38e84cf0a63349448445259a3a16e2287c5b9099d13e66808d1d1a1a1f74267c34b099d130636d8c41070e315c4c780e71336096426044ef952228e2267c33507c5121e65483cd19c505362438a9102990bde4b98241131e0bda261c39d1a3a130c1f1425d84ba281c3be444b8be2112a260c39d163213041f144c392120cd2260caef066912565808d1d09073404225446f989a244c4ae86d10d7111962cd8cbd099d11762c5899c889b2bac4ce444b95d6344221dccaf198110de6568986884b32b4660440d90d625321f0c94712990f0e435894a873b351c49f434b9a8e10da19acd470e2d0bae480890e8293207c0a440ab8fea02aa0edc44b03b50b6647b89108363260c0d84087810e2452114c24904510b5e1b783c28563149c1754227844e244a141c28312310a965b0891884fb29bc488425b822e13020c2c73b0929020e54a808282c30d2c24b411787561eea036c06d11ee2462036c46111ee01b448b8447031e23fa06dc8a3152502b63578649149102a63628521087501b61ce806d04922a5415b406d815a00c403689130ba21c4c4518117073a02a4357880b152a270447980db02c20954438873b04b6027424482a5066a134c3fd8b4d05621db40c281cc84b7058412a8a9506621a920b0c031073a2a5406d891311461ea208bc03100da0e7405480ad11ee22243238cc9041e244c15c825b09a62a5406d8161022e028428884ee815b02b41ce8915152a0ae45bb40ad80da244c66480310e26228c1ce891505720cb440580a9152a23cc06d83e1013a122405682d70f521fec12a88710eda061416c88210b3e08841ec827d0f1625821f0c031073a2a5406d8434829b11940a6433584ae0f8411142d59016220c44d8372856313ec35788d7073a2e8423482170b32133424142098fa20e2a0cbc72512f503d65dc8c9481530e7423080a9073a092415b40a980da24342ed87191116) (ReplayFast.packedGroup 6 0x111c47f89150fb60cdc27d84e1082510ae4888031121e244c39c873b17421abc29082170d910ece22789ac873f3134489863d0c7e1b4453042e5989a244c67383b2857b342c2a842a7888e1f0450f41df86521a720dbc5610bcd012e36f8c390ef613bc18b830d10721ae45c482a7030e0b94530839f036e0bf2015c42b070200ac15e804b03bd0e0602a89cd07011a9e4c786a68d3b092458a430199c60c0429844198ffe243a1cfcadd073d0bee2b3841885932b7417d410586ca0b2408245e7922e235c2ab4413922e202c1ab437f931e1a721bdc37b06fe104a261c48308ba130a1efc5e716e60f7a356cc4d1226322c48a85a50d3232d452d8b471215148e12482c30962148c16346a784821a7658c85508897112c298417b94b60c1c0bd890a8d372e8c4148bc08d271a4c0ce855a8b0f31342c346939916245458087ad0ab731342ad89128803100461246818ad22a3a2a8c91719fa20ac2a843c38ee61712163c24916c504d654e877b164e0eac43a83c3022e0c342378c4d121a322c5e18135058e2c6432085830aa104d65938a9d0ef60eac43a8117061a31345e1890d19160b1c48981351229162e489846910ca1baa13dc03904f50f964548b68853f2684163898f04822c645ec899f073a0f8c19a8c970a610a5e48983e5053e0a5a07ac0f509a1158635b8c9085fb338c17e858b0ac10ece29d86d1076507fe2c181fe8cef2f645f28cfc873f19441cf82fd131e266c1ce83e3066a14c45ec8b190b16338c36882fa8cd30a744de42a7829a0a9a26bc90d14ca135c23645b99a3616e217ec2fd032d09d657c82748ad724442e987ed0e061e9c44f8b2884cf09244d1833f0ad5001e13380068ccb06740cf833f01de15ae19983208ac3263c2b04551933615422b0c99b0ac107fe4cf84c2828f1434362883509e217443fd878f0a262d442b58bbd028e1d8c3ac81ff06e615ec55c8c0f0c021bfc437872a8cc3243c59d8a5d033115861ce8b1907c62f64298833489a332a421d8b1917b215841ce83e3066a1344298445388a6246232dc8f71221195600880150ea513be3bd84ef02ed0afe2528929057d16e668f85b8869734741a545319a3a14c2328cc4312690e76692839c886f200421b43df87be10da320c725086d18fe40089728c7b0f7c4b9463b900225ea2f3c3df12f5045e08b870487671a6c1d944c1920a100a12ec2c304b9069e19881a687af0f5c26045d58baa179a31cc8f7122105060a0890c83bf077c48c40ab95f202aa30bc8f712211396272891888af23dc48843d7829a115a00ec90d003a0f5c181446f891611ba30ac30d07f211ba309c02f00ce115203ccaab0b25016e03c805a821b17bc08645a1922a235c31e430992221b0c290830881df03bc48a42758b4211a20d7c6b10a4209d457c8692835706bc0d58af68727243408783f706d6034a093c35b1302131410e88f90726049a29cc2250a71182e2e2859b957a23b21aec2c306ba0512229c3f706da166a210cc4d08a6244a0dbc421036d180e48988a9097e1fec46a870710e21b32229c453080517c60b082f3189e1ff461c45e996ea243c54e877b167613bc5be8ab105ee13020ebc5d103ad179e50487a28bb3243435b85d8826b09042128cb5196e296c65487e712e204d464a8a6915c9177611a833f0eba28520a6c14d02ed17662ee8b108baf16bc474885d1146202c53645b199420bf412045a7953a2ac4553883e87d72cec4878aa707d513064b28a5d098116862d887768b370fdc1b583628b2f24342cb86768b0304242c0443d9232230c39b442187a6068c32042c78ef60eac43a81170e0a0c3417985a9058e29a20c5cb89153a2ac408b818a863f16dc455862483172e4451740d9884210f41da40d594e2243202dc9c30c7d011619f844700b62a1c0218a0f031612b406a831f01b201141f38b528b1b105467e458b85fa145a2c0c0ff0f0513de48a87d509ed050609283bd028115de40588a30f1915d642e8c1a87ff29cc4bc4179964e045c5ba817907fd13de27b879e8043006401089f112be24aa2a0c5210d250eb601783ac81b7223c06d43eb953a2ac417b88ca83b70fac0ed45358a421ac4648451b8b6a29b2287c5210a1d144e2b485d68a1f1b1461844e588be0d7c20d44c196ea2c9412d84c089ab111c41844cf849200bc4e944c18f3a2912257cca9074a338a24ac919014a029c1dc8a4282bf057c44c8910891f027c1e1444583ee1ac40a040df81be2d4a145c38b08da0a2c2a044198a061bea0bdc17b068d079e28f81e687131b2c35e84ec870f2ce42c6890e84772a7411d4347953a2ac428943158586029c052838885ef2a744ad42ab921e20340f784e482bf245c0af8919085a0b0c370425996ea296c18383e91311074e1e98c7c82bf23dc488407780ee2442077cc5508d9039e68e853480ef22641a3890f01ce244c03b854f0b4e146c48c83f706da0dac069407791320d1c03b891301ce15dc48c8445031e169c2c7890f0bca22a448c84450a420b0c0778a01097e1b243fd8b69110a1b5c3e187d081df24641618a890b860db40a240779132243c2f285a71226039c48783471232063c1558a9d0ef62dd404f817714a20f0c5be8681091611bc1a38919031e111c3288c8b0e4a1484487891311562e245c8879d0aee039c49385a71a4a))) (q (q (ReplayFast.packedGroup 6 0x2cec55381691226202c4518841187229843bd814d062e0c3436d81cb191a0ec441581b508de1fec29088f519fa012c48882d90189012e685813105fa28441e681a31432258446d8352807b32344868b250bb60e9c12a803d009633f419c837900a901ce48b8cff00e6095c1ed821f12261fec24f871311460ca419c835b026210d424086590cf609fc39c8381025e3012039c339121a2c9440f835b0bb6036c09884810cb221c404389130ff61964486849f0a42228c35780730ac212342ca831112c200e41354087991a021c075804a84d7275c4bb404b989a2a745588aa71222244c02580c51a1500ae10f83db04ae0ce4015835b026210d20e5c913093e148426981ca847f127c48986af0bca29245ab8746839f244402381cf11322cb2116cb190985073e05889130e26243c02389110316073c2c982550551073e44c8910831714841844047808e20ba0bec013014a12aa08cc57915fa1c52023c9111132011a07bc49b0c51011e023891111ee063c5f240e18a4e17bc48788a50d9212e426d8884808f244448a80e10a4e011c058811913aa03dc19981448233038448880b10a4e011c08c8333028903de48a891711ae202c47a84fb0d5e24bc2708a17039e03dc1c5856d06ae278c1c286dd1571046648b880b11ea245427d86af125e138450b81cf10c215b41ab87d315710386488818b08ea05f40708047049202c448a88f708c204643cb88ad06ca10b420d4119922202c402380e102fa062c23086af045a0464486848d0492245427d823f059a0d942798c070f36128c304423f9222011c070817d08c2092447b8bfa823311d41a288f7005e12ac0528118845b24440c5881d121e330c486845107062444230817d008e038412488f717f5062e488889902fa011c0708249122223dc0c5800117f5062e4888abd031506d65c4879d0819062e48880b1122a171407086af1742166c10b855482fb05f444c891082fb245c070891102fa17b43248ae9161d05f648a80b1122217140be8917122a235c02384fb0df218ac0a2417d957a11a40588917122a171446b8047122213ec325817d0369061e48d8b191602130a0bec1450f661e92070c911113203820b4cb89030d051616182c681c3038448888f7031e2f92070c9110a4202c448a84fb0d5e245c46b80e10bda19245878599042e04540c785cb099a05a209cccfd032e1a9a070c915122e235c26987f50a4223d427d86af0b8a11a43e8817d0df21fbc1358837071618042a181f9044a08b444282b31309011e058849f122214840708911016224540c580470f2a17143fa8ae90b29038648680e10316244405889151226011c3ca88a30e2604e43fa83ad054d04e63ca81ca808f244444c8047031605140428138828b244447b8be480e719f448940479222148448880b11226245448b85d11742062c07082010d5e085c05782c3122624542e88ba10e26228c27d86af028a08fc12780850cb2011c1a6847500e508fe48a85d11742235c6038337031e30b42468046828b13841998c0704aa16fc116823f027d04e618a8bf681c302c424f890f122202c448a80e10b8a114448b891308ea062c38981390f820d743b940e19222148409c82c301c104e644c891081c32444487818b0162244c48a84fb0d5e03840588911122a23dc27d86af04aa301c19b887109c204e4216841b06ce0d940a240e181c209f448b891111ee0d4405280a7160a10b420d4351868614ca13ec9150d5e17442288ba1042e13340c7804683170b0c48880b1122a244c290849f09a6228c0e58917061223dc13e89130a42127c26987fb0d5e13ec45187130316072c48b83090fea23dc3c885c5174212342308217015e1db44b08409138a063c5d1427d84fa1ea434f813084fb148418486af122a13ec48988a30e261fec0c584d311ea21942468649042e09f447980af0eda25843bf84050f0223420e5c6af0ba211a45d08217031e13340e543099226177c2a6429f8afa11a20e5c4470395062e0fc876d045a15c20bec521122a13ec35788d70b421fdc20040f7922a235c07b405b80b604c205ec8a5101602f2070c9130e261c32023c91511ae13ec35785c50c1611a43e8808109ce11b402380e08273245448b841311ae142a099c53906a2187205eca75157e2212058c9110266244444c80bd04920b0c4888031121e0c242588c4b088e02c4543897d014e277404a80c681632444018890f01620c2447988f50586148405e8b2d122a13ec35782c7066e13844978bb1153a05dc3bd8317061a111c6258c8b10720924258833f198e17944528b3919422ac455386c91492063c3ed81cf0ada0aac4d588ff0fae10442178139144a104c48b8cfd164e062c61c8ab90e46236414f8d0b114e2a0404587e50f9e18d2099c8f7123102f64888899017a244447b82c3140502f64888899122200c448788a50bca244c223813300fe0b0c1a185330269025603f80bd012a051209ac90f0cf2063c0be4133922200c448784470586148448a80b1122623dc5d88cc70bca229459c8ca10d5e2ac455386c91492177c5b48679031e10bc2b1864b135623fc3eb87ab08220d3459e891719fa30e429983dd105604d4685865f0736211c1b685c70ed604cc5c38221180902c6488842b058600c448785e50d5e02c42908a49113221c40c88b2d058e) (ReplayFast.packedGroup 6 0x2c642c1889900b902564888899187200ac5ba8b89153a2ac4553814d13961e7402d83eb0d16313453089131146322c650877b013e0bc4247841d112e1ae4179864116760bdc03989110a420b0c223818f198e245400e815f10562804370832b17ca10a467e898f012a322c6508641198e00ac0c78be519fa263c5448c4d14c200742238021122a2e240af882b00f22ec465a8cb704b21f9c1648ca9084a1ab42ad84c2812b243459285db0d6214d41d389af0aae095440687db048204e41908b191a160d042268113073a0cf45d883e31606304c210833519c605fc48d853108ca120a043c095151101161a182c3031e244c12481e9065e011202ec33f003a07a412482c3088e063c1958a8917ca154468588a70226170c11a836d067a19a40a1405b80e630e44888899010e14841618447031e24540af880b14022f940588c8b19422a743bd802b16ea027c178848f083a1e745c48ab1154e05344e588970d72021c5d88a4505e61904663818f17ca33f44c782c3122a057c2238a0104920cfc197801d03d21b24290880b00b632d465b805d0fce342c26882c90952169c593888b0a6a1b9a02dc249096200ac0c78be515121e7454e877b16ea027c1788b8915622a9c0a689cb112e291417988a5091e107435c801d088e00846508cc702be202c415813900f2016c56e84dd01d102c648686071116099c37340879132244c25f8c4d0d921794452802b16ea2e2454e8ab1154e05344e585210586111c0c7891502be202c5008be5010e00ac0c78be519fa2a243ce8a9d0ef62dd404f82f1112e2294247841d0d72007422380211942331c645891502be202c4158bb1148a0bcc5308641131e01e465a8cb70fce03d468585c3071e16046238adb0b5a18941be89b902a6152a043c90d0c0e1ac444584dd137e135c12a83d480f333f4320898f048204e458c8d0b089a0e3c1ce858107c62cbc180833480e723dc488405d860e00841f78113046a0cf430883030752160200ec02b00ee244444c8b2d0056057c405890f00ee2dd45c48a9d02ee272c3ce877b013e0bc444b8911003a123c24588a51082030403988f705ce1d3439a87330e962454444874500f2243c45285210d92017409f851d020d01e648785e5114a057c40585210d9227d4398876f172e16b420a837d083101ce645891511ee24640c7815f114a0b9c12a880b11e623d444c8cc70e961d342f2879d1942111c2588a8917ca0b0c290842f17621b242c28a4500b615e42f8853d0cea04e200ec02b003a244403b889916590076488801d11ee246200ec911031e23dc44c8be51222226447b8bb10039012e22e839d07c60cd429888bb09061634685401d99fa331c0158077057630e43ce8a9d0ef62dd404f82f1171205dc4e58897148a2364247848b0d72245400e8927121e24442f28c8b02be202c2f8863b131e09244528447058614840a284b114020cdc025807f08a6342c2a88b190a2e338c5308c4f0269012e0158077057630e43ce8a9d0ef62dd404f82f1171205dc4e58897148a2364247848b0d722454493890f12221794645815f101617c431d898f114a20ac11d86c909521cc456e8ce30a2e2c64226839d07c60cd429884831602246c3a08b690ff630b43e186d6803b00ac0c78c8b122a1e7454e877b16ea027c1788b8902ee272c44b848f091630e435c890f12221794452807702be202c6508447003a24341c386070d6223dc1d3888b0d16189c663889904aa17c4406852109622a2447f81390d92016a00ec911003a226403c401d80561e7454e877b16ea027c1788b8902ee272c44b890f12221794645815f101601dc5d88a450be20b0c0fa8cc7088e32840c7848f091630e435c88a5003a00ac61c879d153a1dec5ba809f05e22e240bb89cb112e2444247848b0d722264039401d89ba23dc44c88f511e62c9c502804b150e2e5403f8b8d01a602546858093012207f4102813919ae0072025c911121e00ac03b8249058628143648b39153a12c465082bb0f3a1dec5ba809f05e22e240bb89cb112e2ec452288d9091e122c35c85e502be202c2f88437198e33f44c7833f031e22944158ab10ae62b746718ca9084a012c2a8844d1a16229c1ce808b07c62da45f783350c6e112a03cc2c3088e063c32d8ba280e700ac3ce8a9d0ef62dd404f82f1171205dc4e58897121e24442f28c8b02be202c03b8bb1148a17c41618249198e32840c78915114a14840a284b1066e01cc47b891080e7281436488f511e6016c09c811d113a0aac0f78215183a1874159820d124a14f202dc2c3067e111c68588a701161d7c2ee4055888e1c044868145058609c41398a0119a9012e65085a502f61a62023c15915a100ae488802b11ee2462015c82f12222264015403d854200d4529402b80562cb4023402b839e011c15c80b11222244c45187130056164c12a8253010a00f4023802b0b26021412982550162244c38988a3039e244440583731116243447b805b09020d340be823900f100f648b88f700b6144424080a5185d00ae05889130e26228c0e7804705720ca45d88cc712221fec11f8b3b08ae01cc48880b1039e115c11f8b3b1226228c02383291762331c415880b1082072c01e89110162072c489880b114621040e780470652331c16c802b122223cc16c8c4d153a2ec455880b1047e)) (q (ReplayFast.packedGroup 6 0x2a743bd802b16ea027c5588aa7029a294400e848f198e0cfc16180df08c2051452a83371762268c186846701d2313c0608911138223d435886c511e22f94488801d0d62150432985350056057c0ee8a9d0ef62dd404f8ab1154e0534528830d1116202c05886e702c216a446685e9178615ac61c40e982be222c00e880b114624440d7873906e5037e1618095198e02f4645891519422a743bd802b16ea027c5588aa7029a294400e848f164e132c2308bb1061a119c0bc87231222270447a88f30d8a037c00e86c5153a00ac5588aa717622c9c2658179121a0b0c663815f199230e406d842d0dc1037e627816101be04e421686e081bf007465a8cb7023a227401d87e70fc2243c452869481b7328454e877b00562dd404f8ab1154e0534528830d091e119c39182f30c8200740af8cfd0272263c26882c90cc207bc25f831e80770cfc00e815f101632d465b8a5b15b6311c3f385bd128a2b4c0b6803b046e2d645d340bd91ee244204ac15f012a222c48988a3003a202c48883730e7206ba058cca1131a2b6c09c409588c2331c1618911176223dc4e088f511e6280c043c9130056057c6648c39153a2c9c2658ab1154e01dc1eb801d0d8a0b0c3bd8b75091e027c0a68a51121a096c2cf846f194220ac48a8c8b092e190403c8661097e0c7c0f78139085a1b8203ccc8b0b0e32a421d805b163222ec0ff405d8b5204e2022c8f71231007600e891111ee246200ec911003a063c21888f711320a02020c6c90179007600e891911ee244200ec04102be24446648913003a017402189150fda202c02283450492191c03c801d00ba01040af8911199202c203cc90d0b2e19742ed86b1094e2af4306848504de1e9c3b783f312dd01760208911122a036c020815f12222454290818f1112202c47b889900ba1ac4069405d9222226447b802b0082057c6648913122a00745d88cc7153a1dec5ba809f05e2123c3ce8b8915622a9c0a689cb112e122c0608c4f012a1b6c64581610576063c59385a70952339c1ef8ce300ba322c020802b02be244466489130576313c5c4801d122a02545d8879d16ea2c9c2d384a919ce338c54e877b013e0bc45588aa7029a272c44b8161091e122c06086db07be226447b8a5d198e09244158079124e145c0628b01123613040a28b3b06ea09b40434079803a080c0fd8911113223dc0fa804102be3324489818f122a202c223833f058605145f2832b085e05c4138826d04e604f4552858502a2101a02ec079124e145c58c858300ba0b0c5f288a70aa101e648888f311ea226447b802b02be245402081f5153a1dec5ba809f05e2123c3ce8b8915622a9c0a689cb112e122c66480c11916313c00e8913012a05840c78701101620ac650844703d201741618be51512008421783e70e3e0c2c03c40db82be14840c788891016243435888f71132034e22382c317ca10bc4d98a2a8163244c20b81f501a5021e0ae829280bb244c124818f09a90106020891911ee244202dcc8b0d250106488889918720074020805d00b6244404380b081a7010c1248201031e111c256822713fe20c445883e701be00f2043c417068a010c1248201031e111c16184ad0656021c19781d118260a741f38298816324544938913189a034c00e8201191629840588ce307a60e9457140b194c200ac0c78cc7153a1dec5ba809f05e2123c20e8c8b122a00741618a1d0dc20cac5f28bb11a1610a40398cfd061a25745e182f307be02c2069c713114600ac0c7801d0f3a2e240af880b16ea2a7422382c3047228745e48521143e2ec4069811511ca291412789cf1396301c1d58337164e1ac4479891e818b331c58c8583009502c628b837e8083017402d891118722264020409596ea2a745538ab1029a272c3ce8bb11489010604a824905762a743bd802b16ea027c178848f083a1e745c48aa7156205344e588970d722454493818f198e322c00e844705860cfc1958be5028a2ec41978cfd064e29141798197131e0314015818f17ca33f46638c8b153a1dec5ba809f05e2123c20e879d17122a9c558814d1396225c35c8915124e02545d88a4505e6065c4c782c304920cfc197815f088e2804544832b003a07a447a852111461fec4e088f3008214840158b7507d6169c364856501622c9a020c4a90592145c58c85511a16229c0898235067a0a74609829908fa01240208a110aba270c297857914fa013c46d847f038607640e340c5989e298467185171632154468588a7046a0a5c4ef88b281631cc42ab4095913200ac00e818f088e0084161879d153a1dec5ba809f05e22e245538ab1029a272c44b8c4d1786244c247841d0d7224544938cc71916057c405882b14021b841958be5085233f403985a9032e263c04a88f312261fec45188f50a42057c40586d70c060fec3e58553186502561f5868b14c2338c28b8b190aa2342c04a818f17ca33f45448cc70f3a0e3c2c08bb1165e12a46718ca70a2e061a04ac90d0a6a26fc4d7855717ea142426681d917d101ce15682af07a60e944ef8ae280bb23dc488405b9222063c00e84470586016c1008b9511ee2264043405b858632844888cc7153a1dec0158b75013e0bc42478c39083a322c3ce8b8915622a9c0a689cb112e1ae4039805b07d61a2c1798641012a092419f8bb1065e12a41648ca9084a) (ReplayFast.packedGroup 6 0x2444290890f0bca007436182bb153a1dec0158b75013e2c9c1d58a5117620c346508cc7089e131458281390b522f0c543867318721f8c4568c5904ca024c04640a99096296411b8477100d025619b801d0b6e22940af880b0ebe1d643b3876305aa29e44228ba711ba15e4433847b1249023e014800512222264229405d9222226454e877b00562dd404f8b27075629440148919000a2ec41868c4d1222057c4898cc918722f0c4868077005e228c30a82c306863284663801d101614842c88bf708a605f448a8c8b1a1601ac1b9873b0e722be404788f300ba15d456d8ab30b5204e424a8b0507b6087432a838d10be08c202ec919089e237447384c5160a342c4518ca11016286402e85a910ae04e445b884515b60d543a782b2811f244435d86ab042d01ae685891112320b0c2908a9d0ef600ac5ba809f14a22ec41868c4d02be244c6648c3917861854650801d101601ac015815f1106221c54e877b16ea027c5288bb1061a31344888913199230e45e186151232007422788dd11ce1314582805d0d761aac339821680d715d456d8ab30b5204e424a88290466195202ecca109da286402e402991ee2442002c0050cc62442002c005003a00a404a8d0b1222176c35886c50a4223dc36a88f10c4604bc48a40358ef62dd404f814d14a20c3466380350332339a002c0050cc62442025c913093e1744234403582c2090458c858319c632a45808461009500164868035000a00a404a8d0b067e2d2c047833f012a342c11a8005003a00a428688e902be202c028820b128a24f4488804908ee0a8c362852111ea13245148ac1106a1f143d7856913c61dbc2d788551136234c03588f314f9023e48a843106520b6c4a280b080d71a4423f4051867e007448786d308c20fdc047813512210016014801d0a9e243c3fd815f0bae143416189110d8a14845a880a90a1e2c8c60788df0eb215bc002876f007a2e0448a403580522434075802b00ee0074489854f02be175c04a8d0b0ff6228c28688e910160b0c48886c50a422d445918c0f14ee01242b7800514da16d4027891508620ca4035803502ea01441a7886508e6118407a404f820e244a014c029123223dc4884029809e0254685814707de110c01482c3067e03a42ce41478052244c08dc15f1116007440589110bb607740d7811b16790476290882c809f0254685844300520074015890f00ee0ddc2e986d3046a28f402482c3067e2b3c14a402980522d944884029823a0b0c04a8d0b0886051c11a833f146216f41768461067e08d41fb84b1009e0db41b5839908aa00a414c414788c20254685811d1222331c161844307ee0d6c1cd8cfd1406016c48a41358bca329202dcc4d0056057c40589131146210461c8ab1153a2a9c59384cb176205e4530877b16ea123c04f814d14a2096c486859f08de00742878ca11056322c2e68641131e016c00e88f50a421b14650815f105612fc2f288f305de0c7c0f78241163211341ce83e3066a14c42418b011952338c6318c65074a0f3445a8ab30f120b2c4f1868d0c6618c4469881680b719842c38ca900b610ec116411d91ee244204ac0950cc6244204ac11d003a025448885db0d621b1429088f711e21b5409a83290572163c1718320826b244408e8095122a04be00e802b02be077427881d70bb6222c5a685350d8a1ac4290880b0daa23c447b88e905860cac19f8267065e278c09a8151085a23fc231837b087e04bc151829d03c61dbc0dd85af028e21320a8c2c302be222c405898d0dce1dbc21782a3025d051e385871116be1a1a09ac8e9121e2c2c58482dc823b04743318910823b118404a80df023a244c19481448163243c0c78461057210c430d80b0825f244c19f82e9127902c615c8329003a23a419084fd069a12240584123928a298c569411d812a037c486801d02be175c2a7810701d62444362852116a22fd42bb8049000a118419484310c46065407ac90f05b60fdc4d389c302461bca075c8f71221037e06f8b9b1221037e2308915124e322c54e8b27099624343bd802b16ea027c5588aa7029a294424782c301d603d415d8107189e331c5d8830d08ce05e439186db02c218ec08e802b15622a745538b270996244448a80eb01ea2ec40bc8107189e1dec5ba809f029a294418686db0576123c2338723124e322c0b0863b058611841638cc70a420074362833f0a1a23a40af88a50b6e1a040c7812f01be229419b801d09e21484362815f0c8e079c28f826d05ce2be42bd81d5127a1d143a68601046e137c14540df9872298467185171632160c2a884ff01bd04be488801d031e229448a80eb01ea2ec466386c51382041c627833f0576118459c8499009228ec5f2802b15622a745538b27099605e43bd8b75013e0534528830d0db6123c2338723122a249c64581610c760b0c486815f101633f44c785511632145c6718a6119ce30e40cc888903d6233c61b411d8cc2339c67185171632160c2a8842d0dc1041e07a801d02be202c2a7890f1222270447a86c50a42051c2bb40f5803a1434474815f1016244c24f88a30ff6174448888f511e61b142908af90c16084428d40eb91ee244206fc7c90161025604a891911ee2442058c01d02be202c45285b70da620241ff4095816202542308b2c817b17c409c40b1817a322c48a80950576)))) (q (q (q (ReplayFast.packedGroup 6 0x78c1d18390806b00a400e8911121e17943618a3d114a292c48a88f7005e118447a8521028a114c4798094805300a4027801d12221b142908915008600bc01a833f000a11e400e815f046a082c49e80490546221453d81890edd00d6685812f01bd00a6027801d12221b14290802b02be245447b8043189e2a743bd8b75013e2a9c558814d14a2322c01782bb198e001423c880b19420b0c5d883f9061a257401485db0d6214d436a88f1101a12c4133846d006a0cfc1f7808b07ed00d668580350586113c470842f0aad00d617f85e902c22f9409c4029805e0aec48a8043189e2a745538ab1029a1dec0158b75013e24445d883f912ba294418682c31942013c00e86c50a42057c47b8c8b198e001437884791056243459384cb07ae058432080351222226448a8043122200ac00e88f70a421b1402780291a161794650802f0576313c54e8aa7156205343bd8b75013e2ec41fc895d191629441868b2709960f5c0b0833f05860cbc663800508f2051419b805d003a16dc4528005003e008c48689a701fe11e40af880b031220242598625044a2b9c0fb8af702a605540ab814f069226c4028829280bb203409c842d0dc100d659d8661006a339c4068ce30ad232a421d8b190b06017468588990aa210b4370405d85860cfc11a844304160bb40248bea80a3078c422885f023d00a600288990051013e00e89110d8a24540218c4f153a1dec0158b75013e2a9c558814d14a200bc00286f1091e243c59c88a50b6e179417b8a4b083209dc2cf848b0182013c0978005005e2ac448a8043189e24444878b3905ee007436285e5114a292c2db8419153a1dec0158b75013e2a9c0a68a51091e1bc413b859f0916030402788f701be0144685404f922a11e440685210056057c47b8a9d154e053464582bb0de2202c4158b7519420b0c4d08bb1000e00d45928b270bee17fc2fd888b113218b4133813f11ea1ca44668b28808700bc0028479067e0b0c48880430886041c00e800508f2010c11a803d07de1b14290801b02be0bd41768081181e1c2442d874305461d5446f82988087148400e88f50a1e228c0af880b0d0a20b4607838b08da1d743b087650ff219ac1b9885902b62ae409f82250a9100f648785e50f7d00be488803d005e22642c9402f922600ac4888077000a23dc01e801b005e0b0c1a1818f0402111c03f8109037100f600e89110a42001447b803d05720ca43628913114611e40af889906422d9c34284430dc500f6489811b0056244448a88f7000a23d403b8cc71762013c44c88f31382021c6858029921a0fdc1c78580800f09dc5a44005800a00a448c80070b2622644884009803a13c40af88f303ba1ac42ed88e9101616dc613828d157a09d42bc849c800f24540038029123224440978007003a244435880090ca61502004c9150056057c003888b101600140148009123211845fb80b1131a2b6c48888f3068a0b0c52a88f50d620b1c19b891f003a07742ed8bb1007a02a46858ca100860aec6458cc7153a1dec5ba809f167a313c03a801d02be202c45285b710a2211402e812280eb2cec2778a5107f20c344ae81390b522f0c61c826d16b21e9a02ec44f179900f6004803d153a1dec0158b75013e05dc528848f000e243c3178b39000a00a448a800900762c9436f82770b3e122c48c88a502be202c23085d31916331c00e8ca1011e2fdc685891117622d0405888f311ea181c5a482ab0e4602f201dc919121e22940af880b08c200742db85d3068a222c16182c717ee244452a8337168202c435888f311ea188448f85f7116d0026014891902be202c00e8005000e244c230891511460d0c16184531222301c52a86b111e623d419b891f0e5a2112003c02912320014003859311322442003c00500760d1415d8009122a249c645801d11d22a743bd802b16ea027c59383ab14a224340148919198e057c40582c312222ec4278802f07f20c3462780c1007a010c52e828f1a1611844e082c717ee02c467e8007163e2cec36f827716921b6c02e8aed0c7630e44c78a610a7e154202ec01d02be202c1368b59109216d43d34007846e25fc3de8007127900f6002802912322444161801d11d2057c405890f0d8617945268461058e114c19b8c01172e2afc3de80ee80770024014800512262444017c91902be007448a85d109e204342308713114623a440582c3180e114c19b826301a226ec59e81851046209427b8682801300a448c80051222002444c85928013017415d8a9d0ef600ac5ba809f164e0eac5288029123200145d8830d07f20b0c1a18ca1121a07d466389151916023402180a91a1611846038bf702fa0c9c058803b000a00a402e891908c22fdc1618c07064e2434046834302fa111c486802f12320b0c1a181f5001213140c7832b166600f4021896300ea0a1c11585c101ca0244063816e8077313c060803b027216a45e1818f18720cac13687d9127a0f9c1f8822b18262ccc07281f119d502c648c82c3020a125201ec043018602fc066803d08d502a61618343045208d41f78a2d0c210236645891500ba2a743bd802b16ea027c59383ab005224640028bb107f224441618343003a057c405890f114a16dc36185e50c321c9c526808f1a16118447988f50a42301c1558095189e0304054891917ee029405382c3180e) (ReplayFast.packedGroup 6 0x9ea014c8f712210026002803506de094422f837106c6207c488815f005e2b5c161852100121ac448988a310fa00a428786c50d0a06bc3878845174e1dd442e8a1b16ce1da2014ca9d0ef600a4488803116ea027c002803506de094422f837106c62ac4553814d14a200240178ad702be0d7c5d8830d0c2a21cc67e881f1056342c16185210d6231346638ca11712280c3ce818f0dc2272c48a8c8b148a0cac2148535135e034c36d849700e6203461c863f048229844c78b1919c6266c33b80e6806b0b0c002845f140a00be47b891080530024002845f04a20b0c5a5891100522e0c05280a7132500ae2778894805301dc48785cf0d6e0b0c002845f0a42111c48988ab04a200ac25f86c9031e207c1af83d5040e10bc38489bf129224541ec832912621db2004c02f000a117c1618a03122a001448980291222057c017803505ae0024362835f11e623d4439887d04a2243422f880b058614840fa83d1024a228c10981db031e1b84195803b000a076c22386c51226143c1b8836f121a057c40582c30a4207d41e881251146084c1938337166604f40d5803310c606341878143046e21143ba8ba7083e0edc42c840b124a286a01dc321069a0cec63c8a77166619cc45b854102061112004ca9d0ef62c9c1d58875005224440188b7514a2244c0af8bb1061a3134002802f006a0b5c2658aa7156205e436d835f19fa1854415845f0a42278448682131a1629746638ca11076111c0c7828305ca245464586410012161c4c782411952266c58c8b010cee13e201ac00508be0b0c502402f91ee2442014c02f1222001443f887d10e600a2017c8f7122100ae35789ab0bca2922014c0770d5e0b0c002845f0a42244c48788ab04a21b2425f818f17ca2fb42b183d5069a0c841948337122a24bc2b48412804b328454e877b013e0eac1fc8a51061a1c8c320898f13360b24654843b16322f641a583e3066a149468d8a5701320fa41a3890a8047243419f82c303d2111c0b88167004a0a240a1401d800a2784486833f058607a4223818f02e20ff403e866d0279006e45186850a8900261838ced125615fc25a856901922832002c005008a2442002c00504923134015815f04aa244c45180770036093c12983b912220b9c61c880b06e6222c4868bb1153a1dec5ba809f164e0eac528830d1786185452e8639003a00242eb8cc71056008c033861301ca043c07c8d0b18d200a41308b3b19fa1b7c0038a610a7600bc015815f1016001412982491226228c12783b904aa01dc00d891106e6222c48680230c260074004847509e2012a017cc8d152a0bf2011c02b02be202c00282491226228c12a80770036093c129891106e6222c48688870012007447a82d5122a15f4278889909d611d4087846904c6061442c89e3104620942bc8505094203f427b401b805e006c48a82b9086200141278253077209244898255114600243d484b5003a23a40af880b004624442878683152a186a017c0451221008e47b891080370014124891304aa228c00487a9096a1fec24f801d0a1a1c4c0af85d711d2202c30087cd0b8a16d4536885b023a2442004c02f00360014124802b00ee0024011402f8c722462011c02b000a092403b815f1016244c4518255003624441b9888b121a093c12983b90046019c07289b905f21cfa014cb05105204dc1d98c2880470014124802b003601dc0048a950056057c00d8911122a23dc6458a9d101600141248913114609541b9888b164e0eac48682c3068601dc1298cc70a6605f41c9806a8037006c5cd891080372a5400d8b4b0586280a00dc2c3000a093c015825307722a743bd8b75013e2a9c558814d14a232841248913114601dc6268cc704aa00740af880b10562454645801b12222ec408d86c506e60b9c47a830d0c2a2434593888718722974265800702c2190444c89c100520014124802b1226244408d8077121a008c44c801b07ee0e3c2c040299a1601e406d86610b6e0e82011ca95194200ac5ba8a9d0ef6027c0028249154e2ac40a68a51176218546458c4d061a244c08d8b27099601dc4868a5d000e0584320815f04aa228c48882e71872202c1b98887003a23d4362801b122a0b0c12782530772331c4158023000a0924489811b121a244400d89150586094c6638443024e0fdc1cd8cfd00b5008e68580791382198406d85b70d35006e47b8910800b00145cd89108013008c00d818f00690016017800512220ca444c8144800b00a400480050046006c0c780358402111c03f89428013007448a891111ee00bc0148345121e22942db85e50d861c9c01d8035113223d42298008806b2434488890f0bca00742db88a50d861884002818101fe00ec01780290e4e292c0af88f708f2202c16180350086327c60087bd1132199201dc915000a11e448788a5003a24442f286c31496203454e877b00562dd404f817714a22ce40af88f70052322c0178cc70de2202c6508bb107f20c3401a804f018200ec44c8b250962114c36f80b11a16001c05e404f806a2a743bd802b16ea027c0bb8a5100522ec418683f9194224540028479121e229400e89110bca1b0c525880d0b6e188401787271672057c47b8c8b198e1bc4405890d164e03fc0c086df000e1c8c2f880431a16226425880b10271010e1a282c3065e114c2d184e308b6)) (q (ReplayFast.packedGroup 6 0x14400e89131146001402e8213121a00e448a845f04a2000c38980dd0c8619bc432805b122e0d64025848105620d345838001025901e608981e480a3000c00e89130ff6001402e8213121a0da401c891508be0144057804b144614a40e481b680eb22ac0018a75008e019c61987fb13c61f440b186c680bb04c4028c01d1226228c00180510f51011e00187fb008d00e6002801d000624dc0c5803900060074489800504a20ae422f8329012e1c4c451805109020a14326804a8073245c00282510572117c1948097126e1abc02e83691016193c109804b121a011c24885db1116035451f86051506278c01c8ac90d510176001801d1226001412882b908be0ca404b87130262228c240805190fa0012025c9110d5e02bc10b401d9222148400280511542012c125801d122e0d7c02e812916dd01760258005003a245c1af88f7154210b420d401d800a092c02883d100ba21fc03c801d121e01d41a28003122a1f5427a8aa10096235c18d80a5014e218c03d82cd0782279a03dc005049601441e8805d10fe01e400e890f00ea13d400189150faa012c1a28aa111ae0c6c05280a710c623d447988f710ee21ec3578c070f26219c110857907822cac11789c5098901d648a800300ea16ec32b8508803b01e448a86af00ba13d40cf8159033a001402883d11542012c12588e30a2a04c41e7836f06e2245c26788d7008e00743ed834d05a20c8203ccaa100960cfc54640758d5e13d40568915033e05640ce80030ace007435a85c480d7000c0028521126e2a341a682fa80bb2444025805d00d6001443f8877122a13ec12586af00ea243c033834500f2122435186d9026501e603d804b00a201740358075121e019c1a286af000a21fc43b891509f62a8412584e103f20ccc36c8c07014a029c16689db01f6045403c861e80f7012c028805d00d601d44878067068a1abc002887d122a13ec1e88aa10496000c48b84510afa2af427083330db2301c05280a70252218c1e083ca80f308f441940758d5e012c028805d00d606240b6800510fa21cc48a83d10496000c1e78917041e235c2be852109a603dc22c8c0480d7012c161800510e6017448a84130096244447b842d09c9019e001852116f501760028b990095015648786c900061ad425c8a7d081e17ca028caa100a2015202dc0030bb20a7a02ac4f5121a1adc02585670a45014602a800510fe21ec439890d0d6e2a8402584910c0a28fc5b6803913f6179c0284055922a243400288fb1221014601c800513f6012c15c849100f6278c35488210442077c1de8a82809f13a4001404780060674023404b923223dc488404582c22f9c2d44035922201141618034808b23dc48c4043921e22a42e885e2807b0d2c2dc8042804f16c40134035806a2a845bb4035808a2444036890f114a17940258919154200d412a808513ee111c3eb8a8908220dcc04983dd07e900d6488806d121e244c55084bf0d9222942f28331007a301c18c832109120d34563803505d6093460e88710e721cec4eb841309b221a44bb404b91ee2442022c04b122201b448788a50bca0114128833108be0c8456a834d0d9221f45bb85628097312448c404584a20cc42448aa10631010e19a8aa107c5009e5308ca1004d00f648a8911154223dc501403b921e203431b8b20806b243c36485628063095419886a4805f244c25f88ab0cce1bac658402b8ade2dfa014c0d91231009e012816d004d00265808ca919c6068c00440279942322c48a8241084a12bc676402599160bcc5308c8b122a090421284871019008e28b8b3f0875007648a800307162b8430085d48007000c48c88f7122100262c38ce303a612a2001c2c3000a117c014800912222e6448a802515f6094419f832f100a23ec1de801d0d8a29544e0800303ee23c4195890d18b207c4013837106de21ec43b83ed15ae0514193802303b619c433982910729000e002802915ae342c48880250062057c415800908be2e6448a8805092633f46638ca117622a743bd8b75013e23ec59383ab07f229441868afb05ae132c5538ab102f21c8c64582bb121a009c33086510b5219044c7899b077a21cc43d886d0006090458c8bd906960f8c19a85251a36295c5808ca90592015461c4027800a002422f8911173224540128afb05ae0944161833f065e201447d83bd003a1b141b8836f10f621dc486815f00522b5c0a2833314aa0d840ed844702e204f40138039028627d411b8b1f174e19fc3404025921e009448886b10b9e002400280291732245422f814506660944161833f14aa14d436488f1000a03cc4d1855708721b82012c005121a0f4448789110052094422f82c300120cfc52a83610d92009408280f30b92179408081910256009c62c813a804b0b0c002825108be002419f814500522444502890f0d9224344e08877077e0f2401285b7007a293451e862100921f6428c8269046e06046108148804b0014004836104a2117c161833f14aa2e6448a8145066624440148ad7122e281440f88f511e621cc012891702ca24bc08c8994804b0f241b78371115a2ac44158cfd164e342c5d88c8b198e2e242b986e1088e10e45ea802500aa07dc515402585762a7459c802b164e2a9c5588117061a1b7c0bc86510b522dd4002890d07a2243c61c8025098e07ac4fa829b0196) (ReplayFast.packedGroup 6 0x60008913000a092455082b68003005c00280011222179455a87be802f00044868005122200dc19881f305861b0c2f285b7114a2a843e38b17003a0014488891719920cc455087c7097e17942db88a50d862c5c000890d006e202c16184890142005c48886c30b6e17944528005122e0cc455087c7097e189440582c3019a095443885e106fa0d345bf824d047a111c55b832300b5005e3a4888d01da088c55581c50bc209e405d834d142601e402d824d002d007602486a50062093c44680ed0a4200ac0318902802f113c4bc400192221794002800104aa1cec198873915f20b0c01f84bf1542020c43c85e1069a109c00b8aa105860014057801d044608dc060401d8bd610b44888aa101860d9400e4017818a245a000c9110bca031c48b8aa1002e000440d870f003b001416185eb015e01dc0ca8902802f005c16188a5122217940598880802f24442f286c30b6e229400b89110bca1b0c2db88a50222042c25e86250bfa12da00bcaf9097e18942fc85f508e214ac0554015831e0ec429d8c8b07a60e9402b400d95420032007c90f07120aac0b6803a801b003c006891305862444014890f0bca22a401a818f088e01fa007c09512210036019801d0586005c007834d177e17840068015078e0172007c9111226003c014802f0069003e032801d013a2fdc12f8255058200d400789150fda00a4487891300da22ac38980f100de06742d68149011501be014890f04aa00d448988ab0e2603c400789150c02024c064891700de02f2036c00f00ca007404e8bf704be0b041a182c3006a24543f687c70126111c00b8a0701921a3c045891712420234462806100de02dc05a881f078a0eec38080bd0162026a032cac51221003e0078ac51221003e5508911001e244c01a8cc9122e00a415c801d035a00bc2a380a101460242007c08f0572007422f800f122200a44878035122622ac25f86c9088e005c0678065069a0c4c050867b13f2218c11b8a7f00da0b4c554408f811e245c15c801d08be0cb44888029121e1224520831d04aa0d342288911005206a448740d3971222e2066c0cd158a2442066c91515420042063c8a3074d00be487872f018e1b242ef802e80bf000c050805e8197042c0888865074d006e00d89168193005c12e8002818f243c2f283e480a71b140294047808e0012009c013002a0b3c0d340c590222f7a059c0b31619030e5b58ac4809f013c00140c1859a195205fc9f7000502f61238034816310cc01a4011856a004450140af86ce00444e840ad9416000e001800481530b0c3318910814f2cec487802916ea0eba01ac0350039013e008804e806700cc48c40a580220af204cc0110189025e0088138812b23dc48c4093802206c2048c0110a21023e00882a4802f004400b408d80220ed2045c0110d2d021e0088a88810b004452140818022191203fc0110f5501f6008819a80f700444a7407980220fda03bc011174501d60088be480db004420d406b80221b82033c0111409017600889dc80b70044262405590262462027c91908be0b0c54580a3009d014e26686c91256243a008c8f71221003e007801104be2f1a028cb3716b611a2027c45f058a264a001c45f000500f6445803c809b0774213404b87ba0fd2024c34d0a65011e4548031110101065288614805300a400e403d921a07cc1ee8aaf117900e604e80d6806723dc488402980da2442001c00311ee2442001c00515ae244447b80050006063c5f6400385862444014890f003a01dc0c78033007200f448a890f0a42019c00e8077000a09440af8003033e0bec33280e10f6a1edc1e1403d922a000c47a815f1016243c5cb85e5114a148403389e308da013c4e7844f11b616cc5008c370fa2221c02a85c48073057c4058003172e019c0af8003089201ac0274033800a0d7c07140298c2e00a40c78bed000900a648888f7058600144888039007a244c01988fb0a421b144028029031e000c28688e9121a07d4002891307da09440af86e1028a0cfc2c4832b08720c9c5998269052624f402488df046e28a43dc8a99041100ce01e80391222001448988fb15f620140264029803a063c01c8911000a00f448988fb121a07d457d83bd100a0fb4290825102be000c21886e300521124220855f064a2ccc09e8033163a014c0df81c102de05ac0248040807b00740af880b17622a743bd8b75013e2a9c558814d14a20c341fc80030072249c68589111056012c5c48cc70f3a063c4e58a450e46016c645805d092e065c01e82c30072000c02e849f031e01d4488853502be000c2e887fb0a42001410c86e1077e0f2421c8557008e140c51186a10092182c0f689ee807b24345938a5d099620ec2c380231632160c33b899b007a0b0c645801d0f3a24442908aa71562342c5d8815f16ea2a7403a8cfd14ae2c0448d84030dc22cec21c805080eb001421684e480bb244401c804b000a23ec57d88050586013648681f5000a0ef40c786e1028a16241b0844706560c9c599813d0066218c0268a0d034a06840a0405b85060012028c4bf00e9012e00187fb0a42057c47484f10a262d4428784bb13ca15d434187570edd00e630b80050506245200ec01d0a42244200ec911003a0b6448c401d800600e400e830911ee001422f82d70586281201cc00500ba0da447b805100f2))) (q (q (ReplayFast.packedGroup 5 0x7c65080d1001d007e6268929013e000459d82bf14a20c345e180411a16244c52d8477019a025c2e685a904ee0f342d5801b164d0076056810f0101003e002803703e60cc401c8477019a1fec2e8850d001e098c09089e28033092400bc00515420ada008c01f0032064c21882df043601c40084015836625ac0de40118c1e017c22a400f819a1744007800503e601a419880370d8a1434021801111de043c24480a101522d4455584bb15f2052c28680050a6e2c8c44c8c888023033402a843c8013001401a80690011003e002803703e60cc401c400b801633244898ac5154200141618b768017245c5628aa10059002608081f312d22762000c001001a0924000802b002e0032000c02b000210b4344802e8003245c000879d003a2ce40148ab1094a05cc5c48b751396225c015800b114a002412480308013244c626846f12222ec42f285df16d233240698c390012095439c8b37061232842308a610db6331c0c780cd000a00440438c8b004a0c8c0228b1907be160c0524009989a2dd400e802915621294000802b000a2ec406989131222332461c8a610f3a2ce40b98b891396225c36d8cc70bca002c237882b1016229406684dd0e8e0b544868b2719422a8447a88f3001e07cc00a85ab073e00441208c8b00120262018c02b000a2a8415b402d831e01d2014c02b000a0cc455087c6803b00ac0028aa1003a0cc43e3401d80562a84002803f154200ac018842d122e0b0c0338005058a24442f2880b114a00741a685e104aa2aac01683a700960dca00ec01d006632840158029006210c46458423000210a4039842d122e2ec45ba8ab11252027c178830d1222332461c8aa1000a0cc40a28c4d178616a45c4879d07c2122c35c84bf0586019c36488f311ea179466388a5019a11d42d980bf0c4a0c8c0f7803a803b2a840158031085a245c00289110662051425f82c30002111c36485e51016063c02484bf12221b2400e852b006632840158029006210c46458423000210a4039842d122e2ec45ba8ab11252027c178830d1222332461c8aa1000a0cc40a28c4d178616a45c4879d07c2122c35c84bf0586019c22386c911e623d42f28cc71016063c0668ac713f211c4506839703a2069401e8749008e095405685e11a160d04280809680932cf42c5803d0a5a01f4182403f9226092415b403b9a16025a019caa1005600c42168917000a24441988145097e0b0c03386c911e623d440588a5019a17443fd849f0e8e2bc402888710a420c8c4a881cc80632a84015802f858601aa010c18f088e0082015cac51221007612282430ab100060008b9b1221005e0028aa1056d) (ReplayFast.packedGroup 4 0x932003c04f1222002c0018013187200040538b3b121e0024645800d16ea313466380cd176224345938ab517a2297467e804114a20c345e1800700060cc43e34007956216ac003849714c20f7c4c7801106da2aac1914011989a013c488800b1872298448980091916125c48b8001121e29740068b75198e00140668bb1014a2c6401180270b0e338c41d8b2f04c6217c2c0400f91ea1b14451880b03ba23cc4228b370421002621882b9154201aa002cac50012243400a8011122e0004487802103ba0b0c00283311016222c2ed8477019a2a843e3814512261b14007801b018e2cf425a82550a0e2f8c2ac401595420014161807906da02b41b58903032a0182008c005158a0044129824f07720b0c0c18aa100f500460088ac5000a0cc455082c30631004600886c5000a002448685db0912028c05080a9002a021435886d4802b00140508ac501462c1405483b9113203042f082e100b5004656280010042243a007c005158a14ac59e891304920ada004cac5001e245c216800b0011003e5628005001600dc01a81f306620b0c03480111542331c0078001121d004605c808900b2005402f80f915562a8418c400f801600d4405800501460044645800f001610b4004400f806e07cc19880390032244c5d88ab116ea30e452e8021003a)) (q (ReplayFast.packedGroup 2 0xe9c06582550e720014001804f0662000459d82bf0f8e2ac2002c04114a20c34161873d180e1784056834d000a034c026875b001d00166268c391786095467e818f122600246458911009e331c00280cd0006125c53083df131e029458c8023004e338c3fd8c6507a60e944b882c3088e14840f0875100a6) (ReplayFast.packedGroup 1 0x12222b1402780010492005a000c001031e2a840434001954200b4488804f000e176c001800b066200040538913114600345ba8bb1122e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800400000000000000a0000000000000000880200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800400000000000000a0000000000000000880200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800400000000000000a0000000000000000880200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 87, 91, 157, 159, 218, 231, 235, 251] 0x80008800400000000000000a0000000000000000880200004a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
