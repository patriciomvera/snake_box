import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x820fc1e83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023e46c879)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd259d338)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a27446885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb9d6c2d6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21b428831) (leaf 0x129822)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e23c44887) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc708df)) (.fork (leaf 0x1762dc59833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2644a885) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc4581300)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x106a0b) (leaf 0xf3de03be)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15229444885)) (.fork (leaf 0x1622b454891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xd75a7248)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x108159) (leaf 0xbe57523a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x42004)) (.fork (leaf 0x15229c52829) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xeedd63aa)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11e23445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xb3d60234)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12781e)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x121812)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0xf85e925a)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 11 2 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 1 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 20 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xd4da2246)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x10f18d) (leaf 0x115623444))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xbbd702de)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16e2a453827) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12a824)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15226444885) (leaf 0x133836))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c629c528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10a16d) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x120810)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x9211404805)) (.fork (leaf 0x15e2b45582b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf5de43c6)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 19 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1d239c718c7)) (.fork (leaf 0x12621441803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xdadae24a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x64048)) (.fork (leaf 0x15229444829) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db256)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11b806)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2a452825) (leaf 0x1428d4))) (.fork (.fork (leaf 0x108a0f) (leaf 0x1288a0)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0xfadee3da)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 12 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 21 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fa1f43685d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe21a428849)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x123896)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbad6e238)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xe9dcc252)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15226444887) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16a2cc52895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x12689c)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x10f1f5)) (.fork (leaf 0x16a2644a885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x10915d) (leaf 0xc6d8630a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xf4de23c2)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 3 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19a31446885)) (.fork (leaf 0x1822c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xd95ab248)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23b468871)) (.fork (leaf 0x1a626c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc057923a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xf05d9256)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb55632c4)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15a29451885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xe2dbe24e)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x10d1f7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda19431825) (leaf 0xcdd94242)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x7a0d40e815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0xf95eb3d4)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 4 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 1 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xd65a5246)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a22444788d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e4788e1)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xecdd23a2)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x15226448889) (leaf 0x10c611420))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe05b924c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13225c49887) (leaf 0x124641274))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xca58d240)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11e21c07807)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf75e725a)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 17 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 20 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105209411821441004) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762d459893) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xdbdb035e)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225449885) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f2fc)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf3)) (.fork (leaf 0x1d22c454829) (leaf 0x148860))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xf25dd3b8)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a24446885) (leaf 0x13583a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb8569236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xe65c5250)) (leaf 0x1121d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x114197) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd159b244)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe21a418829)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0xfc5f125c)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd2d9e33a)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19a2b446885) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11c808)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15229c51827) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xe8dca252)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d239c648a9)) (.fork (leaf 0x18e25c47887) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f47c8f5)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xdd5b3364)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1aa2744c895) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc5d84306)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xf45e13c0)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 16 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1da394718c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13a25446885)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xd85a9248)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b474871)) (.fork (leaf 0x1a625449883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbf57723a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4e01c)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15623c4688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x107151) (leaf 0xb45612c0)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15229451885) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xe1dbc24e)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2644b887) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xccd92242)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762ac5182b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xf8dea25a)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 1 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 2 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1b634c2d853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1762744d893) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd55a3344)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x11662526c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023f4788c1)) (.fork (leaf 0x15229c43827) (leaf 0x1458da))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0xec5d1254)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1f23a464869)) (.fork (leaf 0x13222442809) (leaf 0x10be10266))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xc958b240)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x9a11406805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12d8aa)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 10 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 17 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23442805) (leaf 0x107607262))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d459833) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x13a2544681d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xdb5af35c)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc257d23c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x70060)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb7567236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0xe5dc4250)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd0599244)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2b45588d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10817b) (leaf 0xfbdf025c)) (leaf 0x3bc3f86f8da1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 12 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 21 5 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x19a32c2684b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd45a1246)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xbb56f2dc)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e2a453887) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xeadce252)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d2394648a9)) (.fork (leaf 0x1922a444887) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x119882)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13225442815) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2a04c02803)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf55e33c4)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 3 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x106605262))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1d232454889)) (.fork (leaf 0x1e2304588a9) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1161fb)) (.fork (leaf 0x10f19b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12581a)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e234458871)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x43)) (.fork (leaf 0x1d22a453829) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xf0dda256)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a23445885) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb65652c8)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe3dc024e)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1141f7)) (.fork (leaf 0x1ae2644b817) (leaf 0x128649276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xced96242)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x16e25c1b817)) (.fork (leaf 0x1622b45588d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xfa5ed25c)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 1 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 2 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d638c35863)) (.fork (leaf 0x1822c4578a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x124818)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1a22c44888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x11d80a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023e4708c1)) (.fork (leaf 0x15229c52889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xeddd4254)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11a804)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba24c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13225c49817) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xcb58f240)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xf7de825a)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023f47a87d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xdc5b1360)) (leaf 0x3943a86d0ce19832c6108a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a25449885) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7f07e)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xf35df258)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb8d6a2d2)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15a29442825) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xe75c7250)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b22644b895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd1d9c336)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0xfcdf225c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 12 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400708de1b034050060)) (.fork (leaf 0xfa1d43685d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd2d9e244)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19a27446885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xba56d2d8)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15229c51887) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x1298a2)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14e25c47887) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2cc51893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xdd5b324a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc4d82302)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xf45e1258)) (leaf 0x1c236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 2 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x104e02262))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19231444885)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x17626c4981b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd7da8248)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1a626c4a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbed7623a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4c018)) (.fork (leaf 0x1622a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12b826)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xb4561234)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12789e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e2644b887) (leaf 0x126645274))) (.fork (.fork (leaf 0xd219431825) (leaf 0x121892)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xf85e93d0)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13a26c4988b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xd4da2342)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3c47786f)) (.fork (leaf 0x11718d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbc571238)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ce2a453887) (leaf 0x14585a))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12a8a4)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19226444885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb155b2b4)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xdf5b736c)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1aa2744a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11221404805)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12d82a)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1d239c718a7)) (.fork (leaf 0x18a23444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23a4588a9)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47d87d)) (.fork (leaf 0x13a26c4681d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdb5af24a)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11d633270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc1d7c23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x6604c)) (.fork (leaf 0x1d22a452829) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xf15db3b4)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11b886)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0xe55c3250)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e25c43817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x122894)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xfb5ef25c)) (leaf 0x1c237c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 15 2 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x400708de1b836068060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf21a42c849)) (.fork (leaf 0x1622bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd3da0246)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbb56f238)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc708c1)) (.fork (leaf 0x15e2a453827) (leaf 0x148689288))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xea5cd252)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444887) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x119802)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xde5b524c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1161f5)) (.fork (leaf 0x1aa2644a885) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10c15d) (leaf 0xc758730c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1201c02803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21d434859) (leaf 0xf55e3258)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 2 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 3 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 13 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1b23244c889)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1141fb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a468871)) (.fork (leaf 0x1a625c49883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x60040)) (.fork (leaf 0x15229c44829) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xf05d93b0)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15626c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb5d642c6)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xe35bf24e)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x112a23)) (.fork (leaf 0x16e2644b817) (leaf 0x127e48276))) (.fork (.fork (leaf 0xea19431845) (leaf 0xce595242)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13a2540e815)) (.fork (leaf 0x1131ab) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x12e82c)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 1 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1ce38c33863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xd65a5348)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xbdd742e6)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023e4788c1)) (.fork (leaf 0x10d1a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xed5d3254)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1111e9)) (.fork (leaf 0x1922a44c889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb355f2bc)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xe05b9370)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xcad8e240)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf75e73cc)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 20 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x108609264))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b124a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc3d8023c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7c078)) (.fork (leaf 0x1d22a444829) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12c828)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb85692d0)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ca2b452885) (leaf 0x143856))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xe6dc6250)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d474879)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd1d9c244)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0xfc5f13e0)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 21 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x19231c24847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x123816)) (leaf 0x3883906a0cc18a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2344280d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11c888)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xe95cb252)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23c4748e5)) (.fork (leaf 0x13222443885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x10f1b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12681c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13a2644a815) (leaf 0x139842))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc6585308)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xf4de2258)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x105603404))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x15a29446885)) (.fork (leaf 0x1e2304588ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x10f1fb)) (.fork (leaf 0x17626c4581b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xd8daa248)) (leaf 0x1d2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023c476871)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xbfd7823a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1622a453829) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xefdd8256)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19623c4688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4d622c2)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe25bd24e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13225c43817) (leaf 0x13b846))) (.fork (.fork (leaf 0xda19431845) (leaf 0xcd593242)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1a624c29813)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea3d2)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 4 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 1 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4981b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xd5da4346)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbcd722e2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023f4708c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xecdd2254)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a454869)) (.fork (leaf 0x1922a444885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb255d2b8)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb836e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf6de625a)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 20 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3105209411822042804) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xdbdb024a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13a2644a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x73)) (.fork (leaf 0x1622a444829) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc3b6)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a24446885) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xe5dc4386)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc74879)) (.fork (leaf 0x10d197) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd0d9a244)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x15229c14827)) (.fork (leaf 0x1622b45288d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0xfbdf03de)) (leaf 0x1101df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 15 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x130830))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe21b42884d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd45a1340)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x10e18d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbbd70238)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xeb5cf252)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13224444885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xb0559232)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xdedb636a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc8589310)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xf5de4258)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 3 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 0 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(prev h 13 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 19 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x11519b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12589a)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a626c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xc3)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xf0dda3b2)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a23445885) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xb6d662ca)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142854))) (.fork (.fork (leaf 0x10716f) (leaf 0xe45c124e)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1181f7)) (.fork (leaf 0x16e25c49887) (leaf 0x128649490))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xcf597242)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0xfadee25c)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 1 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1d2394718c5)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x131832))) (.fork (.fork (leaf 0x19216428849) (leaf 0x13225444885)) (.fork (leaf 0x1822c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x124898)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0f81b) (leaf 0x1e23bc74871)) (.fork (leaf 0x340580a012223044010) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x105159) (leaf 0x11d88a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xee5d5254)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11a884)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3dc778df)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xe0dba372)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xcbd90240)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xf7de83ce)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 45, 77] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 20 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12e23c44887) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1c2364688c9)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x2023f47687d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdcdb224a)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc458123c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xf3de0258)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb956b2d4)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21b434831) (leaf 0xe7dc8250)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023e474879)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd259d244)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xfa1d41e835)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x12f82e)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 9 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40868109023154940868108ff1203a2a3c5488a85150e29dc5318a5d13a6297a817d02f204a40a4816901f1ca62d1458e8b2916862cbc5968ab915962b6c5758b01162e2bec57e8af115e62ba456c8ac9156e2abc55880ab0a622692816d02d203e2bb2816d02d1ca62b72816d029205a2b32814d02520522af2812d02520462a9a812d021204a2a52810cff1204229e27f8ca711fe229ca817d02f163a2caa817d02f205240b480f8e532046408458c8b1b160e2c248138aa7157a2b3456e8aed15fe2c045798aeb15b62b2c55c8aa51ca229e45478a8709f6268a728ca711ca229ca813d02520422a4c54a8a8714f23c7c539502fa05e407c729902d2052408c8129021203a2c0c5828af115da2b745668abb157a2abc5538a93152a2a1453d801f14ba298a814d02320522aa2811ca9d1fe62a7a817d01f205e2bba80fcae11ffa2b8a817ce53205e2b7a729cad11fea2b4a817d02d205e2b3a816d02d20522afc5608aaf15522a747298a9ea05f40bc8168ac2a05f40bc80f8aaca05f40bc8118a9aa05f40bc8138a82a05f40bc8158a6ea05f391c7228a5aa05b407c8148aaaa03f408c80f8a98a047409c8118a80a04f40ac8138a6ca05739147218a58a053407c8128a96a03f408c80f8a7ea047409c8118a6aa04f390c7208a56a04b407c8108a7ca03f408c80f8a68a047390471f8a54a043407c80e8a66a03f38fc71e8a52a03b38f471d8a50a0334064702501b9c0640664db8e00a01b40346695017a01a334280ad00d199d404e8068ccca0234034665500f999240364d68cc6a017002450e800aa013002450d800aa00f002450c800aa00b001450a8006a00700145098006a003001450880069fff00244fa800a9ffb00144f380069ff700044f280029ff300044f180029fef00044f080029feb00044ef80029fe700044ed80029fe300044ec80029fdf26e44d789c89fdb26dc4d689c69fd726bc4dc89c49fd326b44db89c29fcf21940054fe590c6002a7f1c86100153f8642f800a9fbf21740054fdd9076002a7edc83900153f6641b800a9faf20d40054fd59066002a7e9c83100153f46417800a9f9f20b40054fcd9052002a7e5c82700153f26412800a9f8f208c0054fc59042002a7e1c81f00153f0640e800a9f7f206c0054fbd801620640044fbb8016205c0044fb9801620540044fb78016204c0044fb5801620440044fb38016203c0044fb18fae001a7d7c7d5000d3eb63e980069f571f440034fa98f9e001a7d3c7a7000d3e963d280069f471e8c0034fa18f42001a7cfc79f000d3e763ce80069f371e6c0034f998f32001a7cbc797000d3e563ca80069f271e440034f918f1e001a7c7c78d000d3e363c580069f17001c3c480049f13001c3c380049f0f001c3c280049f0b001c3c180049f07001c3c080049f03001c3bf80049eff1d6c0014f7d8eb2000a7bdc75700053de63aa80029eef1d4c0014f758c2a000a7b9c61300053dc630880029edf183c0014f6d8c1a000a7b5c60b00053da62ae800a9ecf156c0054f658ab2002a7b1c55700153d862aa800a9ebf154c0054f5d8aa2002a7adc54d00053d662a580029eaf15240014f558a8e000a7a9c54500053d462a180029e9f12cc0034f4d8962001a7a5c4af000d3d2625680069e8f12ac0034f458952001a7a1c4a7000d3d0625280069e7f128c0034f3d8942001a79dc49d00053ce624d80029e6f12640014f35892e000a799c003092a0002798c46b00053cbe23480029e5b119c0014f2b88ca000a794c46300053c9e23080029e4b11140014f238886000a790c44100053c7e21f80029e3b0ce40044f1b866e002278cc33500113c5e19980089e2b0cc40044f13865e0022788c32d00113c3e19580089e1b0ca40044f0b864e0022784c30300113c1e18080089e0b0bfc0044f0385fa0022780c2fb00113bfe17c80089dfb0bdc0044efb85ea002277cc2f300113bde17780089deb0bb40044ef385d60022778c2e900113bbe17380089ddb0b940044eeb85c60022774c00905c2002a773c00905be002a772c00905ba002a771c00905b6002a770c00905b2002a76fc2b500093b7615980049db70ac40024ed9855e001276bc2ad00093b5615580049da70aa40024ed1854e0012767c2a500093b3615180049d970a540024ec985260012763c29100093b1614780049d870a340024ec18516001275fc28900093af614380049d770a140024eb98506001275bc27f00093ad613e80049d6709ec0024eb184f20012757c27700093ab613a80049d5709cc0024ea9800a09c40034ea7800a09bc0034ea5800a09b40034ea3800a09ac0034ea1800a09a40034e9f800a099c0034e9d84ae000274dc25500013a6612980009d2f09440004e95849e0002749c24d00013a4609d80009d1f04e40004e8d81e20022745c0ef00113a2607680089d0f03ac0044e8581d20022741c0e700113a0607280089cff038c0044e7d81c2002273dc0df001139e606880009cef033c0004e75819a0002739c0cb000139c603880049cdf01bc0024e6d80da0012735c06b000939a603480049ccf019c0024e6580ca0012731c0630009398603080009cbf000402f80029cbb013c0004e5b809a000272cc04b0001395e02480009cab011c0004e53808a0002728c0370001393e01a80009c9b00cc0004e4b8062) (q (ReplayFast.packedGroup 6 0x26d28e0c189134d46fe44b88991fdd46f62888519138146ee0df81eca1ff160487f51b988e211ec4e051b7891246d644085fca3671da43b6838aa36326ac4cf86270dcd46be4da8801148220228d6c1430c3e079a8d5c6f7086d46a60d791a7837e07aa8d2c25d0715441e09f9106a34726a429885ed0d4d46864d389a90c5e44048cfc5db0d5946760e581bf22a6466e31789a8a33345541c8519790f2189c2fe519581ea03fc8aa5193936a1d743f18808a203269c880867ca32326ec45a898f1205463e1c79141028616f28c6c187134d462e4dd898120a541464dd898320a146262c386190b89461e4d0800f22fd461642588430b6a3fbc2fe8fe30c0d460e4c18999137a46068aa8392a2ff26844ea917d805226828bdc8b5223d45b68b68d80a2f345b46bf516ba2d637528bbd16d1b0545d68b68d84a2e745ac6eb5171934a45be28d853aa2db35ec8018d7ca2d737448048dd2a2d3269c0e18186a22f176c88b515d934e070c8ae51678386269c0e181bf039626a4317867aa25744ac6cc5165a256365a8b1d12b1b3545868958d9ca2bf37c41b38df2a2bb0ebc0c3515b937626444819159916a22dc0b85157a00e0bc28aac35b06a63fb28a9c6ab135145460c789a6a29f40041cc8280a29b17f43038fe3222d452e1cd8170a29326f4212912506b63fb28a3c51d014626a28a2c53b134944f64298857227a26c28a1c6e7135545061c989f9071d44fe4d5899d0dcd44f612e913b844e26c289cc763100144de2fe86071fc621fc7f7513590a6215c11289b0a26726f475c8ebd085141564dd899120a944c62c8811b134d44be7f9801500a144b60a2817aa257364c8028d94a25311442b285c6a24f0c5c1785125884a3c4c2145123921226ea890c3470481447e4408942a23b1fa47f5511b91661e4a7b8c9bd12ea25cc7b88f7f138144664b989bca22f174c7f750fd920e291c4814f9b93061f144845103837e06f48818f9a9fbf3c0c7f65103936a26f44bc88b5134e2344881884b1219440e3e289a29f3707040de81bf137a25e445a89a711a23e6c881890f12ea3f7c4a74f9b937a269c46890c512f222d47cd8fef121e25d47ef894e9f3726f44bc88b5134e2344486858f1f3619f431989b5137a25e43db90fca22b220c1a589b29f3726f44d38f9b1f2a19dc7eb896ea2273c4478b8390a22340f41c6510f8722283c1c6510d9f42442e79e8feaa2133e847f55107828615ac2e251058fba3faa881d0c510863fba880d0c521ff163c7f750fd9fd61f7487dc91112e543e6421884b1fdd43de0de81cf20d143d62ea85df1fdd43ce0f48a0103cd43c64da87dd100d43be3b689b4a1db236c46989a7077e26f2875c2c3100243a63b189b2a1cf0c7418f90e588b616f2871c489136543862bc85671fdd437e1cd83a11295437640189b4a1b715bc2b08feea1b30f8c49089bca1af26a448d85290d5543564d184db0976141a869c42b137943468048feca19f15ac2ee8604a19b175c2b38604a197268c01e8043134243262648502a18f10a44de50c5934e1604318867ca0871da482182971361430e4d381150319430637389aaa17f1b9c4d550bd933226d285dc229136142e64da89bb0f8a260c48488cf136a12ec2678feb0fba201a85bc9ab027e07b285ace391c9140de81b8d54a16740dc6a950b1a06e3542857d0371a9d42b681b8d4c9ca3394460650ab9ca2302a854ce511811429e7288c06a14b394460250a39ca2300a817d02f174140c68188b8ca14340c45c5509fa0622e2284ed031170d426e8188b84a04f409c5b65099a04e2daa84bd02716d142568138b66a127409c5b2502da05a2d6a848d02d16b140a68148b3ca11f40a459d5025a04a2c4a846d025162140ee81d8af6a11740ec57a501fa03e2b9a844d01f15c9394e7298ad6a10f394c56a5021a0422b1a81ad0351569421681a8ab2a047408c5515083a0462a827f8cff114ed42067f88a74a03b4074532507fa03a298a83ece3b149d41ee4dc8922a0f326e447350779372231a83ac9af0e7941ce4d78708a0e326e4322506f936e0fca836c801136941ae4d080251396009a834c6ef1355419e228845d20cb00bc4d05063875e269a830c62f0c76417e0c689a6a0bb06f40c6505b8afe16247f75059a07201e428184531341415e4dd9055916a240a829c9bb20a32344482504f935606d40f5504d9352146c48d86a6a09726bc4d089b3040a1c1a824c87d063e170c823c5850b2e3fba822c7e90f51410e4d887650ee226cc0fa8220a08322d445b8176a07f244c4a3503d86b20d847f650379a923fec6a54e5197fe3fe4600502da0522d048168e50a05340948149036a05b40a48168b16a04b40ec8128af8a05340948148afca0772bc45799039a072269426389a2a07301f44d084cd134540de58a8b1d164d4096812901f15d140968128e5315b1409681090251591408681a9021156d40d65578ab1206740cc24589a4a067017424389a0a05f40c48178b8ea0632e047ff8b82a05f40bc5b88b7ea05f409c8178b6ea04f2d847fb8b62a05f40bc814902d16ba2d7c5a38b49204e2bec58b8e51167e40ae59689f1165d394658e8b28a04f2d245a38af113d62bca816d029205a2c02814d029203e2baa814d0291ca62b6a814d02520522b2a817d021205d409681090251571) (ReplayFast.packedGroup 6 0x324c64e536b9926327a9b4d2dd19554d9e96e8caca6cb4b6c6bb5363a5b635e29b0cd9f1b494d7e6cf8da6a6bb4b646e7535ba5ae377a9acd2d51bcd4d5e96f8c1ca6ab4b746575353a5a23892818d031173d4d469538e0ca69f4a7c70a502fa05e2ee29a6c6270c520e2a9a5c5e30bae3fba9a4c0f301f63fb2876c3b121da26ea9a3c9bb0f8a24229a2c36906d63fb29a1d24503454d061d3839b12054cfe0b8914b074e240a989c9b512fa4c4a99ec07f02ed4cee1ea89baa67326d43e089a2a66f1f0c4da53358b7e3d742de5333909e4cc631685bca61f268c98787c51369498e4d29033090a498a994d03926514cbe22889a0a65b116422489c0a65723444de53298ca6040c0b853279fae3fba992d0330902486c4d0505da0ba269a991c3b307b54c860de81eca63f213c42b838aa59303dc964531d8b7a171c421931b9ec23fba98cc8f90b794c5e87f85c6a62b146c8a953138fba2012988c9bd07c226a2987c3fb13760a6c18d83d0a61b4c1c7f5530b9e86454a984cf451e92454a983c9a70c7e136c33d53058ada12042fe5303a29639fc0bb530180ea3fa290dc76524364bfe0fa89b2a5fb145428d8feaa5f7268c4d2853d0a6e3ca47a98f37138211242858f230b7d4be60e286d9134d4bde4dd832507a14bd64d38fef21fe190c33e52f38ae215ac0b852f1845608c44df52ef9da23b7c0624e939d2626fa976c1b923614bae4d08025139a00aa974c50513454b9e4c989b4a5cb174c30252e39346140c91a92e1898a49ba848c9a30a06142c3d987bd1e8a3faa816c09d1fd141fe0a28151134e234480ed0ff0cf9409e58e8b24a05f40bc818d031204e2dc45be4ff19fe2407483e8a4d149641fc52e89cf14bd409e813902d211e2cbc5969091168e27c45a452df9822189460752dda5ba26a496f89ab1946070465052dda5ba26f465186d519414b7e651923919414b76651923719414b6e6b790011ae14b666e490071b954b5e6ed92891bb14b566f0900b1bc54b4670f8e2125a24b4e48e89a8a5a338849088e1ea54f381c95389bb07423822953ce07116e382294fce0f1c224a7c905d20b13794a7e94f92a713754b3e0a28176a59b214c92e52cb9fda4554185838ca59305340b952c789723faa962d15521a54b0e87688d1218d4b0608180f9257f187c92352bd823204444df52bb99aa1be466b52b999ce33a438e871313814ade01692b3802600344df51ada35a4aca95ac56b0b794ace30f89aaa56315ac87352af8cf6269a956c61f23d94aae8028feaa55318d40ab89a6a54f383c1d88e10a54b38c471952a3875e0f5a950c1af0bb626a294fce0f21da384294ec8c5080a252a94dc1a513514a667378fe8a52f043408489bea52b08444df529382e205ec1d281491fd149fe93f89bca5232c1c2758b089df30e3c77c838aa51f0204140528d974616445d2528b8b1a2702944c31f064626ec42a89b0a50f26cc3a78a3d0e994a164e0858d0892171a941c43713414a060df81bd038226f44d3927f91a249ea93ec9bd241649ea85dc22313a242ea81ac207041a26fa811d023206949ee4ba89bca2371c0c88d527999aa1c1466b527799ce33a41058215137d49d60a2817aa4d349a493352739352053c04881a6a4e326948e980c100fe4912937c4db09d23faa936c05b00f2474a935c977137949a64d98a290ea1499e3a789b2a4cb25c44de5263a3a6498603c89a0a46b14144d15239a47248d292fd039242549762b684570b79496e1c7838b1e263be47f6525987420e6c4a452578ed2200292ac9b3048a2754125525390ae213c1c852518d721b044d48145134d438e1a3834921c617f2927c62b0c4e07b2926c67d134d492e1d383cd21f949263f58804a48f116c42985bca1cf0c6c87389b0a48b024404c8fe8a48726ec3e290ed121149064d481a11cde069291fc11502163fb2779c9b306ee45547798240a47b05140bc523b8e621cdc4e05239839e1aec4d450cb8a06432c22f89b0a46f072c0e889ab246b1b0c4d352338e221c5c8de52318f621eec7f5522f8f9a1f2c1e9522d932a48ae43b8942a45302848a38fe8a44f26d44028f95100148960878113137d488e35c86eca443268421e8a230871482e90588e3134d487e4d2805b017d48764d381570319486e3b28771243309044d94f09934200ac89d8e871e123fb290bc11d1fd9485629f89a4a427268c22d87cb0a05449e1cb81fd224d466e8cd89a6a42324541f889bca41f090c4d95209a4122744832520d921626ea905d0ed077226ea904c9a11cca39b40135207818e2692902c50b1345480e32e89a7010a47e2900cfb11fd547fe75591e6a0cf39947369067134547f675a8ed323f739947f451f9934e47cc31d8157135147de48189baa3eb0a5c4dd51f38316269a8f8c3d3137547be4d38e671cc6062a8f6c56b0bf947ae317863523d3068c4d451e79366080412051e5a066016c8cb89b2a3c70b0c4da88010eca26ca8f0c4510b79477e31386f2a3bb26f44c288d10d8225d28edc1f5048147664de81c3075e431a8ebc7b50f563faa8eac9a50a7a289429d51d3817a26928e8cfbb1f660d9c8df89bca39f269c31786cf0cf947360e181bd038a26f44d4891312e9472e4d5813d03d9472611089b0a38f26948dc89c10a723cc42ff51c59116221c7f751c39002))) (q (ReplayFast.packedGroup 6 0x40868108b22a11738bc719508194ba420281dca5f21014d3e52e934ea723297c9a752d9a5b237b29b2d3652721428e9b28db6a6ff4d946d852dba5b64dfa9c9d2db1b594e4696d8db2a6ff4dfc6d75021a0422c32812d0212049408e8109022a6a738749a952d19c364b4280ccdff2031406e6fe901aa6bb370c9ae53799b824d729b1cd6526c54dde6b19362a06f351c81b53579a8a40da859cd4321654e166a090b2a16334fc85852dd9a7a42c2857cd3b215d4e0e69c90aea15b34dc8565369a6d234829b3d3671a114da69b38d04a6ab4d546775367a6aa33aa843d08719b94d568438cd8a01b331480651799986403280bccc1202d45b665f9016a02b32f480a501199764052809ccb9202545de8bb9010a01f32d48085087a10e403a8bbd087196d4dae648936aa2eb323c9b5536d991a4db28b2cc8b26d94dbe644936ea257321c9b75387990a4e1a9c4cc83270d458e8b19388a70331fc9c45087a10e4e028b1d08719014dc66349370a2c3319c9b8537398ca4dca9bdcc6326e54dd66309374a6fb317c9ba538d98ba4e329c7cc5b27194d869b0938ea717315c9c75087a10e4e2a9b0cc59210f421c61d535f987e421e8438c22a2d7421c6134e5197fa3942855cbfb215545ce5fc90aaa1532fdc85450a597ea42a2853cbf3214d4b5e96b90a4a5bf2fbc8525087a10e4b7a96bcbf1210f421c5eb535b97b6421e8438bbca5ab2f04843d087174d4d665d59087a10e2e5284ed087173142865bd90a0a13f2de484f52a7a54e427284dcb752139421e843909aa54f421c5bb509996ae42629a8cb552131425e5a99096a12b2d4484b529fa53e4252849cb4d2129421e8439092a53f2d3c843d0871661409e8438b34a04b4094813508da11a409a843cb21210e2c2a811d087161d3fc67f89022a72b4e5481150b59c6e42d2840ca4b21014d3e5269080a03340649a7501ba0364a7a80cd01926a1406e80d92a6a6bb4d749ac52d9a5b24b529aed35d26b54b6696c92d6a6bb4d748b952d9a5b245aa9aecdc726b94b666e292d8a6c74d8c9af5365a6ca4d8296dd2db26f94dfe9bf937aa6c74d8c8b05365a6ca458a96dd2db22554dfe9bf9164a6c74d8c6c85365a6ca363a96dd2db1b194dfe9bf8d8aa6c74d8c8ba5365a6ca45da96dd2db22d94dfe9bf9178a6c735b49b153659ad64d9296dcd6925b54dfe6b3937ea01f32cc807536ba6d64d529b6d36d26cd4dbe9b79368a70f4e1c9c15389a7124b729c0d38118fa4e129c5cc55271539467289356a15742ac9bb50a9a1524de2853d0a7272142968529392a5bf4b7c5f690a2a1372dcc84d50939696424a810d0212075421e843908aa043408480f5087a10e4222810d0211ca5421e8438ac5210a2a248415081a10241f453052d3a4224b4aa2dd3371361516671a8e372169515e37993eca09321b48244ef386f63bca865d0cb134546162d79184a51f400494752638912498a990c1ab2641449e8039126a4974a24925511ba002446a8f6c14323d9515637389aa9f373e6c4dd5453a0661232822d003208951469448858a89f0f444dd52efa5de26928d4d1a9135545fe8bf9064a24b44944de544d9ffa01caa25cffb04b15126805833aa88f069c4d45445834226a2a21c4251379510635789a8a87f1bb44d54ff99ff2185aa1ec6f1135550ee37589aaa8731ba44d54ff79fee153aa1bc6a5135150d635389a8a8671aa44d45431848e26caa17c3d1137550b64b789bca85725b44de54298a7a2692a13c02b1341509601389a0a84719dc4d35421920a26eaa0fc6ad1351507633a89a6a83719fc4d354198cfa269aa0bc679134d505629c89a4a82720244da5411900a26d2a07c80b1369503640389b4a81740143ec54098e9a26caa03d00b10cd50167ff855ea8073ff425a5401a01220f29ffd0030f514ff639689b0a7f73fdc06953f9884e26f29fbc19f13514fd621689bca7e71d444d953f1a00e20aa83cd0ed20f14fbe0f489aaa7db07b44d553eb87b226ea9f4c3d7137543f687e89baa7cf241c4dd53e583ce26aa9f1c1eb13554f8629d89a4a7bf14dc4d253dd887a26829edc43b13414f6606089a4a7af140c4d153d58a12268a9e9c0c313494f4606289a4a79f09144d953cda0020a029e5c24b13654f2612489b2a78f02fc4d253c5900226d29e1c50713454f0601689a0a77f00944d04ff59fea127a9dec72b13614eee39789b0a73f1ca44d84fe59fca4e7a9dcc53d13494ede0a58641134d4ed64d48f611ec61ab29d9c45513454ec63a589b2a1b3484486c89a8a75f21344228feea75b40043c953ab837a070c9d4c9a9122626f29d3cecd1daa49529d2c9bb137a0ebc869837907ad4e8e0de81c3135240fc4de53a193760ebc99d539f9fae4c6a905d0ff0b8943b6876920aa73b4024182539b916e263c4a153999326250a9cbd033090a09027f8cff115194e567f88a8aa5bf4b7c6095393a5be30529c8d2df182d4e3e6358c6ea71b31ac638538b98d631b29c4cc93192d4e1e6498c98a70b324c64a52dda5ba329a9c1d2dd19514e0696e8ca4a5b74b6c6ba537fa5b635ca9becd9f1b454dee6cf8da0a5b34b646e652d7a5ae377296ad2d51bc94a9e9538e0aa53f4a7c70952d1a5a2388a9bcd2df18314dde96f8c1aa6eb31ac639537398d631d29b8cc6b18ed4dbe6498c9aa6db) (q (ReplayFast.packedGroup 6 0x55fe2fa9434aafb210ca10557ba22e18f4a0f5579a5fa50caabbd105223155d64dd920d2ae7171446b90daaae348a48f4556f934240cc8ed556d90da21f47f7556ba1fe235ca0c52f9a5f226f2ab4cd1d0466346aab3d435280a160c8de54918dbe524483c5565897a134c7f5555f937a1454aaf92fcaac7557c7f551099f5a4422ab0c6f72761557e88288cf223155764da87630f7e4f12aadc9b52a2a1eb47f5555992262522aabc7ad0f6e4bf2aaac14b028a50d2aa9c14b028a454a9a2cdf3268a37c2aa8d3ab1291553e4de954d837e26a2aa5c9b50f7e495aaa4c35d06aa3fb2aa3c9b513761eb4a108f9f281955164a8940caa874bf44d48feb028a145c8f45541828a4102a9fc51f0a2e3faaa9ec5c5144216faa99c50f2a6554ee8538c28aa73508c7a49418aa6f26f43f5889524d554d666a81f719ad54ce28989c0aa6340e49ef552d9e8654b2a97cfad1fd54a2e2c3928aaa5b3cf4957552ba512527c98f521d8b0e16348de5061a0c248744d45529934a49149e95527934e49bc7f5863f2835549635c92511352073c82f51dda2aa40f48ee552383e6455aa90c13f03dd39e682e91f31c9e39e44df551f8bce17947f7551d937617f48a6884b2a373f1c8fb551983e24f32a8bd1e329b31f144da50bba17626c299ac5bd266a5362a8ac9b5220a5032a89c9a50902544626093deaa1f26d43b093c4aa1b26d4882940caa1711749eb4ebba2763aec8e45509937a48dca215507936a1d8c836550597aa4d2c5e95503936209748e44ecb8972132c88289b49cc7269c1f48145247a05ec1d183a5247e454482f8e631d963fa2a80c0f908a22682a7fc62929fb079485f54fb936a1d9483654f989ae13847f554f79be640f46f854f59a3a346ca6e8733138153ce5d2811717454a561049294a20b1f9488254f1a78653be04480851fd153b64da876121ba3dfc4575217a262485a8dfcfff237d53ae77f8feca9d34f7c99485fca96f181497294b6a9cf26ec45d884b23ed53964dd884328423f6c2e254e388fe1d9c7fa54e188ea43d4301532fa07201e499793d6a9bf2cbc04d8b2ca9bb347439c8d1aa9b733a41098ce69e0f47cc7839150a3b7476c4d954d99f9a4712a6bc5690af64712884cf45221153567b19422a9a7234495754d193524edca0f54cfa4de236495754cd90de176c30054c58dee5312a65d2630bf953268fb9421116623647f554c7908617147ed93e6a98b40e403c9282a58f132c96354c38dea4fc2a60c30706223fb2a5fc85121c952ae4358feea1074ebc87251b5890a46d28d5d1ab13414b5e7f786370ba6507a8b5d1f71fa2448a729c881129d407e92389b0a357114c8d552a79d9645427f8d3591fe2425484f8b9b254e426c5e1935b214e407c8508b9d17622f248189099176e2f2c7288be522e6394c8b58be1214a30cc61792d718923114620917526e64dd49c6917922ca44ac9c4908322da40448098ce319c2337c67c8cf519e2344c6878d0b26ae34b469494aaa97b080c8ab54bb8f7a3faaa5cc1fd22ad4af68e29264a52f4a5c95e8feca96f176c7f74e559caa003c4df54b59d623fa2a59c4d91fd552c668e87351a3552b667d8cf728ba52b2a57cfef1ffe3fb2a56cd131a1e34ac69394aba70a4b746b08d5f28be4dfc6de9378a6231acc3609310a9530f741f394a7937a1ae44d454a59e023fb2a51c03d13414ece01f93b31341528614d87c71375527e8d9949d84c226c2a4dc9a308b648d2a4cc47d138142b68568d5aa92f341c69254959a0e347a9c5ccdb19d9421e8438cf2a01f336c6795163a2c6403a9c0d381201d4e3661e938ca6bf4d7c9c55021987a4e2a96fd2df18494b5e96b8c2aa5ab4b545ec509d977e2f629adcbbf17bd4d9e5cb8ba8a1372e5c5d7529fa53e426a849d09321354da69b4936726ab4d54843d08722ef45dc8b1d16326c34d849afd35f22d745ac96bd2d726b64b5696a9359a6b24274953d29f254d518e3e289b4a53f409c94f5321a64226aa7f8cff128c54e569ca9020a11b4e548465025a72a4092a49d39528c54da69ca9368a6cf4e549b35355a72a4d52843d395210d45de9ca9176a2c74e548b15361a72a4d829afd39526bd45ae9ca916aa5af4e5496b535ba72a4d6a96ad39525a94d669ca9358a13b4e5484e52a7a72a4a9a94fd395253d408e9ca9022a04f4e5481354918dc223baa47c6e10ef952363fd870ea9171fec297548991361deaa43c89b0e19521644d85eaa90723ac42d548191d61c2aa3fc929124d51f649488c8a8f724a439f54799252191aa3bc9290a5951d64948490a8e7074c165547185ae0b22a37c37104c951b61b8836ea8d70dc4083546987820a7aa33c92511d15196492859aa053249427b5025a04a40a2a31d025166d42368469462a047408c5995021a0422ccaa31d0211671409e8109026a6a74d4c7165461a6a638aa80ccdf92031428e6fb9018a6bb4d746f75379a6f237ba9b1d36321454dde9bb90a2a8bf4d8c6da50379a6240da9abcd3126ad51766979356a0fb33fc68b508399fa345a9b5ccff1a3140368068ce4a2f345e46725371a6e24daa8b0d16126d545d69b89174a10b45848ba4e53986e3132844cc3518994d4661a8c4e9ca32fa4728502fa05e2f4284cd02f179d423e8479098a05340a49a8501fa11e4d42811d0231645) (ReplayFast.packedGroup 6 0x22dc0a1888510fa22044d996892d8a269c87f95732512210c42990f921b626c47ff91290b8e09744d0845d0726016c0fa913b28625a547808f151dea3fb2ab9d57312195b164d9968925a604fc45b8143027a05040da93ab2d8a4a24421885321f2436c4d88fff04ba0e4c72d839d03e60ea477a912321da563c81996950b8e19c4823918d24325b1e15c96bda9de48d2ac7d14d2b1e181a72dd3ab25a622dc0da95cf22aa26f448989a9028a4a6c8f48f171cb6023404c8fed137e3bfc7818e7903222344b5e839f22455b1645b813f028606d48fb890d078e0e74b5796a70b8a54f4b5cd2612d615a9e33893dbab5e417ab57c1632d5d5b064d188b72d820d2cb44894907360e8c9a0916b2512214c4d8825d07264f6c4d396a71ffe55b29edc9a32d825a24b4588b712924d04944834b10a626c412e83930736448c876951b22d60e8c1618143027a05049ed96b92d124d0442989b104ba22dc1cd912321da546c8b583a305860d2c0da96c3265e5602b61c6072d7e3f8caa48fff21f14f6e42989b1251221bc51790f921b63ffcae796be9ecb268422891291eca4f6ab60c88113655afe0da914d0c0e26a49a581bd028a4a6ca2393e3012a1bcc9888e78ad7b020c0438fe8ad775a9c1c956b98ada2684b5bc05b23b55ad613093c4ab9f096cae756b382924542ad8c14513523eec2e9914d2aaa40cc29995d327a656c4ae356b18ae215ac0bd56af873a059c0b096ada5a644b40bd89a9122658d2b55c13113515aa678c9254ad4f40f48aa91dd24fe4be482756a58d661bcaac0d03323a6476cac056a39ec2181a962d2c513795a869ee92831e8e3e3c882569fa13a4b7ab4ed03909924cfab4dc07902e15a664d98fe92b8e08bc9e7569588b626c42289694ad2f39a48f95695934201e4b49c45d08a25a464d081f5277d5a3e82385c4ad1b269c97c941b284618f4468954ead1706d49f2861f0de64be40f756898f8a26d2b43c41923e15a161c78a0907215a0ea4f838aad031f243e0942f2cff0c6c4d8567d91662432b3dc89d24c93d3ea198f4d283d3d2e7a58f4f22a5548e0809522acf34f5cb209234acef3ffc8aa5675a76e18bc0bd56739352445ca0f567190fa45342b4956cacdf4d24b36ceff20bd59ae12e89b12bba211486d566990fa21b4b3095e0accf15c42b58170accb052c3278176acc70b0c4d95661a5f221b4993565f92c25032b2ec25d263d4be691b92f8aa373efca8d565b93621efc4da5659a1fe18f4a0c565783ee26c2b29d2892ca559561da905eaca74c7ca4fc9b5293e4f12b28c0f72c9f051c0ba564d8bfe28c4300564b9376235ca1056498c0a18042b89033277d503e4da875f0fd6503ab23c5ef222e17642e685c30b262702b22c4810aee17f2b21cf9f22cd57be18c95eeac833cf47c9950cab070e341c783072b0558fe4da9411147e5032b1bc9bd073a4554b1b563d829a58e2b1dc9bd075e434c9d2839d2c6a4554b1cc0f702f55776aee85c4ac6f434c1e18392ac6b26f41d78147258958ce43e886d20b646e42c185932ad958c6869837923e158be9ef8f3f27c158b64d2848123aa4f7c7d69564ac574c144d25629934a120426893deac4f3c2ca7556259e522702b11c1ff23915886186961f875647c2b0ec8f52831585e4259616a34b0c6c8d2561b9be646fc6f8545f99f6344c695938526ae3584a2f94ad26f2337c6de901326fe4e246af938f25ba31046938c291a1e429c67a8bdd19d2339c38d9504a64f4eac0de9326abbf15acaef56199ab243bc6ab51bfa37e40f2b0bc8d1116224328e7d1cf2a9957f6afe89b4ac2b33a45038ce6ac2733541028cd6ac2326acb07c1c327c558360de93e2ac172cbc28e8b2caa774e245ee953b271d58265d295af174554eea9d8c40ac0f1fac93556059b5236acb01c2d1059e3fa2993d327276a47347ed8feeac0313bca0e55ff9a3a283468d55fd8fde5042afdd105282142064de8fef238a237c93d534fa69e10c484055f981f205c2afbc9b3090a5582afac88724f957ce66a86ff19ad57c668e8d1b046e08b44df55ef861e3fb296bd2d7135157b61db91f2abd721044248feeabd32e948238ba2abcf33a41078ce6abcb26ac0a193e4abc719544a155e1a1fe269aaefd20b21fe577651685c6abb74eac4a455d9a76a3fbaa8cc39f2a313b4eac485fd236e481c7699262abaf43449a555d59e2e3fb2ae9d1d313e20322ae8d3ad1fd5573eaa48392a7a7481c4ee93d29da73b4c94c55cd8b8e16f442490feab97171c51985c0ab93053c0bb55c785720afc7f455c59232243caa755c3a7560714aa95327a76a4c9aae0c5750ac63fbaadfcd1d046a346aadec959281956ee36688d1283156e68028fe8aacf3d847b29566ab6f160c2c98feeab6b1a5c32c55a58a3e5692ab0c9b30ec65582ad9c913121e41fc4d455b18a4614a4ad155afa08e402c90b55ad9dba4f22ad5c9ab027e4fb2ad4d34b2889569eac4805b0aee2682ad2d2290a2e568e8018feaab4340249a4559f81fa03e4ac085fcab3b220444289b304be4502acdc8d72419566619091a4ab2f1bf49d6559580ae01644df55939226252aac8cda90fe236aaac7d34b1352051494d558d9e1e4f22ac5c9a107120e0c8ed5589a06617f2ac3d0db0b8956169d5894aab070cfc7f6557faafe4f82ac0c4811341)))) (q (q (ReplayFast.packedGroup 6 0x4e4a96ad5f32cc24b529afd6612be64d7a8b1d5f32cc2458ab9fd66117355cf6b308b9ca06340c45db573ba2064f8ab9cc0410b793a0674093c0a64f4be487f9327134d5cde94492f927c607bc371812b0b795cd614d945aa27344e44da5733a76e051492889a711a249bc9575731916e0e844dd572fa78a489ca0887b72a5d5cb691b89bd0d821ae44d390f713515cae78994eaae5340e403c9428ae4f269c1da8f0320bd5c961a4972382861812b90d1051fd6247c88c571f89da47cab8ec9a525fa50a2b8dc7c113695c664da876328255c5e2ec85cd13815c5602d82c323a55c4e81984852cc7598c8e9571193461f14267950cae1f4a244559682ae1b43b446890d2ae1719b44d35709a7ae3cf49f681c32a1a26f2b83d2f927d95c163349234a7bb26843ee87e5258e4f74941850d0e063d1c882570387be0aec2054fdf9e2e3f7ab80c39b02f15bfe8aa9684adfb21fc9f856f993461304b7c56fb935250cc51a9434adf311449eb56f78df64fc2b7ac35b06160e42b79d26f1fd623648b356f1874652e2b77d41324ce3e847d48feaaddb3e847ac8feb0fb62702a5cc313297143264d1845121915bae3319234a9a326ac9f6817b25f25342b74d383215e5b9eaff9494adcb39f47f656e3868e04fcb70c31d071543a616190e913695afe4dd92f705325afab6fc91b128d423e0d5923ca05750a4817d10928194ede0a893b7135142668189099177640bc5d189f717494096af9902516922d1c815908eabff34ccaff8d34adbb361cb6e89b11b1252844da56dd9b0e4cdc6c456b39bd644546f45031a06259865c88571172557ce4d18a8708ba2a12817cbb5205d423ea49908eaa6b54d4af989b0ad8f26cc2b6856113424ebcb6c89b0aa47548c1ce96ccabcb187caf255bd88b64f5a938c45124e15a8e436956d21b65a8a938c56d0b795a2635c86f2a39b23449a3568b90ee5a2aabad0ff2ae9578650593e8adaf287c9e156c1960e53bc584568bad1606d409f814313465b0488a886d10fa5b5c44089352bc2269c87f92611366396c94495dd0b8e548c4d88451137609744d090f90726016c8e655e1936606d4969813f028649849d593e32bc24a24b4489bb274a4fa4a9183b712263f544d48fef2b1e05147b1903323d2024492295c7267a49c429a8658ad134a244d992d3248e5a2442190f91362563c7ff825d20660e4c8e685a921fe411cade90ed22460edcb63932f2b0156f64d9825d25a6417c8c68145029226a448989bd218e455476281f32b8e48628e6cfff136226cc2e3912908ba5a544d0810103ea4732af0c9b30b8a16f4228845b134226c403c805b2d2604044da86f32bc226ec9d296812b795786b4491f7121a43b4b5389532c695b5e0da968b2d82445443e886d134604fc0a196d713764984af089a721fe2204a9155e1abc25b5cb6089bb2d16050c0da813f24c2268c873942f27d23af488a887d10da22044d995230b523f5487f90472cc23fbc7b086072d665a044da56b3a0665b1cb59853527ad5ace0da932f23a55b1e15f95c72d8e5acaa91c9b321ce5b34aee85c713621144a9189a0abc306d4b45813f2d82498443e886d02861714af096c1222a5a2c0a196d7137606d409f92611346439c2de845b136211444d096d127d20ed444089b300b607d412e969528620e4c07b96b8adb726cc16196d984ba5adab6bd1152dad3a6e1c991cda8625aee89d96d39e2a5292b6bd6d71f8e5b4c4d381b52d1604fcb60926102865aec47d85c510da43fab5dd6d71f8e5b4c4d3968b028604fc4d181b52d82498492389b1110226ccb44825d29ca21b4ab690ff1ffe44a472d89a12512548cb5d56d7ad16050c09f89a32d8225244409463069206d49309247136226cc12e96d6ada75a2c0a1813f134606d4b609261248e26c4b6990e7110226cc1a5968904ba0e4cb6b8949116a23ec47a85bd08a2268403c95232ca24732b6bc1b5136621f44369261248e26c416196b71342114498e96d70c0d5adeb5b89b2ab6303dc0be56c38202449ab5fc2971fd15b4eb458143027e268c0da96c124c2491c4d896d306965a2412e951b29ca21b47f78fff2d7e22d445996c3251223c41c991cd03e6548c4d0845122524c7487f90472cd2181c9cb82bf2d8e454499781492b6147360da9155207a26f48e6927b27c649449978176ad87546c43694e51fde06d4a108e5b0b7a43b487f90472cd2114482f89a1029201e4ad856bf93465a2c09f81b52d824984b6996892a360d2c436814329ca491c4d8825d027a05044a491f722460b0c94490ed07265b5c30396bf2d864c7474d81f308ba44f2b6bc881036a4cbcac052618ada498497956d599aa07fc66b56d3910226cab68c1fd2d9f04048ab56c193465a2c09f8143036a5b044dd839b07420e744a4888510da21f444089b32ae6269c87f8e5b2d9a4a242b8856d0ac2436c4d093af201201e402d89b12d6209740fa8393284a50c474696b99e2a3fb2ab9c39d027e050c0da93ab2ae65abc9ed96cd0ada5ae2b66c9b321ce57742e389b108ba114412e89a10726016c0fa94312d2a5b2e89d8f1501ee52929edd0ff27b55b264d8845d08a2540c0fa89a09cb717142df953d0ae25b12ab9d2d3073e06d49d583b7075e5abc4de891326874d0c4d456c59342016cb4a56c1ad823f844d1968b027e) (q (ReplayFast.packedGroup 6 0x50c4dd89a9296e445c8a6886d069655b482d93b525a6244cab993a4a76b3c8c9da94351eae589296bd2f9275606f496b919f13515e564d181b52ebe116cbbf89b526721dac3af93d7246a133c25d864d2f2a5c244d35795936a138c26f926f2f0a06fc4de897d2a195c2691a89b52e125e4e0e1897d13795c1eb83898f13695e462b59776ae0f268c45a88530f9624340da975f08b626d43b19779136615acbbb97072efe43249eb9235265e268426784bb2f22440c7d38feb134e26a448d9737129243a490f5791836a5c2491a578f863a50babc6cdfb22be428abc5c84d11824fc2bc4cce90e32339abc3c9a70c5e506abc2c9a92e2e246ca0f96fb0d9214944e04f3b9e6e3cec2fe5783922e43fabc0d3ab2efd3db62de8605109a21147f3931a9ed73dac7b68604aeff4fb44f993eeaefb251c4a195c511824c9abbdd28923655de64d184c327ad5dde0a1813f0b795dd62ed93aeaee713749555771837a07babb7d0330bf95cde4d4862f21ad5d7ebaf899713693946b8b964caedb054c7f454eb86860cf4a75569d8a2a146c9185769a1fe1702bafc61f2ebd5ab6b98839b12855d7ebaf86f2aec30d1c4d9575faebe268c22d92f90dc65d84b56976913765d8c42987cb2d3a3e4c91a94211e7a3e9c7f5976d0cae3e4c81c81b503565dac4d289a9126a130497e89a12afe4b049db8174aedb40e4bb381ef2eda4562bb5c1ab2dbe26a2bb4d6ad2ec25d7c4d190ef08b65da491a976b1ca25cdabb6c1270b795cde37192f908b65cdcbb689a70d66198c4d481ab2ece07bc09f85c6ae6f40e437192510d7226a40d597672e6e5d7475e89a52d16562490391d31d564912bb6d0390dc626f41d79737036a06dc0f081ab2eda26944d484c3098205d44d0857101ee439cbb75737a5f2116cbb381ef2e6e04fc92393e8aedb05144d48147137a4be40da81b703c22694bb7830706223fb4bb69634aedf0e2cba588851366251c24486892c995daebb089a32ebe5ab4bb4903925f243bcbb581b503c206ac4d289a90986130435986b91342269c4de9651075e0f6c728830706224b147f6976d9e1a496abb5c9a308b640e437192f92ece07bcb9b976b07b6214c92390ed024e4564486576bae6e50babb3d0392ecd5da651f89b4aecf15c43298170ad5b5d8497c89a308b65cc4bb1839f2d5a06d40d5815f134a26a426284b70d661ae44d389bd075e47cc95592352462246c92c52ab89da4aaca7756ad93465cc4b569762aecb1acc4d457639376214c3e591f6ad5b0e6cb9897610dc65d7c4da894325f207bc1ce903913465a2c4d284c324b23f8409f92f91346116c3e0875f246a3d5cb56884521b65774b1996a2ad5b16fc2de86630ae25ab44d357619346116c9eb8a3f13695d7eba38a3f13695d7681c84c302ed5d6eafc89a0aeb3269c774814720be44c491f85bea53b1acc35c925d934e3b9e1d789bcae8f5d1ca8389b2ae8f3944ba35749934e26ec1d7974d27d25d461ce9154ae8f268c22d93d7246a5d1c4dd81e303ca43bc30f86f32ea20e2c944831d21ce16fcbaa866324a25d244de5751934607940f197471376116c9eb90ef0c3e1bcc91a81dd222a0cfcba88ee7134e5d2492e89bc9dcf3b9c7ff90390cc61acc4d4814d2eaa18142e385c926924ebc0bd817d1fce4a72ba8c33f13765d5cac18fed22aa3bfc4de86c12ea15d5e1a283110715497681c814724ba44541a3861f0de61ae44d497550c0a04c494d92111296437c32b8176aeab40e42b897538ca605ea92ed03907164a2418e861f24ba1bcc87389a10d72194cb1e89a8aea3269c4dd9115067e0dcc7f693e92e4e5abc86f5749934e43bc4d1845b27ae40e4ba389bb03c607940ee83af2e925d34ba5830706223fb48aa974f867e0e3aba6c9a7028e05ec73d905eae970e341c5834522a95d264d1845b27ae5d1c4dd81e50cae194c4da861f21ce46cc88a834712855d1e4d192130f96116c91a89b50ebe1dac42981e50c3e5d1c32990550b921bcc8738f231ee65d22ba3c9a324261f2c22d9235136a40e4b4e875f0ed61f2c42981e303ca116c37997470ae2491c2e481291e463dccba4d1b3110a5d12ba3d15902e252b48d9888512855d0688a838aadc74b24962569d9346484c0db87cb10a65a7492396e32e815d167ab85fd0c0a3cac4e056e3936a541c728906d13661db4b7157419346116c3e5923510a6484c0db9741134e5a742e48f23248e4d0481c91f72842195c7ed92cf2bf226a44d0951d0de611e42378f571ee627044da875f20d95d064d19213036e1f2c429969d2e815d0e3369420ae83268c42987cb08b648d42e486630de55a769a093290ae25a744d050a1adf22682728c9b50ed241b27f8c9a30f965be2af9ce831fbd55968b889a52aca4f7ab97c9b527c258bcb9754ada5120f348fb56dda46e070ca1f56b3ad665b74a56545fadba5acca2f5661acc25b74af996b31fe14d96b6e9364a5b75b7496d5369abe659849b45355acc257cc9aa5177acc257cc8bb5361acc257cc9b05359acc257cc9ac5099a13239429cad5f327294236af9908ca04757cc8115027abe6409a84dd66121354a7eaf9929ea04b40948505493abe6524a9bbd6dd26ed421eb3095f3210d4d8eb6e9362a6bb5acc9ae5367acc24d9a9bcd6b326f14b66b5992d8a6ff5b749bf5393adba) (ReplayFast.packedGroup 6 0xd941b18e8b13465b24b66845108ba0a6414b89a5134203dcbea917f2d260064819918727be3fa48a281c9059a027c26193fb03be05eabeac9b303ea40e403b93df1fd240cc8ed96619d9e50c2745c9b3136246940a1825d2dc2171c74596c913453a2e4d991a502860974b7085c71dca5cd44d184eb2d9a1144a0b9423134a268451a80f713524f0c0d59039098605ea7e9c87710da221444089b32f8654d443e915d21fe59ac47f8e19251242d449f8e272bd2584c69a83af038647c49f497351d5e0e748aa8fff028e55b49d781911fa626c468189ed19d209748d28b091aae5b840a189b51b72268c58e8bbb17d62dc44cb897d19624a94a30978d2fa6171cb66845108ba26945a389a101ee4f0c81c84c302f645fc61c81ab0032007474589a918f258149c88bd32c165982be9c5af246959ae94483910726050c09f966aa2bb23fc94489a722ba0ebc0e191f127d2417c7578ebf073a05247f497cf12fa26d2a9ad53513455f46188839d27d15f3e0a389bd075e58d476b9148af9317d4b7d57b7840a2682ba8d40121b55bd63af9412af8f17cc2f785c4af9b2f542ee8bd2a34f06ac8d357ad9ac24d8c9bf97acaf7b5ef4674553590ee2204436887d110a5f0c49895352f9a5f1c518856d0bf617cc86d90092dea26d44c7897d137a0ebc0e197510b7e04fc18e839127d20e74bd95751936626d44be89bd03860ebc4c785710b62117422d8e5b1362097418d975107264fa49ef8353073a40e47f68e8722fd5bd682d90470b3a164c7ee96f5038626f44be89b4adeb5bd4ba889b512fa1f044de93bd27fa0ebc8ae875f0ed6417cbd093d7246a0514aaa8f911ea213b44d489c10a4a3faaba8c9b304ba0c6c1c9975113695bd64d989b104ba0c6c1c989b52ea3263c4be89bd075e417c9f481472ea15f1ebe69535110221b443e88852f8626ccbe390472dea168c228845b21ce26844d896c904ba0a6414b89b512fa26f41d781c322ba417c7358fe9274e476476d8ed124a95bd6b7a887d10da5f1c82397cd2a6a21dc44088852f8626ccbbb85bd234a1b942fc89b1136a25f43e089bd03864574bbf89a5228a4f5c91a84c509da4c84bdb56f590fa21b4be390472f9a54d4be1831d136a263c4cb897d137a0ebc0e1979f27d2057c82f57c7aa6a21dc44088852f8626ccbe3813f2dc246944da825f1362265c4be87c108b626f42e481c30bf25dfc4d2914527ae48d4a0984c522115f36a9a8877110221b443e88852f8626cc87f97cd2f8e04fcb7a91a5136a26c44cb897d0f82116c4de977903865dfc4d257c78b8a17040a1845b234a26c2be6c877110a22044d997c310da21f487f95350ad628c42b685fb21b62684b7a85bf1cb6117422d89a513625f3412e831b03ea0e4c89d91d12f8e58bc9ef94d1898a3faab7ac13f2de95f3680289b104ba0c6c0fa96e10b7e396c22e96c91d760a647f4814900ee45c4bd596b0aa6b21dc440886d10fa2214be189b3134e43fca9a8143027e441c72d92710b8a16fc4d289a10ae217ec86d845d08b626c412e831b03ea0e4c89d96c91d76474414c91452c5e4f7c81c84c52f8e4bf47f589a9200a06ac7f4814f02f55f1e4728721280154d643b8885110226ccbe1886d10fa269c87f8931234a26c422d95352f7e5bd643b8885110226ccbe191a51362116c436887d21fe24c418e96e1072226d412f899712fa1f044de83532dea4d24be385c90ada17ec2f989a12f9a5344be489a4a9a306d4bbf8079037e5342be6d1452df65f2e0df977eaf8f21dc44297c3110226cc4da897d137a5bd418e839106a64d248d289b10f82265cb70825f08b624c42fc85ef2f8e26948a297c9a5c63eb4a0957c7836a5dfc0df932f29a154d68d289b108b615ac2e485c10dca5b844da825f12fa1f04bbc89bd134a5dfca9a9412af8b46bc4de57c39376263c4da5187a06601549ef89bf207200ec8c357c19fb6436abdfc5bf14621702abdd57b1fdd5ef638d8ce6acdf1eb43db8feaaa8b55144a44fdf81e603ec78b8fdf2cdd5eee3df89b4af67269c1a997b2af7306acbb857b7a5fa26a2bdac0f92d355ece8aa923f028e417aa9ac9a3037e26a497c89a7233a5e1c9eb84cf2211584eb09953513415ec603b8fe8af5f4d8c9b297ad9b7a4de2bd5c1ab13515ea64de89132aed5e9e46b890caf4b0b0c2055469a8d2036abd1c1ad2ee15e869eb8f3d24695e7e0e195aaaf3b3b2c9eb579b97aa2f4cbccc5dd026e26a2bcbc9a911b2235c97e91172df55b8609f96e0ae133d1479f93d4a33f3c4c94d50e9934e506c51b9416a55743fcaee5573937a070c9d255eda9de57b2adbc9a90b86416cb238607286a3ca4adb89c09eab3d547ad9552a76b0c1c96bc3b527d15c1e3b19760af2b5e544d1845b2f221c9c9eb97951346116cbc88727108a04fc2b581432bba5c1c2c385810b1a55b479d91ed2e463cac4da89a30ebe270426f92e8ae0f268c26489a10c9a195c25d84cf098640e4bca845b2f221c9c422884d10a204fc2b581432bba5c1c4dd90e7036a43bc4d392d7246a26d43b1876b0ebe26cc02d93b5028a55cc955886d128a43a41cd8347243e479ca2793e91d7a4912955c9b300b6269c42693af208e3d848a8972325560d2c15f91e6aae726cc09f81432bba26ec22d92d31eda21b41a589312ae654349d253b59366))) (q (ReplayFast.packedGroup 6 0xaf489058178c5204fc85f5815983e4edc610510bafb2442ca0d5813875e434a9e8d3d1134960468999244b01f43b41e49122b01b22dc45a97e29dcb3b9418a974aa2830d4c8a0580b81f603cc8aa92cb22830cfc8a054c580f25312c04cd012c2a4e2ab0ccd2921665fdcb0c5807934e49bca0b5805a7fa28f49de56979cde5a5ac01c9a90d121812a62c9a108a65312c00d0330bf95ffe19f83451fd95ff687f97beac335e34b0c8d5f2f59531603c89a1090a5312a6ac9a711a25354a69530b9e7e4c2a816c09320595fee91f812caff342ccbd68d5f2fef4b7485895ff1a455fd6a7294b6afe7210c86d57f181f203f48da89a0afdf03e408185c4afdb3d747b08604afd7269c35997e9a4de506a9e8d3d113de474a868c13121a15f9e24289a0afcb49bca1157e382f227a40ba57e19ec63fbaa69d4d3134d5f7e4d48913283d3f4e4888feaa4db49b44d25045934203e402d803d03ea01e49df573593765cd4a17578faf1e26eab8fce691fd15f66a0c8fa728355f4e9969234ad9b268c26293c31e3e4f5abead03300b617f42bd89a0aeb326948e9920705824912917d00b1fd93af6a178ebd27d15d1ebe1968aa08f116c7b6cf6d2bb9461e8768185282d3fc64d189b50f8241b2966c3a1116a4fa28c7c9a7137a070c8c789a3259a3fc430f977f2a253fc643b8885134e26f40e183af10da21f444089b32f86463c7f897d1230e268c228856d208d4b3643b8143110a269c4de81c3075e21b443e888113665f0c8c78ff12fa2461c4d184510ada411ab5ed1491dae4b12be7c9bd075e05240a397cf1fd23ae48a45047934e26f41d797d11346070c87385c723e24fa482393db2e6a0e7c8b497cf2d793fc64d184510ada269c1d781c31fe2050c09f977721ce4c742e392cd21f2181c82389b11ffe120482f916904ba3a2c4d2814922aa0e740f983db272e3afcae34ff1934646944d887cb1fe22694b45977f2e8e41b28c7c9a310ee22144d389bd038622044d989a12a6a461c1d797c310fa21b48c7922f07260e2c8aa81431ffe051c07b93db20be47cc7439759136207d4bea90f927d247c41cf97351d7e5b342fd85af2fa65f64b8f56cda7d20e7cb6657d5934226cc4d881f50716050cbdf8e5b00825b248bf8ebb05325f52baccfff08b64ebcbac522f934e26f40e19535230e0ebc12e89b108b648bc7ff8147275e4f6cbdf522f934e26f41d7825d136248bc12f81c32a6a461c962915525a60e440a1904524b24fa2822c9b108b6214c92397bf277a3f7486d518f90ee22144d389bd038622044d99535230e0ebcbe1887d10da4a2418d83071362116cbdf904727b645a40a481472f9e0514b1a914922aa3fb44d48ec51e323fa480089b50f82463c12f93c4a31f3b1444089b3110a21b443b918f24aa17ec86d95c7228a3f6c7ee89a525fa13b48224e8b84ba0c6c1c95363a8ba34ac9c28d611a4e4b746af93631a464e0c6ae936526ba36e46de56a9870a5aa47f65187934e0ebc09f831d2f660e42947c201251d5f5e5978b2d2c1648a44d44e7b9fda0c1c1d593e8a1a35414bcd90d0ad3f4e249c38c7b20425f34b4f5147965e451c59657dda03659ae6dd915da5b237d2b9fc9a12076006c9c8509fa13e5cfab0fc3072c3d54d6188839d2fb555eeabd89a8ad0f5a1c1c94ed19da23b348ec57c3af8626f44be89b4af875f0ca9a88ff251221dc440886d10fa22144d9915d208e59acbee839d073e45547ff8e7b1d0e55b49d789b104ba4694b7081432fae5b341d79187134d5b362e389b304ba47c414b89a32d9a114422e89a12faa45fabebc877110a22044d997c310da54d443e915d208e59acbee839d22aa3ffc9d789b1234a55b47e88e85073e23fc944856d0bf617cc2d789a103ea5f5c8f89735052e5f4cbec971f934626cc12e89a5228a5f549ef96b1098a07540d589a922e24bf4971971eafaf0e748aa83af078a5f5c4d357dd90ee21b4442888113665f0ca9a887d22ba411cb3588ff25124fa4a1783ad2fba15c42b5856d0ac24fec4d093af22aa26c4742825d053207d40ba97d92fa95f76be19535251221dc440886d10fa221447f93e9075e269c4d9915d208e59ac20c90ed2fba2684bed91551ffe3a149d78e8aafbb269c4d997dd027e16e48d289b51362265c42290b72efe06ac4d289a9090245328aed7c32a6a23fc9448877110221b443e88851366457487f966b1fa645541ce93e9285e1064b9a93fb2fb62684bee813f136a265cbbf96f913495f7687f97dd1346548c37281432efd5f7694488ff285e5cd4b7c89a4afb7080cb6753fb8ae215b48ab820313413f4e7e9887710da221444089b32f8654d443e915d21fe59ac47f8fff2ada4ebc7e889b104ba461c2b685fb0be616bc4d081f513465f5cb9a8299052e5f648a289a525c648d47c190050a3e13acbea93fb1fd20064a2657d79ffe4ebc4d9856d134226c40fa85af0ad615c412e928923e250bc1d6839f2fae5f662b689a10ae226ccb6381b500f2016cae396b11ce25092bebc9a3134a5f549ef93e1098a4fec0bd81ab135226d48b892fd0f5e4b8a9fdd3b7029a505c826926ea30f26cc4d891a502860974b708fd11dca4a247458e7f1d1a268c2e389b313620974b6496cd08a2117414c829713425f548bf4e8b936626c48d2814304ba5b842e381411dca) (q (ReplayFast.packedGroup 6 0x62fe1cd89bb317e26744da4e699cd247a2c65c9a7137a631491b81c328796316c6298c9937a3ba4c63c3dd258963164d3905f247e485c2e258c3891226cab8fd06513a250927f1c5fd1fc6181a97fd0332e2612244d092ff277d62d67d89440ab3726ec421959ab17f187cc5f839b137626d4c5a87c5134562d61cd86f325f262d2762ced91d8a5c7ac60d20d0cca1712c5fc61f217d53f6c1c94fcb16b15acc5a58bd8de650fcc1c81eeb177448c87694fea73b4a549ce58b9937623444c29122a997073c91b89a70db226f2a7fc9a729e247cac5ac9ff02ce0e8c4dd83a723ee448c87686f3316a1b04359931113524a6c9628fff026243e44368604b16b539c1d391230746059c37998b3137647dc42790bf13fe43b4a5689a720be62d42e3813f021648fc88994a925361ae496258b5874e47dc2dd8167224643b482f89bb10a626c48b594e7134662d4a7f94cab16f11444d08041277e07fc9d654cb93760e9c8fb884f13fe059c1d18853136252b4a7389b520da0984a959741071a0fdcbfa9715abe64a6ac5ac4511342059c8f989a7217e1bcc4ff816d074a05bcc5a94ef278612ec26784c3134a5c54b4589b329965454a0689b507f24474c0f58b5a94e563c81996931366122493182bb134962ceb538665134d5f5602d89a1206659c4bea91170c013d862e293e71fb63d82865d28921f259dc1c95287ab0615ac0bd4fafa2a6507c2948faf0bda17bc90f9286ae5b076cc1c972d20d162c60ee943eacdb57ccb3658af93461f149eb58aba22a0d0cc5589b5315b265c4a34eefb00a26c29d4c3af028a4ea2c55d8ab062a3bb4b9a834513663bbc1a180fb222a62b48198485091226844d28079277e62bcc5890cb128562c64cb89b4b15f0d144d98485134203ec24489a5315626ecbe890ed1dda401cbda97e313fa4edc4d4891312324a744de83af134e43fc92658adb15a265c4da58ad8c3e62b2865c657219562b64a186010bfa1954c5698af135206c493058af8d1241a40da9260b15b4f7c9f090390d3a05c40ba89fd135162ae4c898ab0c3e450aa98c14f1fd145eec5389a0b157268c1a289b306863bb407d9115315626448bd980d128545ee4d2917b091254c40ba58ab868626441a289b31dda03ec88a98ab135206ac0a298ad134e05c481c89b5223e1f144a388b3281a3eacc4558ab86860d144d98eed222a62ac4c886e3315a62bc4d2894709121a349f058af836a5ed4c5389a0b15b264445a911eb157264430f86f2b15327f40ba58a78ada46d2c52c48927bd527691a93d71f424b1a877d0ef2939628e4dd832523e162868aa92c51d864fe2c4fc877129562760a292cf26034cf4980589b8f9226d2a4cc4732931626631388770de618143448946b12f5d2c8aa8a0f072162564d1923524de13149d6589390e61812c48c9bd2232290ca15586db0da269ac47c00f002a26fac46c9b51326495ac43d8871379622e4d1926f2785622627184df2371495e92b89b4b10f59cc445927cb10340ccc4051978912465ac42c9b5278a5c1cb415883932e42fa7bacf751381620605d93de9e37511c78d91e8b0ff40ac9e1587da5363b7ca23587b9a0658546805879a4de269cbb9923f22a161de4888946b0eb39bc8f9587393523ee448c9672a62b26a448d9314b0e349147f489a90126244c35c9152b0df0eb44de586d828a47a27b0c6071ec244dac35c17d2f630204bd858698b7a60e431693e4a203235c88054a787be0fa4a535867ad2626cac2fc1b730bd619676d93ceb0c726a488b92fd288228e4a1a571389025c4ac30d1170bfd617e09f93e4b0bb4d2cc24585b91e21694a0c5019ad2626c2977c9a523a6481c97782c12e3d559e4d187b309d24f0aa2fd2bb28bd58eeb1d89baac5760e4b154f5d9eba559aba2c6e32e89591e2f99646ae1f5c3c9e252d9a5b24062818d03117995cf68188bcaa04b4094b9e58598fc61f9c4e055838afa040c4d05721ae4226f2b53d0ed2d4d398e1f38e62b04306dcc105757aeae560abc0d78113555c4eb8989a4ad031f14b4055a7b072569aa92c6c12a49604ec0989bcb07f60fc4d257d1afa226ea8d3d1a713555dae0db976aaccb5cc4b325715ae2a2692b64c45b2d915bc61a196f0b0af116c4d1551985325462addd5bb134d567643b959cac4358844dd578b8aea5e2aa9ac3452a6952b645b94acaf3f5e7c4d5577faefe26aaac4d8392b114f4e9e989a4b0ab22f49d6585387ca102ac28d2a92535613e38093f0b09b0edc7f4584b909e23444865849935206fc1f0929ab08f3c147f654ab90e252aac22d03b002e4e427cbc91322a560266858d0d3012340a9ddd3bb1f2e4e7ac09c1cd302551261ee9448b0870fb47f6578b90f61bd4bc5584199ea33c46878d0b1a5a586288ec7e122394aeeb0992bb136560fe26193dea2f726448bd583d90a626c413093c4b06f246c4a7534d87164d34c1b583bae620fec969894ab07318a4c1bc143135560d6b9892d33052607c1e29122b06726ac359943eb063268c4d8845b29364ebc9eb926f1f224e7ac17c9bb10a647dac14d0ed305160b62b0956cb057221443b838ab0534b4c4a9981eb04f268c22d9778b04b40e49ea582388b64b8ac10c1ab2ab226a2c0fc9bd246e431ac0ec9ab0d8250fac0dd34b0c0547368e689bab033447c4d951219366) (ReplayFast.packedGroup 6 0x31049c7936f202233844d48c7b29be4e249ca90132126337c9b38cf7213a343c96f8d2d204240dc9c0900f1a165fe669497f8b29b4b4c48d994b9352053cca35949a96e246486d5947935202448f45945a5225b044d3527990ee264c4a3573da29a28bc302501da03a269ab09ca17085d42668188beb213140c681290311762584c4d3973d29e62eeab09d02520624a345d852bba57626c4b0992791365596e88a95992cb5488e91189aab287268c4dd87cb284219a4a4d502596e24092ca0d08d212a425c5a394df27295b564d18feb24de1ebc91a5279a4f25b544d0593fa78239b47f4593dabce49dc0458fe8b27700ec4df5939a22a5a0a9ffd85927fd64de4c789b4ac33343c6788d2d1a1640dcb0c5935af1a51827cbc9a90d9a3e5ac99c86d325d64c67cf8feab25f24644a35775af225dd4b9158b5934e3edc7dd8581316a442abf4c9a725f25df4aa797e8b25b26a431792fd22a564ae2c386190b8d64a681d801d2721649e6d4911d1b55649629489a8b2470eac4de5921934e26a4317941f0bb6445c8d090ff1fa217029f5c3ad27d55da69d79768a9871704a6190feac2b33ec6898d151a02585467a566ba6fe4e4c6de966ab23f0eb4863591d936a1f0489c591ba67241b2c13c9a30f82609aaa7c91b1222553ac8cc8510c4615ac8725917a67244e2c8ac4db2461639e81c98e6b22705344d459118f824162c12d77330495ede37f97b6b21f26cc1a391a4b21b44541a085fd090a26cac85c33d06863fb2c52d8a5134964267748ee321165184a7b90a2b20f22fc4a154b59ab243bc6ab51efa3de52d2c82d827134a5e5483659038ad63f8c9055901a22a250ac7fd3e503de187c97c86f2b1fb43b446891f0b1f743b488c58f98c4617f2915c1b9245563de74292cab1eb50848ad86652b061712c79c61f2d495fce436887d21fe5efcbf985c6b1e34f8c35998bcaf8316f4be097beb1df5cc41cd8942b1db4a24bdf58eb9cfa05eac74d0ef2dc1639e2618170b1cb03dc7f655e3ab06578c0b858e3a76e05dac5bd115113a43bcba0838f062221f48df58cf8c5a1bcabf2c9a711b23e1c7c097e4b1bf1da44d854c7a1da4a2447b93e8ab1b563490c52ffa5fe289ca5b52ff8c0217f47e69116a173250c7f08948a8c7117c4d14f6199e24b746888d26b1a34a2447d942ea1fb1ae48ef560dac1a26aa8e7c1c3239d529678594a4a403265c4a158678c4e1bcaa9dc9a918f25f34a9d58dbb14a2692c5fc39b137626d44c798beade7070cb7989a6a203269c7dc9100b16b26a488b98b52ce562fec5f89ab073626eca6c83a713fe268c4da98db31b226a48b5912329ce15ac9f692f9222e619c86a862f11b21964b399441099e4802c33c16d317e26ac1cd89bb29b20e9cc6d89ff27da15ac4d189b531b226a40b789a7038626f4c3384bb2e21619e4d197631362539c8fb89bb0cb24f5cc6a85bb0b6a619cbfa58d9935626ec99093ed134e06fcc6c89bcad2326a44de984907c257cc86958dbb17e26acc1c98db134a268c1cd89bb29b227fc0b3816d02de0e9c2b5813f248e26c486489a12d2243f49f39791220e5ce44de8fdb31a26174819805b1ec226cac2ec9a12d264efc4d981ff2df95a46c6d89a5317e26ac1cd89bb29b204fc86489a1134660e42b59247136226d44ff81671086212cb488983137a6346c68903330ba445451789b305865c2e12e91dab0bb52dcc2e5691873626ecc5f89ab2d225364c1c856b027e210c0b7816d1346491c4d883a302ce076442583a722465c2c2e383a513fe518cc3398d531a2196485c89bcb0cf40cc5179866a8c7268c4da924313765364891884b108615ac0ec983928c652dc4d489bb1096210cc1c856b0c0a4d2c94d984907d226f485c94fea8c704fc4dd884b108615acc1c94d911a226f4bfa985db0ba1812b85c5a92d4e5c2c91a5691873626ecb48946313455a46b4898db317e0e6c4ff816702de0e9c97f983913764a1ca6393e313564a1cc1c89bb31be448ca7398cf2cc726948a694b7206628bcb3158df9376263c4da52ffb17e617c4d55691b17e27fc9f258db873626ecc6d89a3310b1f144da58dbb1b662fc1cd89ff02ce05b40b783a7250e621426189a2b10b46b44d589bb0cb262144de90fd1086212c42989b127c65a444d381bd13524534b8992ff134201049eb5691937623448918983136962164d591a72c1e466ac6dd8db13660e6c4dd816d02de62144d196f90986542c90989b12d2240cc05a93deb1ab46142da98d4b19726ac4de89a7319660e4c6f588593460e6c4dd87c51369492e3d689b4b1c340cc24094a3a9465a42c6fc1c327d9635e88e9412b1b762fc4ff98db27ca60e42b591b6b1b705b4c5f89ab0912636c4d498d7073626ec4ff816f074e02d4a6c89a3136a130cbbc90bd0a821454c6f93ed31c2269c0e189bd2496260cc699885316e26c2c70c62f0ad61962c6fc9bb307204fc2b594cd0cb2181c7b08f6721f1636ec6b98bf135627fc0b398db137a469c0df83e101525dfc8f481a9307227ec244856b0c0d42f64da90bd31bb1d949e258dbb17e0e6c1d398db307215ac8db54d9a9b2268ac6dc9bb2642268c4da89a731b3260c8e658d79346130c24493deb1ab3d9c30358d3936a260ca8a58d18c0e4534c2e58cf93524cae0de81bf2656269ac66c7c523ed))))) (q (q (q (ReplayFast.packedGroup 6 0x4b94bba51d19bf64e3c9c49013331e33c46858d292fee5fe48599981214665fc9bf8df31be236f48e892d92a0a36ec84e939325be663481096e927024e2ac9ad935254966b689599a1a0226612a8fcbd52a3e2f4a95cc9b11a024ae4cd059ab916a26ec1d792ccac3326c468097892c3166a609f977eb34f263c88f59a58c3e667acd1cb2f205a2cb2cd0cd0f32b1667e4d58991217d66768539990b33344ac9c4901120266614ccc599ba72a424ac2ed441286a4b4cc0f576fb29e43465ea90d117a5623e58384ed161152d676c8edf303d51761d791f0a1c34b141d58fecaf23404ccc752b18c3e4ac2ccac03d276626c49189234b1cb0404c725993936a664c4cb89ab036a6652c5ac8c10c96422496689a721da163c98b84fb282d4f3614c81fb27995e2e4d489a70c5e133c18e831b13625e2cc5a856b08b661ccbb45995936a664c4be89bd132e26ac4c789bb0976133ccca9289063626c43e0876308b66024bc8977eb32b195ccca597389f63f44a0b5999b31e3d82c22d4fb178e662c8b9998718924dec8469095213e2eb45e18be3214a6624622937d26da45b4cc18bdd214e6644620938f26de4044cc28cfb1a2642649b8917920fa26849ca909326ce5a7c809998f19ee343c69690372ff2342c678900f24ee61148b159958c9a66528cdd3ab037e466accac4bb099e664ccca89b5128a4b4c4be89bd132e26ac4c789bb33324bdc2b599732efe5c8c8f68f2b08fe43847d5941331365a04b188167073e0eb448d9342a1c3269c4da8feb2daa1ebc2249413326261642c39806b33312ec26792e70992664ccca89b5128a66644d892d317d625f44de8e27131e386485a92a528c25e344cb8cb11356649c6dc84c3169240e43ae87670ffe438485b8bbb0ad6413cbbf91cb01aa035c58e98392e4647b4ac48f2b0e8e1d046998d1d1d3a269c6289291251a5174a9d86890b9a1a749378ff725095176a7d8bc7331645cccc3908d212a427c5d68bc317c64294cc48c4b26a24dec9b891791a0626c44d48c7b29be45949ca916d2126660c9b3907d26b651748539991188e4df48959011330a33ec7b08d13331e34ac8099385271252d49c7998118864b7496f8d27213a343c5e98cf5026a49da74ec9bb137a26841d791d92ae6434cbe88e9d02da623c8aa50e18992268426784bb20724be49d595c52a9e442c4d38feb24de4bb48b390e121da4fa40b696d5008243fc2d185a92ede6172cccd2d3136a25f44cb89ab131e1f043b1971932e63eac4d3926f2935623ec47971eb24b64945965997a13a4b7a97bd54f25ed66564da89972f8626aacc9c8810cae250a844c3af25995c7eb8f89a0af5b4474a06553b92362512976c9a724de23949575805936248d47d29804a5cf4b9c4da92ed136a1d9426784bb10ea264ccbd8946a5cf26d44c992e6b0134bdca0981c3134e3eb4c0452f7936a3facb2187af2825590e0e189a71fd649bcb2152e7a5ce133c25d92f7137a48dca9d943eb0133eac8ce553b936a1d9426784bb0386269ccbd9411244e54bc8ce5815b02a54ea95dd2bb3011427e5b8909ea96b52d4bd65363a96a4d8ab4fd8152d3d5acea5a96b2a8bf6054a5a945ea6d34aecc0a8b7126d14d56c0a8b7125764d528bbd81516e245da9b0d81516e24d829accb7126b142b6a5a90aca53f2dc494f509396e2424a806d2bb20194e2e95d938aa6ef52d49bb5087b02a2dc4843500fa576403a96acb7125a94d7e5b8981526bd458ec0a8b7122c545e695d9178a5bf605496f5099a13260548445351b02a42649a85991b02a30a2cc7d2bb19bd6636a5a8d5ca06340c45f25025a04a2ecacc5d03117cd6626c0a8c2cb30f60546185985a5763382cc1d2bb19c56606a5a8d5eb2ff52d46b054fba04a2ec2973c9b525ce26ec4cc87c529f54bde4da87652bf5655e6878cf11a5a655a973c9b513264b9c26784bb25ee26f4cbf83e113526604c19924f2d4a42dc43c89b50eca15ac30285db2b9a140483659818976133c97b89bd134e0ebccc0514f8532453acc0c9b50eca4f14cba87c10f9226c418d91f0a7d70a5c9f5597fa5a621d44a355e1abc24ceac92cb2f29be6492cbec0192e3d64c67d59930a41326847369208a29f07ec8a752f7936a1d94afd5871a0664ab2973d2e71369568e48895a330e14b9e973899f0eca133c25d93c532f61f143e087c90a0226c497b997cabab0e5c1cc92451fd247a4a2281592ba965f643a894ea5ef26ecb98865131a24bdc998597ba822489c7d58feab2f33b1c85d54b1a9623facb6a98070fce3c847b594f4b2ef1f043e492f713614b9e25d84cf136a1d94afd93ed25ce504488e837d27f165d6a6c90bcabf757ec4da5973937626f44da83af23b247c488e87c9282565c673e8e7f253557ee4c395fab2df0b0c90f596da5a621dc4a5596b853264facb4c57b0ad23fba7b0d4b519f633dc68a8d2b270a40dcbd696b31abe61ec7b05967875e417acb2d23f254d658ec1787bf13754c069808176b2c348e4a1c52a7a54e417acafd2452b8e4f1acaec9b51b725644bfc595b960e27b4584595999e2655e68597f9a96a5fe2caad7b321a5654e4cf86f2abb33f74aec56e9a92e5ba2ca8c9a321e2622c25b950cb29f40945b89815257652d45d88bc717c242946168c4526fa423484a909f175a2f0c5ee90a71852) (q (ReplayFast.packedGroup 6 0x26c48a789bd0ad606e4261911506ee677cac490d327f24f1c1d68ed91fd203dc90457ad937a06e44d481bf2f5a0e6c20559d7827e15acc1c90e5109a2114ceb91173371675e4de81b9135206fc1cd89b508160ddcceb93f8af1726d4b40897d2a29433686698bf3325433625d84cf136a4334b40897d2a2943364de99b5219a070c4d381bf135218bc97c99dd136a664c0dc92e70992268426184cf097640e4bc590d9306e4a2418e831b136215ac872845b1f5e5b52c1bc411082a26d41c699d921de6022bc5d9b5219a06fc0e192f92f1666d486699dd33264b9c0dc84cf09760e6c0df89a9136a5a042059115301243bc1c6841927d24b34b79898f306d673e4da87c531a5433686689b533264b9ccda81b90992268426784bb27da262cce799db21de1d8c3e2968113620e6418d99d9071a0e2ccbc8eff07ee642c30f99bb0d72515a866d993336a06e49f689b5219a52c44d3861f132e5a92a58d0cd332666d40dc93ed256226f44da83af0c3e52c4b52839b133a4fa2a58d993336a06e49f684c913426774958856b136a26f41d799d9099e12eca58978707be62fc261903927d20f6c95f89b105320a5c7f49697278e2204c38578783724fb495889b5137a0ebccec98bf2f0d52c64de83af27da26d4a5883dd317e4fa44ce940d320a673488e89b1288646540969127068648faa58d3ed137a0e6cbc350cda5ce664ccda81b927da4ac44de99dd13520f84866861f332666d42b581b9137a26a41f088810c0a04c40a6929aa19b26f4cef90cd0815640e1db829723e1433e0aa8fe8af5b26a44de83e106ee677c86983ad337543361cb9198b3bb664c26784bb33ba0e6c4da968112fa5452caed985202633d4cc78d0f19e234b4cae59b9b07266e4b9159e1b2160e4aceed9b533ba67840f28cb1014e0764973999309862d2426784bb099243341cd81b905760b0459697cd216a4a944de98390ad6439c1618d33136a5a04bd689a70c5e433c63c935f32064dfe440898f2e46253c48d8689299d4d7e5f59945163a423484a909f204a4e54849909b1792662c8b99987027e2eec5e18be3214a66246258bdd214e6644623937318a24df49b6916d3306269c9469367213a4b7c621938f26de4044cc28cfb2712404ccc78cf71a2a4d449b8917926d6457c2b589b5324e36e46fd8e1927d23af48768fe92e7e4d7c9c099bf201e5e3495d8d1126a634a469692d121664b74440901b32fe66048f6937f08fe36f48ae8dbb272666349c18d231a3a52c43a09412a19f269c2b5983907c22204b9190cf0d4206a4bac9903131e253abaccebd029e3fa2bd6c9b52d0226f4c1c856b21ce0ebcbd693e8b20704fc2b5983911f622ec88399030b1e28bca5b57ad936a10044c797ad23b143364de99b5027e60e42b59993037213244d089a907c25feca2299df11025c8c86685e3026e420c87096c31361677e4de8343067a4382b31ce2928b165ce4d3862f3072130c81c90332b123f8c43f920b21fe4c5ccb99662b27b33ec6898cf71a1e34b49ab8f612ff2346c6858e5d327a33c2c90c9a7027e15acc1c8881118224f449b91ed2e4650349e2992108ea11fc2e68f7b1eb64a12cf0d993080e6782cbcc9b1052e65e48f859e18976133ccf089b52d0226d44de897d2a295ea64de897d2f516786cf092e7336a6774c1c856b21ce26d4cc981b933be269cbac98f10846107c1c999d921de46bac78d3e313161b04c5e5759b32626d4bac839b2d015d66cef89a733c24b9ccda99dd307215ac87389b5332606e426184cf097640e4bac93e323526024c78920711025622c78c39b25f243bc3b1839313621064af097372de55d66cef89a7336a6774c1c856b21ce664c4da81b9098640e40ed839b2eb22204c385759aeb226a44cb98f0aeb30f84bac83ad22660f6acefd9dd307215ac87389b5075e677ccecd89b0f8a47c2cefd9b533ba04fcc1c856b21ce664c16082bb0372130c26784bb2072677c056839b136a58440e183af27d20f6ccec899d257e62f44d89311052e3fa49779874b3bf66d4cc981b92c22130c81c9207110261c2cf0c4093325676eced89b4b3b30ebcbc398d327d167764da999325ce133c25d99dd137a4414ce589b1063610241c590ef33b16776cee999325ce66d426784bb33c226c418d99df071643bc4da977f30120e6cb4059e1936a1f043b198092efd677e2049992ae23260cb8857fba88a3a248f459ddb3264b9c95899dd073626d4b4089972d05449e01e91272ff567762049992b3b7262ca8a5787936a0ebc8ec93e9223a2674a06595d9a166572ce7c9b51316673ac90c9a7135218bcb39992109f65e1acecc9b512fa673acebd11d3397672c4da55d5935226f41f090c727f20eacaea59d5a026663c67b99beb3a74474b8c59d1b3721812ce7c9b5220a5042ce6c9b5007a26c43b18ff0b3971f04b8c55d5875a5752ce4d99117d6429acddc9a9248a66eace3cf612145671668a99beb3870d0c4de990b07764b12ce0c12701ea4b2a81dc9a1272240ec0088017137d66fe8078d11257634b4cdf5929b2522682a67c9a7299e3faacdfd0372ff166f651d943cb3774d0c7449444afbb36f4bee59b9945e181acdbc31b137566d64d589b5132e187c85f59b3929e5034c989122b3633a0c742929ab35f4e0ccc65787a55e3f6cbc35775b072) (ReplayFast.packedGroup 6 0x3974c3b8feb2daa400cb64804132d53976cee97a3329a5e2c4d8831b098613244d089f3219a26cc81c8ed9243e097402d81f52792397406b80d5137a56341c6974b1d2e3952ac6d0cd136613244d0978b13625b641a2911504ba016c0fa958d2792130c4f99039243e035c06a813d06ee3a54969865712955e2ebca991a9db35e8c26784bb291e653405392e71db2677406b80d513e65e8c4de856b219a26cc26490392f1660e409e90e72bbe5c8c4a195a90bb62304c5a94b6abbf15ac4d089b300b6445443e886d262e577cb6489b1052e07d412e8e8b0082571cc82d4311d2e4adaad4d8390ad65c8c4a189471fce230496998b52b515e2ebbf92b10c3e664cb529115141e251cbc5974a9db36774ca689f32f464b9c86689b3099226842619039027e42dc76c921f216e64144d4861f2d49641618e813f01220264c82973112864454cc95905936a5a04b5f990513613b6618e90cd1366133c25d9993291e44544de8943128e3b64c9c864b1182246c48c90ff2fd56536cee84c9134243344d9805b098640e4ca681b523a56536bd184cf0976523c86689b30ad65e8c97399dd098640e4ca6983921ce413cc1c89bd136a0afc0f093d3317a5a944d49245075a3af496691f133b2252475c9834b29b5dfc0f7861f035a5a944d457a3af46264c4da57a3af4625f44da4e5586ca3952bd1c4c309922684cee97a313e643344d99039329a487c74e89b5132e035c06a97c300b65dfc8e59839327626c40fa825d2db24f24ac6834506ee3a54969865712893a5672e89bd134243849fc8e951cab26fc72a803b2781653625d84cf219a26ccbd184c933ba4b9c74e89b5132e27cc2b597c313425dfcc1c90e7327626c412e99792b8e195c4de805b128a4b4ca9a994d2daa5a5407b915521c20cfc1c9593b8ad65f0c22d8f6d0cae2512bd1d9dd136a265c0da93e29d3b04fcbbf899713694b9e97389b5099e12ec74e991910ee264c4d897a3220a61dc7f587af28195e8e4da8993134e26f41d795e12e62250a74ed2e7136a67744d390cd0992133c25d90391d3a5e8c8c7948f936a54343d796811fd65cc4956c9111291433e95893d1a9fa5d02bd1d03909924334cee89a7136a4b9c74e856b134226cc02d84c3099e12ecbd189f301aa035c9e8910530ee66cc7f590030f5e433c86e921f2f2a26c40fa96d92792563479d83451dba3974956977f239647b4b918f2b28a6124ca4787731ff664ec4df8299007664fa956c31b0ad6269c4d9861f2d121bcc956860513521b14795924528a6420c14c848f076a50bcb6494651fda60ec91a85bd0b8e3ffccd88f231faa16629e8d9dd2072433426489a7136a4b9c74e856b137a4f44bbf983921ce42244a153d1934e26f4958908912855e8e2b597a3137a4414c3b8feb2006433c9e889a91226564c46095a32efe60e4b9194b711ba49ac7f28fcf220d568e30f9688af47413c958908912853a762b589a11366016cbe1899712fa5dfc4de9839028204f41d790e7259a251496990471362413c06a8e9ca19f0ae415f8947207e4b4c4d481ad219d4b9e97399a933b94b9ecee84c9219a26cc26184cf097640e497389b5132e269c4d0805b2f46189c43b9867063a568cb44929d259a4fa48f899d9129660d407c911d2946637c86e55a390ee26a40d695a2af4726d44d396e1063a66cc882911d137a463c8ec83af30764fa2973d115136a265ccee89a70992268486689b30986133c25d903925ce619c18e97a313e6568c94e92cd1285568e4da8997063a26a4ad1921f33564414c3b8feb20061ebc92290dd21de1da44d8803d336966ae4de83af33565174841996d3021568e15c82bf245a251cb9892d31d7a433abd1c9b5132e4454cee92e7063a269c26489a1219a26cc02d84c3099e12ec81c97a303c2474c9e982b9057e48b44a3864b2112568c4de57a3936a265ccee92e7134e5e8cc4c89a8a1074fa475791f0b13348b43289898a5cf44544da8997219a26cc26784bb141e0d1409f831d071a4b9c4de98771fd61ebca8659b59362080414c91c8a5cf269c1d797b29db30c744da89971db2250c4de97312d025432c9dc9b103ea60e48739503028204f4c9d59c79356262cc0e56d9adb226ca774cd3513663ba4adf9345338d620ec4189aab3bb26ac4da89970c3e42facd9c9b521de0974cd990dc9db326d44cb80b7014e664c88a833f141e0d144a392cb2f174b4cbfd5993936a4694b4199b38f8226c2c9cc9b5132e0ebccd599d932724802867c9a9219e4d0ace2d09d20264b7ccc7902119ee4e04ce258d7a1de635ab9ed1172e7943364da90cd13761f1426784bb110226ec4da88b5131e66cab44c98b2d11433625d84cf219a664cc5f978ab3af3b7468d50cda19a60e42b590e7136a664cceb8ed9137a664cceb83df207213244d099dd25ce66d4866813f0ad60f844d499b90bb660e42e990831362453cbe68c7921b242d495290e7099e12ec4da84c31692269c317839b2d020ffcbd683ad081a2204c9099a31d164dfc4a78d33132e32c49af4ed9937a43641d798bf2f5b4fa445a898f1102253acebc9bd336a433409f856b33ba664c0dc84c91342130c26784bb2072675c4d8914f2f5a3b640ec81c332e6474a76cd9b5332667740dc8ed90736102a76cd9b5219a664ccee90390992268425d84cf33ae))) (q (ReplayFast.packedGroup 6 0x514b535939a2ca45b2c5ad24320bd5dd6bba89b49d033a049c75705ae0a50827a0cc7b213240c48b99987189245d48bc89a929be524c84a909f204a2eb45e48be1214a6624622937322ca45b4cc1907d26fa44ac808998519f6344c9ca909326ce2f145ee90a7332231049c793892026663c67b8d0f1a5a40dcbd7994f2dd23d049c955a9921e251a74ad03122e6661c624909926f64dc48bc94fb2926425484f8bad17922f848529989188a4df48959011330a33ec9b58bc317ba429ccc88c41271e4e24809998f19ee3d8468a99bf2702408496f909d26ce424c9ca8b07161213c427994f4a5ef4e5497b4e55921e21a44a6558d8b7a171c7ea96a2b2d7214c3df890c9cbb5b644d04ed9874605c2b90c9b52a2a23ccb904f43ad16251a79ecf3d1e86505aa48d4910db55ebe9c290b32bfe349ab74d97f26aa421c6868d292fee5ba4cc0998d2f5d6536489894ea5cf1ebca864f419e824e42bbac76527896576097813524ee6572af8c9b31a6a57c47b050cfa12a427aaefd5691ec14e4eb029001324d51669b18d232f1a4e0ca30998d28b24a949b28e292b224e4aad0c1372b41510679f8f43288157de4d988812bed4ae64d88c7929f62f1ccc589a92f9a2f84855998718924dec8b2916d3306423484a909f175a2f0c5ee90a9331231149be912b20226614b0a9099210a45e4680907d302a404ccc78cf7337e343c9c08d2d204240dc96f909d26ce424c9ca8b2f165a149c29092b8af47346c6998f60af2b26f49859576b01326a448988b12ce546762f089c0afbb287c91a5393a7265f74968599bb3364d9a740d99d1881442e8469095213e2eb45e18bdd26b62f549b3869d21262cbc9ca52ed9fce1a247b78f5b12b24bb286bc1ad2a514bb636d907b28fe1b72b21d6030fe950b64de9105285965769ad90a7332231049c7936f2d3e4044cae573782623fb2cb7c9b5220a58fab0cccf72c315fa644098aca85b26f4932942d122259ee4708feab1f726ac0dc93e4a4374414b1f571187224454900559586ca0d8caca59ddac0a3ff4c9352f7a1264bdac64cee3319146d630f91b4b32f665c9c0571bb216466297bd38126ce665eccb9020b327427c84a90971692582c9ca548fa5ba6602c3bd09326cd433686689b309922684c3b89b5291e26ec16194d9068e22d4b6c89b1131e214c8fb5877a91e26ec45a98770976133c4da87c53202448ac3bd48f1376263c4da548fa91e61dccc992f7099212ec26790cd2e3626f44d989a12f1626c4cee82c300b626d488292f92bf65c44a86921b0f5e10147f595e1122263eac3bc4bb099e664c97b971b291e677497c89b5137a4414afd950d0f5e3facc3b89112cf5523ecc999dd0386269c0df9039098643344d984c91342523c4da92f725f2133c25d97e932de5cdc7f596430f5e5032bf4d99333ba5c6c97b84cf037e26a40e189a70c5e21dcbf4548f836a664ab8dd2f7332613244d090cd2e3626cc16183472db25e2c4d8571bae3626f497b84cf0976523ab8dd99333ba06fc4d481c3134e18bc97b92f90992268486689b300b6130c26784bb20725c6c4da92ed23a6487c0ec90d72c86442cb6a99b30ad65e2c2d189b121ce07d402096931d025d2a976d71b332667740df89a90386269c31792f7219a26cc26782c325da0764bc589b1234a4454bf4d7e9128d4bb6cc999dd037e26a40e189a70c5e4bdc97c90cd1366130c26784bb20724f4c86b8feb22164bb4bbe85812ad95c6e0da9992a5ef664ccee84c9134243344d984c3099e12ec81c92f7058606dc1a3921f2db226d44d8971b12fa26f2b8dd71b037e26a40e189a70c5e26d497c89332e6e4674a0f98092daa14843b5875f08965c5a97bd9932f8626d44c7897d137a664ccee81c3134e26d426489a1219a26cc02d84cf0976195c4a2954f25ee49bcb6a979522ce5a544d890ed02da5782cc9d99333ba26ac91c943eb32726ac4cb89b4b3bb677486689b30992268402d9993136a1f144c697a30586577c4d8906d068e486abd1d9dd3326263445a88771285577e4da876920d964064a4993128196146c2889a8b327677426489a1219a26cccd289b5131e664c16183472db25e2c4d85993b3ba433426489a1332626d44c788b5320242dc2b5977f3072491c4d895df2db244544a155dfa072132425d90cd33ba664ccd29901216e15ac45a89b5131e5dfcc1c90e7027a05044a193e301aa5c44aef918eb20313244d090cd136640e4261805b332667744da898f116a64042b592bf13620974bd191d3219e250abd1d0cd1366132481c84c3332612ec26799dd334a26d4c80856b257e26c412e861f131e1f1445a894912865434969887d231e433cbd1977527a56406cee8991219a669445a89b3063a04fcc805993836a6774cd2d9a513556406c809992abab24444a657a3a62e245cb6a5775934207d44da805b20721404020950d281a4f044de911d1cda431c1d695c6b3bb677426490cd099e12ecbba97a2b23f26f41f0991eaeeb26cc16189a1068e5b644d893392f160d1c161979508b64ba42b589b503725f0c4cb897d28265dfc4de911d1f425dd47f589a9200a0f84aea840aaf475e8c973865710ee250a973d7a325ce677426489a1219a26cc02d84c3099e12ec81c994d13e626d476c921f2f1626c40fa825d2db24f2488a8edd0636) (q (ReplayFast.packedGroup 6 0xe4a855d28910a60e34c9ed6b5136145ce8aa91731fd94d1ecc693470c3e5a929a3d98d1352268c30f81b1028a26ec3e2932f0de619ac8209346b31b187ccc65549aa9226fc1af993cb307187ccc6517386120e32cc6c9a7331a40e44f4807f00f2268c4d0845132224cbcc5794591362626c4dd831b285e6764c818163073a0ebc4de9689135249144d489a70ada43dc2e391511e36485acc6d98d22e6660c85555df9fd25814aef563593420404b1a55d9abb24ef2855d68931061bcc8c781b525f24a74ba690ab2e624bcc30286891e85660e8b9998d134665fe4d39689310662c4379918f036a4a74ba690ab2e624d740bb817125e616f493890e708b626841ed89b102020a64be750aba23e252c4d992d30d124b143028311068a0e749fd5173934e45cc4d48145036205dcb9890ab310545ce4d189a7331a26a40a281b102ee5cc488f89b3073e05ec77a928721ce43dca7e910f2e4e45cccbf91152e8246948779981b23626c2cbfc9a921ee5cc44a5983b208e4d0cc8189b0a2e70f1c923974d13623fb419f91a4b31b66348b9997f330206d4a2a5981937622c4b9881712b06268c4dd98830f8a5a2cbfa597f934626ecc4187c52d1647dc8b5894b109665228b9d98d13764304a7e98b12d12268c0da94d9137a45ccb9888b12082456497997f51cfe491c88a89b12d0a5a0c1899154a2e7658c88f924323ee26c44d9974d25120974ba5598d9376269c4d4814503626634820945521575a2c4a1598d9376269c4d490f703620514a7e90c113465364820817702f652b4c17911f2e22490c77a89b11366417412e95f32e8260ec94d535dae624a2447d93e8a5b726c4877991aa15b42b496d5377a6ee4d729bcd37726f142be857998cb317662c8555031a06245ca9b3d98b22e540968128bc8a13740945e354fba9f62f1a849d09321354a7e94f9366a16742cccbf50b1a162660280bd0173305405680a9984a15742accc35173a2e6661a854d0a9331142968529988a12f425c84f4ed3b0723b4a9a7c4db2ddd3d767b18f5cb17b62f49f156a7837a5a9ace0c0ff33815abe0af96aeac9366c4b244ea59d3e3a928cac99f23295ba64be9972b2f365e44dd58d58b5e6352c50d8a1137943f64c490fcaf5f3ef4ab64e639406398a9c2d385134561d64cd9874b31f262ccb95899b132268a976cfab25d959b63e289a2aeeb2654bba5903b20626eacd4d9a913555176a2e89baac27584c8694ee19dc259b2880cfb32201404eb0789aab04325f4c1058739f6a61cab9cc03d2e71585e4bc9616a023560c0825991a1de1dca853d0ef04c545b688a834ea237132c88d5519857e5462af0d5e113756346b9898d0b16348e4c58585fb0be26aab0fd61f13755bc608096f0a0ef5cc483b509598f640c48b99987189226a4a6f9493212a427c8128bad17922f848529989188a4dcc8b2916d33062f0c5ee90a7332231049ba912b2022661467d8d13271e4e24809998f19ee343c69697af213245d48bc907d26ae653cb74934f324d579e4d88d032bce655a9c1cc4117864e0acf3c7af0f723faaa2cd20527ae1ee4bb9515f8d7241a2c9ec3571fd9675e22885c6a2371ef488d56b3ad66675cc9e584b8f8a612a9c2c7c527ad65164d1920527ae1ee49375787af0e6512aadcd132c2a340aaf6d289063a4cc2752cea524721b0492895ed134d4af688292bcae435c847c3955aa5bb349c96e99811a564e14cbf915f1bf6516287dc9bd09b649bc88290fab3cb4edc0c1901caafb2334abe59e38c4649c2c3ac9b50f8a5dd2977d3b702e563c6bf29526aeb34e14cbf5127a2da660a774c911121e3ba28cac62732e54d3e9a789a0b2bb56fc7b0594198f626a4ca0909f204a2f1ccc59173330e4d4484291791a062eb45e18be3214a6624625937b22ca45b4cc1907d188a4df48959011330a33ec689935729be4e544d889b52b2236e4849994f26ce2f54cae8bd2b39b26d43e0988cacab269c91f96551fd9546603f9518b2b313b47f550c3934e26a40d6908f259e051407980fb014a430cb4b54db814a3c6a774d26f29aa3fbaccdcbeb302a5a7ca6f999aa68b33ec6899357268a428c67b8ee91a1e3fb469694db32b161c66d48dab0fe61fb44e056979e363fb2bc3d001311f2c1c584988f09ba3faa904d0f5241152c66d48dab0fc2622ace2c46f0bb217fa740cbdd1d026712cedd73125fe52dc4d095832d353ebeb4d85812fdd60de7b39806a41311bc30159738d821bca9afc84f23c1568630289a9028a06f4bd695a125353dc63f787eb13823dbc7b8537f80f203e4a515921b0ee4272811cb1d20455eb6a5b89a9037a0514b35589989be4f0ab35c605296e59aac08c6272d1164e6c9c9982abff26cc6998e94a91b5234465503781e605340bd55978f6a565a9abd357206e57fc69555df936634d4aef596d936a1fac3af90dca5073e3c81f85f9250566d64d480950266511acd5d26f128e637e7d5940ca94706c493a55938fd64cb2cb2c9a725364d0c7889964acd74d2c94d538397ba6672bfbd00f257634446948d232fee4e0ccc0998d2cd566c63008a270c0952ce27294b2a8cb47a404c98baa10720fc4239969296d64fe92886f2b27726d43d78f8d09724b1caea88a32bf53a767919234b06b5bacae557eba76e534ace2c9a918f2547c9c499c4ad4f) (ReplayFast.packedGroup 6 0x4edc0a681452c4605c49799247136254e41e48299052e3fa4802949d13420404b5e88d12c2e1fbca6a8949116623ecb3c926f300e46247d794d30b1e43fc996956d12ce43d4a038f2d0c0554e64d190e7248e0f6ca9c88b111f649c42e289a121fe040485d900b308d54e687689a3135206c44a4890d25a63eac425949d1342040485d8f051fda402c87f901d300e256480089bd33da3c448655623ae620e741e3894925a64b14b0b94d592b256ca81ac9a3135206c48208177250e25241e794ad073e491c9698fab268626c48f4949d012a268481a90ba9dd306f40df94cb137a5fac4689617129265ac48695b32b8a26c4944884321f205dc94390ff1dd253541e785c7225213ec4d093ad2d6a0104b1159f7b2065d1c4d589a9036267dc4d381bd2642472c0a09538adcb26a41db96e4aa7326a40d889a7028a05dc1cf839d2e6244b40de940d278a252487792d32a724a6c8f4997126861fc404a92a7076e57cc8f98e791d7e3b248f8944b1e3a5302cfbc9a325224a3470c8b1d32062facba389ab19622eec4d481b11c4e42d461c99f7137a4a940df94612f1a36e4a0693c521de68044a4973102e205dc97999f31cfe053c0a290e718a24fa475e83ab33fe401c08089a12df21144a4e8b490b8e3e0c802858f1fd2541414c8d01212967fe4de91551fda67fc7868392b40326a44de81bf134606c49698fab329654e40a699f933f605c4979949d21ce268408099fea93b268c228949cb3ff26f48aa90e107264fe419f960313660a64ca0d917136167ee1ce83c5258967e64d49539029a26f40d899f32c3e0e741cf96371fda3c44cf65539935206c40bb817b073a0e7ccb898a1268567de4d19291251a386458e990317d65d1c4d58cb1177637ec4d481b11c4e42d461c99f72e6205c40bb92f333e639fc9db814521ce31449f48ebd21da67c4a9c80d701aa5034b3c87ef0fd6114422c845b134226c4080829929ee4914b1381d933f267ec8459461214665045a480b9016a251c8db99fda22a476acfdc41307564554a228fed1e220e4acfcc93525a62564a228605249a17849455627ad06589c1c6553993465d1c4d589a92d16413c8d394cb255e493487d85810b1e22fc7f7890f128d67dec8189a91292243ccfb94cb2a7250344a899f8aa735d1c4d5990333ee26a44d181b1250e439ca9c81d92d0644544a15539ae8e26acb458942b3ef252448792d31346640c4d481b1281a4f144ad895912a243bc84f89a133f205dcb5891e9073e439c922997908b64aac42685bcb3f326a49db8145203a21f44a157eb937a269c46888b3208243ecbf55957a76e5ac2c81d747135626a40d894a113461f143e0968113620e741cf831b23e24d1c4d38145037a44b4c8196e5876a491478d96e5288d4d1e4d187c12d020e7c1ce97310f5e1ee43e294a113464a449469747135626c418d91f11c322c745f58cb1177637ec4d48e27216a30e44a492d3268e26f4845891128c23fac937995701ae0354cfc94cb12ae67dc6f98c51214665045a4911f096e26ccb649204b3f35d1c4d580d501ae268c948928d23e243b458e8cb1177626a4cfc81bd2a7259a44a159f993622fac6fd89a9036230e4cfb8c51255e4edc0bd91e9015265c45a494f73282428acfbc9a903620514c819342b2af5d1c4d5968b12854d1e96990ed135626a40d881bf075a0eac1d7994b268649147f499bb1fda4edca22900522aa3c449378393255e43bc4ae94112c064fe2ba3d747330a4d1acfac61f28a94d1eba39347137666344d481b10c3e67d485f86f329961b044de995729fa3fc44d8831b33ee26cc8d2825d222a5d2c0a696ad02ed67de14c831b137a26a40d8861f223e629cbf4973113424b4ccf8968302e258f408099ed1e2267aacabc9bb33ea187c0d889a3217e5a2cc7f99572e6205dc979814f21ce56244a38ebd208e26c414c8ed3248a3fa44d982b9019167d630f89bb036242fc4d199f32e62655c88f89b31fe226c44a19115234967ce4dd942f25e6439acf8d0ef27895d1e9a3861f137642fc4d187c12d0226c4b98831b223e26cc12e894327a34f44ba35911a94226ec81c807900fe01d44d089a308a264443dc9945240a26c4802831b1fd247c4cf7d0ed075a26f436090fab3db26a4a2298a12489650e7e88feea8b712e4ca254a1a942516a9a3d3470f8a268acc3d6031ffa44729a3d98d268e1b0430f86f2a13f268c22893d7246a132c87d53478c3e26f49a3909f135167a6b9888b111f64bcc2e285810b1e43fcab686051fce251a7f8d75f1fe1427ecc6909f32ae447c4d986f3330a06c4cf48669121a661c4a159e9934648d4a4d84511362268418d825d2c7a5d2a84fd98d330a06c4b9888b111f64bcc2e285810b1e43fcab686051fce251a9a3d98d0c3e65cc30f9347331a26a40d8909f2e6222cc45890bf330a67a437981e520824bccb4598f5276e5c8c4a388f11fce43fca0b99ab134567a630f89bb331a1bcccf489b110a6650acf4d98d213e26f430f90bf0de64be4cc289bb135206c4b5a99e928424a24b2990ab2e823c2c4a392d322b267aecb88ef122e567a630f99850de606c44dd88f131e9427ecb191f71362427ccabd4fd0c3e42fcb458942a13f447c4d9825d25125d044a159899376250c8fb9987a22a594acc2d32f134564f69448853327a)))) (q (q (ReplayFast.packedGroup 6 0x5d1e4de95cd30d2221c72a95c524fa4d72a96d52d13465d1c4dd87c5265d536e4d48145036206f4a6d97b8ae8f5d1cc7e89a7135206c4a5180fb073a48f2a51d747063a26a40d8952d1346528cc7e89a7264201e44d0807500fe40e491287b933b20edc22892451fd24014c3c81bd2472187ca1c5879935205144d18f1b30f24812912d52d134601e44d0903908a24f5ac7ed52d31fa26ecb88c9a30f8a6612c7ed52d31fa66144d187c5322167be80299ef1fd163f6ba3952d00f226844d481b1135642dc0df94cb137a268c18e9039336a52843dc98fd21f6114490259b5934611449eb54a3ae8e04fccfa5917823e5dc2a96c9a3135254b44d399172642528c30f90bea9475d1ca9689a71352645c99081b1259e5cc4a5180fb028a06f4cda89bb0f8a52b4921971120ba57cc8cf923eb36b26a44d397b901aa035c0de93212e6203ec079814503620c741cf96552e225dc41aa99b52449645eba389a92a5a269c09394a2aee3269cb72905eb03b28149fb552d93525d1ca96981d2ee2268a94bd2cb04b64a5abb8d8d92ee2187cc415771937663643e29771062a62acb415771937663643e29771278a43bc0d8940d206e645c4d993d12512414c8ad980b13794f460d893d1312e251c90089bd1f5641044599732b22f1f149e290ef036250340ee9037322e2204cd398ad1362410445992d31f560c84b99962725895dc60d8968b03de5dc47749200b1b326ec0d889ab26425dfc77498d8b03b5d1c09f9817135554b6a9689a2ad435cd49f499f12c4d42beb1393e8aa5b26a40d89747206e54b485789ab302e0c74b4096a1303a26f2857d7472a5a26acc0b89a9215e06c481b831d2d4205c407d915533e20e32b50d731073a4554b8859f5b3ea26aa857d81d137954b6a969747027e26a40d89037063a42bca5087c50f825a04cec89b1073a0e7cb5081dd316e640cb1083ad1fda491488983ed2889640e09f89bd0d82640ac5bc9a903620514b7294a2ad435a2cb5650af836204fc81b831d278a5a0c87798ab071a45544de86c132064d1c9bf89a09fa726f49eb9235099649bc87d95d521da2344b9893e8aa5b26a40d89747216e06fc09f94cb2642640e4de99032e6257e4b4093471341640e4de831d320652843dc87af31fa43eca1185ab240a54b47e98948b2070c749a3940d2d0626843ee911501f225340bd8951121e4edc926901d255e16b42d085ab27e249bc7c893d6ae8f26a40d897471356640c81c807900fe26844d18451215e269c0a281bd2c1a029405880af270a3c6c8f49447137615b490889492e625a0484793d5281a4f1473e90ef29824fa41d796e5137a3bc477b96a1090a4862857d903134601e44d08451207242bc9c289baa15f640c4d190af2e625a04cc250afae8e26acc8189a300f226842289039240a136c4d490af2efe6614ca281bf29961ee4aa789bd285a2534c5b9312a15f640c4d1807913421144c1c856d0b8e16042c7956d1285640ec8189bb2e8e26ac4d481b113461f1485789a7028a06f4820817702f6448c9218ef5281a5d344a492d312a24b127a0c9bb222a5d04b29838f28424554a5883131361561e87f9586a94b60e42fe9589236e14d44d9969327ad52c6a4d845b0cda5efab67c5a92516137c91a578d8ada5bae228909f2dd6171a857c9a903625d1cc8189bb134642bc0a28c51029a4edc0a787c533ee592ca828e17196226ac5dd8e27216a30e4cb589bd254a469c0df94612efe5e34a0693c530725b3cb9888b325e6491c4d88d0321de36e49468beb29622d24b7c80b9016a52948db99fd134152c663d94fb17c2662c624937b22ca449c8528c4526fa44accd08cfb1352537ca499291163a4e5484b8bad17862f74cce8c41271e4e24bc88cf71a2a42648ba917926d6653c9c994b109723d02a52c5fd335614d49e156cf937a26ec3e2912323ee5d8c9218949251226c49698fab21a64b0c962949d06ee580c0fc89a107525b3acb5c9bb0f8a41448e688b32cf254342d484db21d13ba60df94cb2fd542be4dd89ab135241040bb817b239a490c77a89bd037e252496999712589592e4dd88432c955b9e85893791b7a4d94cd796e7215d67de4dd884b116247da9a3d40d0fba5272c81c9a92e8e640cc1c9321134e26ac0d889a327da06fc4de94cb268e50349e299f70fba43bcbf588d1293a3ba4cb5890d134205dc9449653215658f41e7839d294a42ea9a3d7471352640cc1c9321268e269acfbce27216a5d1c4d589a90362640cc1c93ed037e422c70c94612642268c4de94cb281a4f143ee90ef293a67dc9db8ee92e6259e42d1845b249a26c487695e09dd34edc51889a7134626f44a495c512a26794957924d10fa43ec2d285a327e23e449eb59f7ae8e26ac4d481b1134258f4658990330724c846288c391776269c9f681bf137a56446dc8dfb02ee5cc41ce94f717d6428ccfb9741128567de63d928d29f626a4a6f9493163a268c9489395212e2eb45e18be3331631249bd9165224e42648429179214a31149be912b334233ec9b5831b298226c4680979b08b65854ca792e31691640eba389ab135206c4c8199f71dd2269c0a281bd264258348e5814101aa268c4d481b1250e491c4d8940d2d6a40d2774c9a333ee640cba389ab135206c4774904f2396035c06a940d278a3dec8779035029e) (q (ReplayFast.packedGroup 6 0x26ec944986f2d5a5cd2c37d8dd2a5962de726952d109e26ec2dd928910ee62dc81c807f00ea6614ca289a32942676480298d11fd25754c3758b7935626a4726952d109e26ecc5b89b310a226c482289a3036216ecc7e94a131a264ec4de81bf2b5563f642789bb251263f4c6fd3d72f42132cb6a98df129962de726952d109e26ec4d189ab0b7616b4944876531ba5044a5087b92e6a6764c68839d073e43b44a68fab32f662dc79e9944b16f26a40de98b69e5f3cbc93353eba7d626ea726d52d135206c472689bb109e44b44d38145134626ec3e298cd330a4102896c9a9036244b4726952d1376213c783862d31ea268ac88c25d072963d64dd87c5330a63d43794f07937626ac990977f037e53644d390511379393672689a2a66b4a24427942e9c9b44b4a9689a9036239344d38145264218b4cb09335207201e403f932f13421f1422894591e0d4cd64d4952d1c9a269c0d8814502ee5cc443b89429c9b393499a932f0f8a644299ad335285a54b4726862d225a21dc4d481b12bda05c4ac194570bfa181435e86bf1e564cb4b4097eb8ec24f12af6d52d1c9a5cc49165335aa5a39344d481b1266a5cc40b89583266257b499998d1294263f299ace4d245a54b2a16d52d1c9a48e4c674e4da25a54b443b89a913565dfc0df94cb137a393481c8079265e2684a5087b908a24814ca284db2baa4c4ca1698d111424cd2726d52d0c4626a40d8952d10ee39340b89731273139364d4912d264226ac0d8977f1c9a4edca9681bf29965fac43b958302c24c0422d89b12bc243b4afa92af33ca43ec45f93989c9b54b443b89a92a5a06c40bb973127314c062de95cd251257d4cec9300a25b54b44d49839225a269c0a28e4d00f226844d18e7d1376213c9af98cd2b06603273ece4d134601e44d0845100fe40e44d4912d134e0514c1c81b11cfa62bca2c99611e0f47cc1db92451e363c1ca234e7daa5a21dc4d481b1225a269ca968e4d135606f4b0680b1015e40e44d18079134211449c28145014a3c6c8f494471cfa48f4b989211129939f603a807f1352269c0a281b102d639f4bb88eeb1de23bdc75e942f1fd2528476d98dd241d5dc64d396e51fda5dc477e93e89e0f268c4d393d728b252843e08f0722a226c47418fed062e0e74a1758cdb19a26ea726c9a9036244b44d3814502ee5cc4a968877128565860de9960a25b60e4a96912d207201e44d089a308a2481472689bb109e1f14ba1953c9c9b60e489689a3207201e44d084512a5a21dccf1856d2b9a39344a698d129426612726c917328944b64d1912d137654b44279839135206c43e291f728425cc497985c50cca633c89689bb135206c4a96884f0f8a47dc8ac983933c62684080973125e6491c4d885bd008241048c589bd33ea06fc0a691a701ae0354c6e89b300b607d49e08389070e0e0cb6491ff1c9944b64d19839310654b41c3912d2e8e0794b4598392a5a26a40d8984b2e6205c4ac198cf0bfa5c8ccf486bd0d7e3caca17932d2942543ac25c1e52d16250a896d52d070e26a40d8912d02e25cc4ba381e52d16250a896d74703ca54b44d481b12b0661a4999912d31a25284c7e512d83ca5a2c4a158fd90a226c4b9898d102ee3af414c814f1fd24f5c91a90051f2649baba3d52d070e5d1c4d481b131fa05c41cf839d2e6205ec0a693b7029e44b4c1c952d309652843e099d913625b1422884ff1342461c020858f0b5216741c496c9217647244d98f0503fe3fb4b7e900b2b0d5b16cec90ed0f8226c43dc87c5294260e4a9696c52c420eb47f68fe920164014ae698070b1e436ab62c7af0f721f04a50952d137a43b4c1c838910ee5754ca292c7300e26842c790bb1e0a3fb480590db2b99612e4d481b102e20e7c1ce973102f605340a7952d31ba26ccc2584512d89612ea9698dd136626a40d8906d27ae48d4bd090ef0ed213a4a06984b137a580c43b894d25a63eac86393f9258e0eac1d689a11fda016c7859698b097612ca869347098a2684cbc805b32bd5d1e4d481b12a5a63f44d581d92d1605c4b989398b1fb60e4ac190e72b0660e4a9698fd073a04044d0935f08a250bca509746abeb06fca6595c52bea26f2c7ed583135660e4a9689a9036263f4a5087c50f826764a1790ed2e6205841cf92f51cae11444d0963d071226a4cbc90bb248a3c14b4b4e57ab06573480594a11cae39544de4e579352587c1d68fed248a39f4a23593babaa64ecca252f58f8226c43d787b9294260e40de81bf299607644de90fb2d165754a11894d1fd616042c795c525ea5734af5845127e226840ff804107124722726c9b1136626a40d88ebb227649147268e57029e3fa4ae393c925e23b6c74794449caf3c6ca238fed1d1e395c94a5747aa5a26acac198392b9a572c91a906d10d2161c2c684df0ede1d844e08fb91f6a43d4b9157ebafd626f2c7ec9ab307254b44d481b107120e0c09e814131fa5834ba3904eb1fb560c06a98dd13664c04228845b2d9226844d88297008263f4b5b81f52b8e44ec9e09431001a004c74953018b7a22ac8365747ab0660e4a9689a9036206fca6581d9137a5d1c228845b134263f498099792fd75facc2558fd80b663744d9530190ee06c4980920701924e648db9731136605dc0a795c6a60306c404c8193248a0e7c98057b99362014c01192952275) (ReplayFast.packedGroup 6 0x21f4a9692f92f024c844a493c5281a5c3c3b587ef0b86591cbef8f4f2cca65bc81c807925055c264d089a333660974765910513624f54b848f47286a48862fa92209cb3114422d89a12db226c2857c9ab2186269cbab8881307265044d19115036a54b443b887d10da463c4899681129250343f587ef2cf249842248459330a548cb8b817720b6181caaa961d9e524cb2726c31b33b25a0aca0c9ab21865d5ca96918f12264962b4dd15506f25d34cec9984aeaf5d5c4d15635a9ee3fb4cae90a2b04b269c4de83af073e0e74b5792c52c6247ccba694a130495d5e4d597572efe430c4d381c3137a40fca965757b07226ac0da90c3134e54b4bab81d92c6a63bc930969b02f265044d05635836a63bca9696df2186269cb4099852c6a05daca0c6050bb64b949388451275e43e42e389b12bc23f549d494b71f82252ab1ac947207e5034969949d2c695d5e4d5904f2756251a861d0c30c3e5d5abbdc5c126ba531c0c29418aeaf430cc1c89ab2efe5d5c43b977aa5b70e3cb4292daaef744544d19839110259a451889b3234a26c422d991b2ef61702babc9ab036a54b4b6f906b134201e4bab98ef02e15d5e86198392a5a5b7c83589a10c4603dc080952d13465ab481f9681137a4f148aa90ef071a5d5c18d99411365430ea9690c30d661bca861c9ab036a430c9f28e4d2d8f2204b6355ada45e43fa835c9a308a241ac26599449c9b26ac0da89a32a5a5b7c72698ef2d3605c44d0903908a26512835c9a308a2516a726d52d135606d486189a32efe4be4ac185fd25ca18142ec85cd0bb639344d0807901ee0404c778177276e060c83595eb2b9a26844d1845b1362010422c807902ee40cc873968131ba53b44d9928503ea5b24a8c825d31324f0414b85351ce23fa4ae395ad278d41ae4d190e72d0241ac22d89b112865ad4b0e90aea0d716f483690f921de589c9f450c39356430c440968b2d8f268c06a80d7136644540da887710fa21b487f95231cb6560c2b6856124c24ebcb6389a1073a26c405980b103ea3a2c12e817b2e3e41aca188e8d1cb25522861d0c31356268ca9681b531de5a6c93089a10c0a176c72650c39346560ca9686050bb639344d080f7020226aca9696df0c0a176c72689a100f2439cc7796812186076430285cd0bfa3cac4a3903f278a503496989bd1e763dec8aa92850fe64fe2861c9ab036a05dc9db904f25f2060c4a1961d27d243b4cf292af117e49bab0ec8b121fe5872726c45124e2171c87f8fc1128562de9ee940ca8b7516cb6a57dd90fa21b487f9522a38b4714487927aaa5b54b443b89a313525f74c5b89a7036254b472690c3307626ec81c98af26fe11444d0583b93761f144d48145259e49d48209583236260ec8fb8627108e5682861d7dd1c9a26a4c5b89a726fe2684a9681b1218618b403f99171352269c9bf89a1028a06c4cb094db247a0e74c5a54db934e26a40a280f301f65954a6d91b0b22f26a44d3937f134205140d8983932c2645c91e839d316b26a4c1d99b1253604c4c5a50c3934e26a40a29037259e5cc41ce91b13076189cac2929b336262d609b9654afbb3934c5b89a7135205140d889ab2c1a4c840de97dd137662d405291e92422430cc06894ca18726ec3e289a90362269c0de98b520724f0c03f814502d6047c8619151248622ccbb958b59376269c0a292752082047cc5a57dd9352269c99089ab036258340de937f13420514bee903900fe029478d9917247a0e7491f915108a25162c8bc9a7135205140d880fb322d5f764d389a9135606f4990814503624b3c93a839d073e645ac5bc9a3316e5f743e289bb1c9a52843e089b1064a50bca969731245962debee87c51c9a52843e089b1314643b43dc89a9135662dcc1c93212efe532c0df90fb0b4e508ac5bc9a9036239344d598b7037e56aac5bce4d2fba1f044d898b70f8a26eca508325285e5cc4c6f89b3208a54b443b87af0f7226f4aea926f258e114490258df935206c4a968e4d135621dc3b288af129242dc0df941112aa26f2beed52d2fba189c4d481b11c9a54b4bee983910ee637cb9898b713565ed4bbf89a1299606fc4de9051063a11447e957ddaa5a21dcbee89a90362637cb988e4d2f6a2684c5b86f3233a508433496d72e094676c6f952d1c9a62dcb9897dd233a22cc37986bf0d7a26a40d897b51342462c84f903933564f0a934c9b30eca49a4406519d863a3af437986bf0d7a26a4a659195137a06c4bda89a13362462c84f903900fe01d49eb8fe9089e0fbc8ce509f83625ed44d081712b0617f4237847929da27028c5c4e3088e48d2beed8b71c9a54b44d481b113565f748c589bd037e56aabeece4d1352637cbee88b311ea26ac0d8909f26425dfca6581bf1dd243ec81c93c2a13f04fc4d557ddb1be5cc4726831d27d243b44d589a903625ed44d097dd2efe532c0df909eafbb393409f89aab1bf4f14726952d31ba26cc3b489b1208a21dc22898dea4d3268c9348fa92fb946764d481b11d7a4914a87919d288967be3e29734afbb622c93797dcb0df63744d958b7a5123934a96884f0b7626ecc5b986f207201fc03a9985328a48144d187b933de6762c37d52d10ee61bac6fd8df134561bea96884f137661bca5098d1128561be726952d10a226c44d1986f136641142dd89a9036263f2c37d52d109e))) (q (ReplayFast.packedGroup 6 0x514cc681bb2caa417c95392432e62627293ac9a7037649d4731903932c216dc9eb565b9346596cc0898172d12663488886b922d226f2888c9a3302e663486c916922223c3478992daa22326f407c89a101f603cc3e293492a020c2cc57906d1d9643bc8889264a2d303ec07987c507ba4b2c877906cb02366344d196892cb603e44d080fb2b06269c3e286272362604437989bd0d6e52a443b9349247e18142fe83bb22d2176c23c968d2e2e111c27392e8acb7268c3e2998d0376596ccc28170acb75a241fd998cad13269ccc681bb2d1226a40a2965b267a6552b2dd98d074a65564d3968913520514caa965b331a06ecc0b8fdf247206f4a1f5689b2aa03e44d095832cb6268c4d387c5331a06ecc0b9689316e5b744de9981068e26cca80848527ba5032c5bc9a3302e1f1407c89a101e6560ccc681bb334a670c1a389b32a021214c5b59a5b34a102ab44c9a332aa03eccc697310736490c30f9688b2ab268c4d387c5331a06eccaa89a9330a49d2caac9a30f8a66340dd9955330a05c2caac9a3331a5cc41cd83a32486187cb44d0bf2d121bcc4de92f932a9596e4d189a70f8a66340dd91e32cb603ec31390fd13520514cb0983b08164cf4cb2583b934e66340dd8877073605acc1d50fd90ee189c07c89a101e6560c87e90bf0de6181497c85db21064d04ce1840aacb7268c4d387c5331a06ecb2d89a924ea051491e903900fe5cc41cd93d70b6e6584a32565b93461f14cc681bb2cb666140b8565b93466634b98839b0746490c31390fd23621bcc4de92f92f66434a7efc0fb32ca4a6c9a18fdf254e04841c858b9ae620e6cc5c59a5a1d66692cc0c40b21d666964d883212d053b9e87791aeaa5b44e44d9598db31a187ca96568da10653b2a96d98d2a5a5a3477395830de6181434489469dcf3b9ccd289a333021f140da998502e16696cd29980a4470e241c19218ad1b6634b46911510ee488c09f888113663fc4acc89b0ac9f187c85f5223b302268c3e299852d1a54b4cc089a310ee445491189bd3066269c3e28ee72c9e596c18a91552b3a4f12bcad7952f523d2c9108f4eacb742fcc1c9682a367403c95d564f81e6593a773d9812d1a3b9c19089b10f7e52b2773d98d0c3e5cc488f89b333025a3477391b3222a21dcba0965b293d46cecc6973124013f162fe86011f8a445a773d68d027e42facc0d68d13760c74cc6861f137666049f4952d331a4a743795981b302187ccc6598193760e74cc08ee723665a34a96998d110221dc4d9910f3066457c83489bd253a48e4bd95981a3665a344dd8877222a63a4cc04ee7ad1a04fcc1c89bb2a5a663477393e9253a50ea773c9a313760e74b4691b3027e60e4a96998d3066457c83489bd253a48e4cec97b32b3a4f128d9d98d0c3e5a344dd831d236654b4cc69069253a63bc9f451b3934626eca9691b32d1a0c74cbb81b52f6a2684b6f8ee7134e516c26599b4a36763bc4dd50c380f2487acc6c9ab036a5a34cc68877027e445486194d91346220499789b32b3226c4c8d91b3295a04a40b8598daa5a430ccc689ab2d1a06d4b6f915b2f6a2684cc189a7215e5dfc9d58946a15f26ac09f968ca2b75cc44a15983a9b2516acc6c8b31285430e4dd89ab13465a34861911510ee04fc44096e113660c7412e89b10f825a0a861d0c3134e6634bc08946b31b5a3409f89aa9dcf26ecc77903f1dce4fa2861c9bb13565a34861911510ee63a4cc0c13f222a22044d995993301430ea9689ab2d1a5b7c0da89432e625ed483589a0a8b7268ca2d8a1f31155a36a96968d21864304c19862d3319430e86189bb2d1a5364cc289a3036a54b430f96a53306213c43b98cd22b622c4ac197f4b3c726ac0e1977ead1b268cb4686232a5a21dc86189bb109e26ac0da87c533c663344d09731116201e4bfa958302e15a364d5968d134e42bc86189bb29b2268c99781b52a5a578c88a951b31b26624bbf96532cca24d497c96692f8e507aa8dc9bb13465364a8d8881326650349e28f7b134e4cbc0da983903b2563cb989041126a498492394e5222e5474aaa8f370a663eb47949991293a514ca3a8776ab1f50349e28f7b134e448c4a4916b2ec655147cf92d321b641e4ac788ed1e6e5224cc855e3935626ec4a189472e6222c49d595e327da60e4bfa568da18626ec4d594d9278a43bccfb964b13464cbc0da952d3266445c87f8fef21b618f4b468f41137a473436695bb2a825f7a7a0c88113664454cfb964b1fde3ffc87f89bb13463d04c1c8e5b22525fccbea90cb13420404b4a568d9356250c81f96df2e4622cc4de926f2efe5b74b4650afa15e3d0c4d350afa18626eca9689ab2d16250c45889a30f8a592c8575935b26a26f2857c9ab036a4f94c1c99da9e8726ac7a193ab209d430e86190af331a18b4a2a989f036a5d5c85790c3331a18b4a9689a710ee498430292e50bb217342ed95eb207e26f41d781c31346515c7f893310d6e1a244d8932d1296578447e94ecb13f5cc40da9757215e430ccc6862d2a5a269c43b989f2b0a07bc4d186f30d1266c44d0807932fd5d5e85790c3331a18b4bab9454b2830e1c9f45757a18642bccc6952d134e076c43b8947207e4b4c4de83af06fa434a857c9ab2186269c857977f038626f4bab89a3328221dcb409115110226cc8d289b132da116cb3481b524c2) (q (ReplayFast.packedGroup 6 0x49a6203998cb34b268ccc6839b2e6247044d887c52682212c427912322d60e8c4de99a5307216d493489a7317244541a3833d1366188430c93d72f4248d4836940d09be138c877875d215627048b9836708ea43d47ff90f924765024a038f91326162e64d187c5331a4d04cd298392a5641b2934d9a5307226f430f99e2b34b26f44d1998d07365cc43e29123074a06eccfa99a524d226a40df83e132964b0cb01940ca4d3663420289a3331a0e6cc199731238267d4cd287c52682212c8b59269317226c2cd2c9a7137a268c3e2932f331a0e6cb989341109e490c1d181bb03865d34962915507ee64f2934c9bd13461f148d6932f331a4d0442797310736490c1d283a303760fe42019269327a5c3ca0689ab22aa0764863974d2c061f8483581532c7226828d6d98d037646b4cd289ab134666341cd97310f8a4d048b581bb2c1e47344d3968b2c1a26a4a9491d3068e26cc9318fc4a3a754a44d187c5331a0e6cb98916b2682212c0dd960f239a269ccd289ab2c1a26a4b4591c11362474c9828fc513421224b6c51d39352445c0dd91d300f266c44d051d3a3a640cc7e25529880e6632cb0c4891f89583ecd2998d137a583c8d489a8ac1f663420289a3331a0e6cc199731238266943e2916b2682212c0dd89bd2c1e269ccb098b913616586203998cb173445c72996d91cb22684bf999b09ca72204ca48e52ac1f583c4d559a58c3e66344d187c5334a62e44d3926930664cbc1cd9731238226c49a0884b2486448c1d283a30376568c4d49961028a5154b53968b02f64a1c8f985c708a22684020952921c617f4764d2631cb154a68e9952900463afc7649134b34b187c4de89a30f8a4cbcb98998d0736490c1d181bb334a26a41f099f5037e4b14cb8814d02f56696cc681bb134626f43e2932f2682213cb98839b24860e8ca2a96a5134e070cba69155258a0fdcc9e5269934666341cd97310f8a4d048918403281a5c3cc1c926912c21bca934c9a30f8a66349a084032e1e60e4a06884f327a0e6cb9883f924860e941d181bb137a49a40ed90c72c06652cb52969aa4d3268c3e2998d2682100cb87983928a959664d396591fdd5c4675396052bcd596ec508fe8b31f494496255d3837605dc9db92f9081643640ca968b22a65624ae95353a0364b449a959a98a42149c9965833b31a06ecc1989a9335267d409f998f2efe596c0ca971102ed596e4d1965b0f8a66340dd99a933ea5ed44d09269328e136cc1999a5137a646c4d9911b31a5663e30f998eb2370b0c1a3840ab31f596c4d187c5306666a4cfa9269334a663c4de59a5827e66340dd89a907c206fccd2834332360cf44d896b522e667ac0a697e2a4d366340dd99a933ea5ed44d098331352268cb2d87c524d243641f089bd232a21dc927813f2efe651ca65928109be136c445918aa49f6634c1989a924d243640dd99f513461f14927928111424f128c5c7c5231626f4468927f3122224444794d71d9648248825195acb66634c1989a924d20f848ca89bca4134f5c22789c12412211c45c890ca4d3268c3e2998d23c606eccd497b51342596c2058877068e26cc3e2911b24d166a6c1989a91346596ccc681bb2e620e6c1d19243239a26f41f099a9037e548496297fb014a40dacd4d98d0376268cb2d98330f8a5cc41cd9243239a26a44de83e1074a26aca1f89bd2472607cca59603281960ce4d1965b0f8a66340dd9833027e66a4bda89a12d125d844d98485281a4f14aae90ef13620c841c5838d06864cbc4d0817702e239fcac19155137a11449ee5761ad1266340dd89a32cb660cccd4813f0f8a0b0c1a3840b2e2205dc0b88e7f01f6496c87793c4ad1366340dd89a32cb660cccd497b5134204fc3e296892efe651c8c597610332137c86c8877129e4f14a06950f11661dbcb8b91092df566a6cc681bb1346596cc19813f0f8a5cc41cd83a3295a4d048e689bd335246ac4d99655134201e407c817b2e1e0cf48e089b120da00f487798f702595956c19813f328e462c24284df2e1e4f1488a87670eba5c5c2d985b90c0546aecd489a3331a0e6cb2d9731306604fc1a39599238226c2cd4c9a3331a1f144279340b2375c1cc8d57e7852e0f6aca3d235143e4f0ab44c6272d49596eb2d96891356269c4d187c5331a06ecca397b513425f9cac1979f027e26f4cd489b3090a503476591ab13620c84b2a83ff2d055956cd49975136566a6b4489ab331a06ec4d3979f137a66a497c813f2fce03ec07999472f6a2684b2d90d913461f141a3965513620c84acc825d072a224c93295012f395956cc68347137a1f14773954b24b548fe3e29346a4eb3c6490757e7b31a06ecca389a30f8a4cbc0b85947acb60feccc651c190a66332a78d4f12381596eb4489ab134e66340dd965b135258349908145037a47a4ca380a5013205ec0bb811f074a4a9c7f45761a3c6102c85e9760acb7596c07c89a12d12269c4d1998d03765e7c4de87c5268d596e4d187c5331a06ecb2d932f02e1596eb4489ab134e268c3e2998d03765cc41cd965b335204fc99798cd10a6210c2dc85b3109605ec94489b1222e41b40bf90ef2a5604b4ba08347007a180cbf389b2acb766344d187c5109e4d02bd2c34d2f495a264d389a30f8a6634b44965b13520fa41f3927501e603ec91f9239037a50fa91fc9a7247e) (ReplayFast.packedGroup 6 0x4b3c4d389bd07c206fc1a1911529ca5c34ca599f72d6a4f14a70875d0ece5b8c94496cf0b8e11444d092c90082642c8aa92c527f23c14b0181fb22755b8e9389421134243b4b71570d934e26f43e2999713424b248aa92c52e1a490ca108fc12fe9481ecc681bb334a4982858d98d334a06ec93089bd134660cc3e2932f33ea663491f834713660cf41a19115334a06ec92385fd136240cc24490b12606439c0bb990b22aa0eac1ed8299052e503490392991cde4f1ca8b83fd2d6a45cc0ec99dea53326f4b018fe907be4fd2903c489206606ec931920705764a62858d23f222a26a44d198330f8a5394858884b296d46d63a093c4a16348fc4d4983313461f14a729115216247da991c297264548fec19923f10a626c4425884f108646d4cc681bb334a268c3e2932f2872473496789a711a2414ccb596c724c24c0c9a389a12de250343f587ef2db664f49e291550ece397436b907e9cbb53843b39284b2d766340dd99a513461f1499792cf134e05dc9db996aa47f46d4cc681bb334a268cc1987c5265e50e48e692cf134e23448299051121a59e4930940d089211642e291890fd61fbc4e0858f2c2e5b1c87a8604a39b473442989b11352210c4259117236a50e44d489131346568c3e2932f334a66340dd926102ee4edca0f92f92efe66e44d9923f058639728e6c9a9134660cc3e2932f236a6694cc681bb24c205dc2de93b708921164a0687eb0fde5c5cc9fc9a912261814a0f894112c22432829d43913461f1499791b5334a66340dd90532512212c42989b1327e23dc9308177239a26a496789a72dd24f949f192f92ba667948bd95c5112e4a02b74d98d037666944d187c5265e47344d492cf134e5ba48da51cdb34a66340dd943924c2414c42588432d1652dac9fd98d0376268ccd291b50f8a4cbca1c993f259e269c8e68ee9259e5ba44d3593fa0a6212c421998d334a50e44d187c5265e26a4b4581bb02e2560ca5b5053a872268c3e2932f236a6694cc681bb02ee414c4d48145134e23444868145327e3ba677493e2a0a760cc4d199a5331a06eca1c905324c216f422c92471362171487387c5265e05dc8da968b2b4617f49f293e32066574c16182bb058226cca0693c50eba122423a87ef240e4a2c73789a71fd20604bf35053b31a06ec4d187c5334a46d4a1c968b265e414cabe91f7134e05c4ac18177028a42c44d4543993461f1499791b5334a66340dd89ab287249440bb507fa9c2269ccd2998d0376629c4d0807902ee4edc83f95b3249a54dc94559978ada12142fe51b5b34a268c3e2998d037626f4cfa91b52512214c4d8999713520f840df840b32960aec160917b1fd250349e296b506ce0b44c8f9712b32f60cccc681bb134666944de99f5236a212c42199970f8a3d9420597d51102676c72957d59096210c88b88531362213c94489b32db2396412e97d513424c7c1c992193362076420681f32fe65a6a7b2c85313624a2499781bb058645ec9e289b324c205c40bb8e7f22aa5bc44d084850bfa21b43a18f6521f146d68da9833134649c44d087c5265e26f4cd2998d037649840b89303248e16f48738101136245548bd8e5932ea3b1a8bdd5171d8f5ad41c951b5b066268c93889a10f8a4cbc4de99a5331a06eca1090ed236a0f84964840b21d667d44d881bf2de24b128dad98d037660cc4d187c523ee66944d488b112824984bfa50b1916252daccbc9a30f8a4cbc4de99a5331a06ecccb884f10a626c485883e13236102c4d982bb058267d4c9e96b5281a4f140df83672e26469c9309303236a4554b7889a0ae2766340dd99a5323626ccc1988531096210c94489bd13461f14b89994b1fd2580c89990c71d8e42ec8bd57139102445cca497f51f8a436c3a09406a16366344d189a928aa5a2cccb884b1086445c42989b10f8a4cbc0dd90b12e26268476496d8a1636634a2a968b332e0b0c4d98ec99352210c425998d0376676c7295997934660cc3e2932f137a6694cc681bb24e22684ccb83e12592102ca8b90eb33ea4f144d881bf21de5bc4962915521da0e4c18d9420b32f60cc4d1927113421f1499789bd334a66340dd94552d16665c93081712606491c2de85fd21ce04048aa89b12d6a0e4c8f18ec8b32f6634cd29833134626a4a2a968b0f8a4cbc0dd91f711625fd4ac18170a5bb340c63c8c39213226a4be69031189245d48bc937b22ca449c83e94fb17c24294622937d2256668467d8d1326ae42d48469993175a2f0cc0a979119ee3d8468797112c0a4b74cd1973f1a164a7cccb900ea6d33fb41848392ad67340ca7d9367189242649bd937122f22f848528c4526fa4db4893907d18f244accd08cfb1a264d5c4d8908d219e2eb45e198152f2233dcb598d0f2e2236a46d596051a5a668c16a973f011e5d648bb9355210e49dc95d949726d234a485899af215a4de49b28dbeae2715b4b898608b34b663420289a30f8a66349a099a530725c3acd2d98d080a268ccc6839b2e6266948e689a730661f148d6932f238226c49a0884b109e490c89194ad074606eca2a80d701aa49a44d481bd028a5a9c82e974d23e64a1cae78e4f0b8e50343f5895f12c21fbc3799321027a26fc7f98095265a511c2e88ff8a4d3268c3e2940d134666341cd9731238226c43e29341334a49a48b5884b0fba52744d08e532db1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f12bcad139136626a44de97952e1250344b3839327963a5c1b650ebb31a66944dd839b03764c0c0bb817124c22facc67942f29423af49f4990d1776386461c909905860aec16090eb33e226cc69999a31fd226c46819493029e052473589a918f2269c6288b0713462c74be69085251a664c81894fb175a31245f08bc326f64294c0a9165188a40349be912b202e405483e8cfb1a264d5cc798cb12f2233dc6878d2d2eb26784bd29839269a3bc4b1357a5b1e632c494697cd1b722fac6fd8bbb18725e94c1a94f711025cfc2fe8489236a2d2468e9177210e4d5469392bb292a525ca4799af26ca42b46de8dbb26ee457496c9352b3c342d484592a508360eaccf05835a3c21144ccb8fbf30695e9680396f113421144ccb98358b8e21b487f58cfb31a66944dd839b285e5284cc2998d037666944dd839b10ee188c930942f2942478c9f490ed1d7a64340b8817726064edcc6789ab134660d44d3986f13620a64bd28fe9200a3c144d4922327da41ac97c89a1255e4934080926f0b1e65343b293c4b29b26ccc298fed075626f4ca694b69e0b40144d1986f136252848f190ed01320fa4c6e840b13663bc4c298fed07563c14b7589a103ea487c97199f1008244ea911d005134e663443b91e320d62684c6e86230bfa40cc4d981f5244561be22d88510b795e964d1814f1cde26a42fe9033278e14d4302950f27861734c445835b31a66944dd839b285e06ec981817702e221dc31192612942478c75e93e902920ed42fe98351fd25e944d0810130de3fb2bd2d033332e12044d993c730a63b7cbd28fecb06b528414c92571361633ecc681bb334a26ec1cd817710ee188c930942f29424fa4c8689a32b46269c2fe98cf0c0a1afcc1a86bd1e565fac99655a3875e05144de95a313516436cd289bb063a6634cd289bb07365cd4cc2998d334a26ec1cd81bb02e24c0c09380fb321a188cb50590db31a66944dd839b037605c407d81272b064c0c9f497352f6a26844d18451321a48fcb8d89b3137a12149ee940cb21b6634cd289bb073606ec0b8812702ee4fa4bda89a1321a5dfc0c09833134e4d26802906ab21b66340dd99a513760e6c43b973523c605dc9db81712b0650bc75e93e92f6a26848d88ff12df226c414c85fd20664f1c7379245321a3fa2c37d86f30a70d04c29590dab060e6c0dd959f0bfa40cc9e3809d1dbe102cc86934907560ed44de8f97134d60cecc699a513760e6c0dd8877063a5cd48f1958313760c74b9a959f0bfa40cc9e38e6f2d7e495c4d8572ba22a102cb9599f10725653645f994cae370eacb8d523f93760c74c8d93e92e56443acd2d98d0376268c3e299a5247e60e4c19932f2f9626f430f89ab2642269c0bb977f11a24edc97c924d0b4a168cb3c890caf9748fcc1c98330c3e5f2c4d55833a47e28c44d4923f30726694c1989a30f8a66340dd94b12afa4cbc30f89ab02ee5dfc9db92f92cb24454a0687eb0fde65b49eb92352c826532cb6c3471366445430c862108924cb4b8b84750bfd5966310862330721f14b2c996d2d065574b3f596d935226cc16191a51cb2244c4d892352f7e507c8a9996d1e463d44b8b557da96248fc30f998d307226ac4d187c503764cbcabe99a502ee5dfc9db940d25f260247cd98cd12a2212cb3954b1a47e60e4cd289a30f8a66340dd89bd29624cbc981862333ee0d0c19e9155298267c41c659f7a47e60e430f977f331a06ec31199a5134667dc3e292db0832541c72689b0b3ef26ccc8d841525b552c64de89a9247e60e44d187c5331a52c488a8347068626cc311861f0c421864cf189a72c9667dc42585b5222e48d427184df21560d9c8aa8fff21f248ec48c9406b3ef268c4de923f30726634a58861f33c6269c30c8347136644543e2940d23ee24dccfb875d278952c64de923f307260cc4d187c5331a188c30f861933c6269cb259659284247dca58893713625a14b5a934d062645547ff940d278a3deca1b99f79352592ccfb9117284223648fb90b12e0a1b2c2ff961d2df542c6b2589a933ee22cc85891170c7e54bcb7d543790fa21b47f75659b07254ac83650b1ac9667dcb39523fb34a60cc4d187c5331a06ec91f834713664cbc8589659259e269c468926102ee4edca1b847f08ea50343f587ef251641449425437b31a06ec91f9115334a49842fe50518dae5062c9fd2df16926482b2cd0b1134660cc3e2932f331a48fc1a389b3222a66940dd89a92cb24c0c930990b0bfa402423f940d0fd61fbcc9f884b296d4c8e9918149076a3fa414c83dab27f06ec9308177276e26a42de84492e2e64fab2cc9a30f8a4cbccc699a503765964ac18170acb360cc4d187c5216255f4cc6923f135244541a389b3037617f423f84752cb246d4828884b296d41463e2940d0fde1facabe89a9265e4144a1085bd0b8a47dc4d3896112a2257c224932d2cca5c5c2bf9437280e3fbc45c972122123cfc9e15659b31a48fc1a389b3091240cc4d187c5216255f44d4932f33ea0d0c88a81bb281a46d43f5896b12c6256c4b494211f36212c88b94071fde59647ff81c32cca642c8aa94370776584c1fe93c72cf216a47fc99a8a163268c3e2932f33ea48fccd2998d037626f485881bf07c2481c98199dea40f663491f83471366268c3e299f53066669499790b1240e503492389b10376) (q (ReplayFast.packedGroup 6 0x652abcdcbd517a65e6cb9b58cfb31a263c4dd897d137a5d241d698cf331a265c658898f137625f44de9749075e314461c89a7251a26ac4c9813f177653ec5f5936718924decbe68be1214a31149be936d224e42649b891792f86268cb98894512323b44681907d1362246c0a0813d073e0eb4cd19493252243b40da90b51c32389cc9a968701aa02e48358db9163a2d24cc9939522166114849999d1b5236accee96051786310420b87fd0ffe1fcc3f6973f271e3a2c8b1936f333626cc69999a12f2233ec67b900f1a26343c685995726c6112422c94dd29ea4a2cb8b86c928321814ac19674b2af26cc09f89a7328a3e4491a93f32762138c796847f13824a2c364992b32ae5062b43d98d132e32c44c789bb12fa26f4ba483af18a230e44d3928d1356264c09f8bbb29f62fac9b38c4926f65f345f090a5188a4df49b6912721324dc48bc97c313465cc44a289191da2340c83e89b1028204f41cf83ad3346524c1e290b51c32389cc9a91a7209e31e40e48419083a5a1c8958e8b1b52096ccd089b31a6636e467d99971a26268481d93572046425c5d68bc3302a5e4467b8f611a1e346c6968ecf2ff23fa46858cf119ce49dc10c821700a6004c9e04ed188b66692ba4c9a3331a265c4d5898f13760e74be19731036a264c4be89bd23e26764ba4977f27ca678c1c58391037e02cc05889a721de45544d48fff128a246448d983120d6086c10e89a101ee4efaba4d98d131e26ec4cb89ab23e2268c1cf839d036a264c4be89bd027a0504ba4845108b626844d88079052e010476889a9234e06fcb1e80d501665af48aa95cf1fd20e4c10d92b69da366344c789bb073e265c4d591f113465d2422d89b1052e668c22889a1008201e46818459089204fc5dd8141027a36e41ce97c32e6206d44be89bd128a4b4c768928d25225db40df81d929895db6962976d218d5316cc68997196230e45f597cd2062312484c94fb17c24294622937326e245e4a49898f163a664c5d68bc317ba6674620937526da449c83e8c792256668467d8d1326ae268403c89ab2f8606d485a8e191c4e264c4be9935137a413cb0881c918a26054bc88cf71a1e34b4a6299bf2ff24e04685902119e24b7c6748ce7213a082c81d929ea98b36a46d584210fe61fb41c9971704365922ba4d98d132e5d244d589a9131e26ec4be89bd234e06d4b98839d2f8606fc05395a325a62512959cda91b566774b0282d30996053ca2692b313414a1e0a2866f250e5772ad1d7fb25895d26cc68997135604fc4c789bb23e25f0cb9881b512fa251496989191da266944d882972e92633e03c80751342571cc5389b2ae9366344c789bb073a265c4d597c3134604fcb988945123225f40da92d31da266946818cb118722facbe6903118922eec94694fb17c24294622937323e22c74948891b33b24b8c5a4910b333a31049ba936d224e0e7c4d8829733464e54c3b909d25be4e349b799a119f6344c84c937122f241f46dc94e303b241ac96290c713425db607b8ecd2eda05eaa71d98d132e26acbe1898f137606d465890b51c32389c4c9897d326a26f461c91a7209e584463c8c5127124084bc8938119ee66fc6d48dab08421fcc3f683931d1648d410d821d1366138cb2494e32e2d3b464dd91f1137a269c0e18ed121a644cc8f79748b34b66942b7856121fe4ebcbdf59a58b7a4b949d759f1a94267c2cc6d98d334a26ec1cd81bb319e49844d18307063626c4ad18347321626cca629302ab4766944dd98cf2b46188c18d89b1331a06ecc1c89a307365a048e5845b29d640e49eb54eb93460e6cb4083112606496c87793c4ab47268ccc681bb334a26ec1cd98cf24c2439ac26c14930994c3e98789b0b19f6634cd289bb073650bca509985319e6634cd289bb073650bca5093e903764c0cad1983920da43bc9a694eb0719568ead189a721d666340dd99a513760e6c0bb9261285e52844d196c7321a39bc2fe9033278e122429a90e31cb24f5ac86d5a3134e268c875998d334a26ec1cd81bb260605dca1794a127d243b475e990d28aa430cc8583ab137a671c80082992a2a26c422d97a0b38f268cad189a7334a26eccc6839b27d206ec98198cf321a3af4a1790ed02ee43aca2a90c332160eac4de99c7068e26cc77f817124c25284bc689a133e20e3409e81412a5a46dc92290d7278e035401097b8aa5b6634cd289bb07363fa41f481bb2395430e4d194a1331a66944dd839b0376102c1f4819b07c23fa44de978d20020a644d099511362430ca9656c7b21a66944dd96c733e95156ad189a721d666340dd99a513760e6c0bb93b726064984a1794a11d7a4fa4c8694552d8e17f48198edf05323ab44d8906d2a0e43bcb8392189dbf40cc4d199a5137666347f490051dbe122497190e31cb13b7e1cd81bb278e3b7c816840b1f2e648cc85513993660d1cb6c56c7ad8e5a2a8e5d91b2a59568ecc681bb334a26ec1cd817727d20604ad198390c3e4fb2ad1d98d037666944dd839b02ee05148759303319e4fa41da990b08160ebc0c08149276e05c4930942f29423af4ad1977f239644e41f28edb1fda040477b89a1314e67c49e551398736642c20594a121da3fa480082991d5a26c489c8ee32e563fb4ac492749dc726c489c89b31346116c86c8ee32a6a41bc4d083f528da5e542fe939721de) (ReplayFast.packedGroup 6 0xc749448997135625f44de993f2efe678c4d192f9037e4ce44d3845b293616f42df865d0b1e61cc86d593f93760f0c1e59731063626c418e9289135606d44de97c3327e26a40df93392c62268c1f6845b29820534b58903927ad5ac6b5885bcb27f26f44a292d3123258c40e189a71da2268aba4d98d131e265c4be89bd13265d249f49687307266344c789bb12fa26f44cb89ab2e924fa41d78c51134e50bca5083ab1d7a06d44c98cb1216a38647139935027e2fac930993f135206fc6dc998502e205dc73f814f29be0a647f4900507de41ac4d0810122aa0e4c9fc90ef2c06504aa6fcc39251a2eeca7d936718924dec63d9165224e42649b891791352537ca498b1d13464a449ca9097175a2f0c5f190a5188a4df489599a119f64dac4d88d012936116caee961509b616f47ea8581272621349d795052016653c7f68b4902024282c9fd98d132e26ac4c997c3131e26ec4be89bd2e924fa41d78c51134e50bca508ebd196242d470c8e27326a64fc4d88d03330a268c9488299334636e458e81b524c218142ed95892f9a2fac09f8bbb028204f49468c3902e205dc73f99d722aa0e4c745821b043a26ccccb91b71da64f045a480d51ce25814c2259d7a00e040487f99d7134164fe4d581b524c218142ed813f075e269c76889a2ae9366344c789bb132e26ac0da899312fa26f4b98839d2f865d249a6983921de5dfccf18391134606fcc9f89a6ae9366344cb89ab131e26ec1ce97c32e6206d44c9897d137a268cba4977f33c60e2c1c881bf134e43bcc9fd155083226a47ff91f133b26614a0989451f56246483598311342086c10e80f722fa3a340bd5749ae92268ccc6898f13760e741cf9731132e26ac0da8993196242d470c8e2712fa64d44de8c39213204fc09e814117762facc9f83c507560ebc1d689a718a2668c9469291292653ec9b38c4926f64dc48bc96d9135231ec0df979b248a45945f091271b722c748529395188a425c9be8bad22562f0ccd08bdd19f666749b58c41271e4e24bc892b3329601e403a89a126923fa2ca5c9a9137a652c1f783ed1fd23fb4939814f31d5652e4d49245137a26eccdd99f932965114870825d2c0a3c74bd152b3b31a265c6588c3917d62eec94694fb26ce31249bd8c7b22ca449c84c937122f22f848528c4526fa44accd08cfb26d633dc68a93571356263c4be89bd1352469c58e8db901aa4a44be190b51c32389c4c999351362340422d87c12936343c9eb905909d634b495997f9329e342c5a48cf125c65ef44a28f6d122e436ab6cd98d131e26ec4be89bd075e269c4cb89ab2f86251448d96d900f241ac4d056d9b31a265c4d597c3132604fc4c789bb12fa26f41d789a712323b444d890ed036a5b6497c81d908323a2c4d992630bfa15bccf296b0adb366344cb89ab2f86264c09f898f137625f44de83af134e24647688d031362246cbe69291251a0eb4cd18c5121da2fac5dd8141027a06d465890b51c32389cc9a8c39209e2c7406a906b1b722684b6c93cf08921164020976f169261146d48dab2c0a1fcc3f697170c0a1804ac196b1206639c4832576f934e46dc24495830b3a5934b3a868924994f3e58e97cd075e269c948928d18a22fac09f8bbb028204f4ca293cf0ffa1ee46d596d5308a12dc5a453cf963a5f341d789a725224a3462890ed17d604fc5dd8141027a4b8cbd0923516925b5426f98451b5236ac20b87ff0fda3a2ccab593fb31a265c4d5898f13760e74be1839f2e6206d44be89bd23e264fc4d481bf279e4b4c4a2527198f62eec4d494df29264e5484b909b26ce31248498bc317c64294622937322ca449c4d8937d22566684b0a8d01213245d48bc907d099649c4cee884d2edd4f3e9629133337564fecc6898f1376265c4d591f12e92268cbe1839f2e6206d44be894525a660944d88297327e01e403a89a11fd215b498298a72b1226cc12e93cf1dba3b549ec81d9218d64fecc6898f13760e7c4cb89ab23e20e744d1982513620a5ccd18b1d1a0636e4b9897c3128a246c96997cd13262fac09f8bbb028204f40da8cb1216a3864713897d326a26f461c993f03b20354962974d251a4a4483589a12c7603dc628817b02a63a34b02971f308a02d45a4593fa92666344c78997135647c458e8c3917d65f348188c49027e2eec0a0813d036a32c44be89bd2132469cb088c79134e3144842928d25224dec8bc94fb33264e548b28be1175a449c8528bc320fa31145ee937d333a44ac62099a1271e33ec689993f08a2112422c89a100825312c9fd98d132e32c44c789ab12fa26f48d38c79036a58446288c3917d65f3409f8bbb134e4a34a7d8be1214a31149be912b334247c4cec92e3327e538ac12d731331a265c4d597c3128a2464969813f131e26ec1ce81b512fa26f422d8ed1134e070c96298252e9a40e403c959713415d26cc6899712fa26f44c99749319e5a1ebbf84190721633ecc6898f13760e7c4be89bd2e920eb4cd1949313460ebc4d39291251a31441d5839d132e26ac0da8993196242d470c8e27326a30e484c813f17762faca7d936718924dec9b89179319e26a463d91a7037e459405c91271b722c745a49395219e424cc3b8bc317c64d6c852999d188a31049be938f2256666ccd0979119f633dc9b58d152f36427496f9021270266fc6d49605081e))) (q (ReplayFast.packedGroup 6 0x36e46d5961f23e20ebc1d689a718a2668c946949329f6433c9b38bad18922f0c9bd8be326e242948bc8c4526fa4db489389a325221f044d88d0320fa2c749ca987726b66674620938f26de666ccd0979119f633dc6898d0f26ae34b4bfc8d0b19e233a4673821524e20764835900533623fa403a994aa4e326ac82781c9314e57c2afbd749331a264c88a9839260a2d242b68beb132e26ac0a0813d06ee0dfc7769731216a389c4be898f1c3264d465889bd137642dc5dd8c39213257dc938928d29f64d9c62489a308a24a442e3992b0b1a164458e908d219e2eb45e18be3214a31149b9937122f2671406a906b2dee5e846dc8f83324a3144c93939526fa61dc9b6935b224e6674620938f26de666ccd0979119f633dc9b58d15337e66c44d48c7b2702408496f909d17aa2f4cbcd813507564e72cd8c91b12896716cc68997196230e4ba4899317d642dc5dd94fb26ce312484c911530724c145a4908d219e2eb45e18be3214a31149b9937122f215b44d581b5216a389c4be898f1c3264d44de91a72c2226a463c8c51128a67142fe99b12f9a45949be9815208e1a7423c912722565e446818b2f30e241f4cd08cf7272a33ec68a9877213a4b7c81093811b7266fa938d749331a44541bb898f13765cc44cb89ab12fa26f44d381c3075e434c9698944abef5d24cc68993222a60e49828b490ada2fac4c789bb073e3bb44cb89ab036a42d4713897d1c3264d465889bd216e30e44d884572bee4a342de884d108a52dc4d489a3163a4f5ca4d8db9252240e4938928718a157deba4998d136257dc19f84570ada0ddc1bf9839131e26ec1cf8eed132e26ac0da897d137a42dc88a89a703860ebca2191f121a6268c76b98251d725f3c7f491ef053a05ec82f91f324e65d34150921729de3fb4a3585c327aa4024808884d086a606a85bd98d216e25f44de50b7ae92445485b81bb20b25ed44d09703269e678c4d3906b13463e2cadc8343067a0d1c4d984852ac226c419099ef328e6614b77817121de03cc8b955b9932666329a7c9973319416685b84052e9142decc69749222a263c4cb8993137626ac18e81b5027e42dcbcf89a713464164bda973527d22684ca3841920d6443c1c68f83136643bc242934ea0b366344cb89ab036a263c4dd89a32f3e269c18e839f20b201e403a99851342676483583ad2b71416682c998d131e26ec1cf9731132e26ac0da8993027e268cbcf89a7216e06fc4d492f9063a25f4ba4911524ee3c2c786838d21de54ec83589a101f200f4b3a817b025a164492697d92a4e43b43dc98a327ea504c10d96031ce245f293bd059331a263cba48eed2e62265c4d58993036a42dc0df89a9027e4f9406b979f134e072493b89bb063a268407c803d02f604b4742929725963fb4029961f04364efa93bd749222a41ac48d8944a0b366344c789bb073e5cc44cb89ab036a264c09f89a32f3e269c85b81bf13524f9406b92f9063a25f4ba4911513624ce482c9277134203e4b3a946f20160cfc7858f0d13660e343b199cb2a7660c48538fb721da4072a37d98d132e26ac0da898f1376264c09f89a327ca26c499c979f134e416485b81bf13525cc493b89a101f205ecb3a845b246a137c271839f2e923bb406b81c703924be418e897d222a2514c3992d3123651bc7ff8e891d1a3a14c18812d21de1d8c3b5875f00720e344d9971706c61064210959530ba26fca128097047644baa37c9b1134626ec18e989722aa4b2c7f689b328de672a93bd749222a41ac48d8944addf26cc9d887032ddd5c0ecc6813f132e26aa84bc99d027e26aa853d0a723e151be4dd961f0756429e9fa82d105a60a74853946f05415d26cc6974912fa26f2ba4d7490376425c4d19703137649dc9c5998d132e24fc4c9893d33c6269cb4099852cce4c0cb4392892982402c1ee991b136659fc22d94c2ae07263ccc656b19ce25c7a84bd09713765ac49c595e1075a5d240dd9703063650bc14c8fe900ea49dca2289ab24c20ebc4d389a3075660e4cc6893f13265624b918299063606ec930914b02ee4c0cb0a840b07c20f744d48fed0bb6675ab0ac2c3057626cc7f498a71ce22684b7891550726086c10e93c0a12f263ccc65445932e6632b58d38b2e9206ec93b96b113564984c1c89b1331a24fcb9189a308b616f40dd92611356213442294b7269626a40df83e1234e5114053840aad63265ccc65277a71666344c78997132626ec4d5831d027e5a1eb4393e8a7175d24cc6839b131e26ea95dcc79302a5e4467b900f9a06343c696935713622684b8899a31fd25cfc94f909d25be40849c0900f257666fc6948da91b5642cca4b82d5271649dc02980132e3d596e1f0814d029e596ab73cfe9029a6282a4bd4972dcd5bde22899470cde171aab5c9a71f7255aac9fc86f10fe43faba4d98d131e25f44cb8993137626f44d581b52e924a2418e8311063626c4c9f96f730725dfccf189a325f206fc99c89a70c42116ca4d84e309be6614bdf817102ee19742c08e7f30e645541c790ef282660c43ed9784adef64fcba4998d131e26ec4cb89ab036a268c93090e6b27f66344c789bb2e920c6c4d8831d2512265c4d5897d137a5cc4c9f98392efe678c4d181bf2672269c22d89a929365f0cbdf8a31128a246448d90ff2dee49bac9fd98d131e26ecba4831b1362) (q (ReplayFast.packedGroup 6 0x2684622937d2256668467d936b17d66054bc88cf71a2a4d5c95c831b2bfe340cb8899a327e6188430c96d50b461124b4a89b31a664b74a6e94f530e2137cc22941b16921a4c244964cadab263c4dd89930636265c4d5897d137a06fc4d497cd13464a449468b1d038e072485a8e271c3264d465893d72f4248d4b6a92e31f22138c5a498451b5236acc3884210ffe443c9d8847513654fcecc68997196226ac4be89bd131e26ecafb977f037e31e4cf18c51187242dc5dd89a7251a53ec4d481b5163a268c948908d33262eb45e18be3331631249bd9165224e5f345ee90a9188a4df489599a119f65d244c98eed27ca661488a9731336241ac4a2891917d66054bc88cf71a2a57fc6818d0f1a5a0e7c85a8e271c3264d46dc9099210a45e49b593572e22668c95c831b333a31044d080d7038e072497c92a528c24fcc22484592d2a26cc69992dd1a3a346ca6e8e952b0615bc86d900f25763f64754823919d2581481d929f23a13a563028e950b9a61c2b4ad89700b603dcb4a53f3b31a263c4dd839f12fa26f485a8e2713263864c9a8997135657dc6dc8cb12efe06fc63c99e318a230e485b8bbb134e4a34a7d89a9036a2c744d19291211a664c5d68bc317c6662c624937b22ca449cbe68bdd215231149be912b334233ecba493e5330a4454b9899b120d62facc0a979119ee345484c908522f24dac9ab95ff2e22668c68192b90636035c0e381c927ae5e8491a96d525c6137c7c88b49308a36a46d58421059e1fb43ff910f25764ec49f989b32b0611fc796992b250957fecc6898f1376264c61c9749222a42dc85a8e2712fa3864c9a97312bee265c4d581b51b7226f4cf189a718a25dfc0df93e5134626a4cd8906b25720c6c6588c7917764a34a7d8b1d25224234cc98bad17862f8ccc58c4926f6459489397cd17ba42a4622937d2256668467d8beb302a5e4467b8d15213242148bc936b01ae071c0e4839f08b6669497186210c322d24aff91f1052e087ccd1838d06c6108481d8da922ee66faaffc3ad08321074cd1910f1b5257fa95ccbeb1352251448c99b113464a449468b1d132e32c45dd89b108b6526ccd292e309c628c4310861916924ae46d598710ffe1764c18964d0c7a16047939404abef66344c789bb073e5d247769731132e26ac0da90b51c4e264c4be8e19326a32c44de90b71776445461c983906fe0e0409e81412bee268403c916d0ffa52846dc8dab2c3e47c487683af075a668c4d187c10f721ebc4d88d03209e076406a930d135267e4b1e8f0d1fd94c3658e89a725224a346288beb2f9a66c4c22894524de3fac5a4863f260e12dcc038689240a1674b91504f9356469c82789a925f266c4986516dabee268403c9749331a264c4cb89ab070260e44c79731036a25f488a89a322da07649e989a92c7a67ec9698944a7a75d24cc6898f12fa265c4d581b52bee45b40ec89a100f20ddcb989115128a4b4c48c963b21a643b49e9868f0d42403cb9153d3b31a265c6588c392e92264c5f590b71776263c4be89ab137642d47138e19326a06d409e95f7134645b40ec80d51b722c749e9928d29f65f345f090a5188a268403c91152e622514969963b18a24df4948908d33262eb45e18bdd333a31049c7936f33420e7c1bb90d327f23b0ccd1814130722464768838106fe0f1485d8e9920764a7cb4f979119ee427496f90211a064d9c624937326da449c67d8d1321324dc48bc907d21da66c477689bd18f24e04cdf8dab33ba1ffc16787f30fda4aecac180f70c0a43842ec85cd067e4cb4cab59fb937667eccfc59a5b34a24644a253d3934201e4b989115134e58ec9698944a2db268cafb89a100f25d24cc6899307020dfcc1c898f13760e7cb988997135606d485a8e2712fa3864c9a8cb1137a42dc5dd91151872469c8279611135231e497c89a718a2251494689191da265e4cd18b1d22da43b420e8da927a6403c6dc8e94a01f269cac1856f2cea40729e9cdb927a545b6cc68997196226ac4c789bb12fa26f48d38c79036a58446288c392e92264c5f589a92f9a42dc5dd89a7251a53ec5f090a5188a4df489599a1073e57dc4d0838106fe268c88a98392e62251448c8ed132f2668ca499291163a664c5d68bc3302a5e4467b8d03206231249bd9165224e33ec6899099210a45e483e92d300f2050409e83771dda42d47138e19326a4fd46dc93d3136634cc96e8d1b1e1e3b548b6900f06a2560ca3885fd058e498a9e9d98d132e32c4ba4899317d626ac4c789bb12fa26f48d38c39036a584462890b71776269c94689a9073e57dc4d0838106fe268c88a98392e62251448c8ed132f2668ca499291163a664c5d68bc3302a5e4463c97cd29f62f848528c4526fa44accd08d03213242148bc903118924dec8b2912720fa26c4cd88141027a3bb485a8e271c3264d402d93d325c61124a5295832d29529603c9749331a264cc1c90b512fa4a94713898f1c3251846fd89bd222a17f430285d90b9a52948db847b01ee61c49a253d393525f344d0807916924f4c93696b3047e34d274acd3313662facbe6903118924dec8b29127236e17f43028b4908fe173474a55f7ae9266344c98beb132e26ac0a0813d06fe60e44c789bb073e3bb4b9881b5216a389c4be8e19326a32c44de90b71776445461c9099260a2d24afb87fd2942) (ReplayFast.packedGroup 6 0xc6cc90899720e262c4a7e93c321922684cdd856b0c3e67d432c807907361bcc0dd96f1276e196c0be89a701ee5cb44d499c31d4a66ac1ff8409229e4d0acd5c9b5132e4304b4159c3937a670c8cc572d8d721a0ca8bd18f0c0966ee4da89a3331a433483890c12b7a26c4c90899729fa0c6c4a191152d0564864da992113465cc4b405921a18226d4cc689a3219a56f44d8831b116a5cc44cb9071316253f430f99f50de627ccc1892cd1d7a0a6494e99212d6a5a0c1c6833d06860ffc77f99bb1fd964864da998d13464334ade89b120e2265c860831b0c3e1bcc46194fd2d6a5034c909741134e251c8449516a0e326d44d1998d219a265c83898392e5a620c0f0856b335626ec45a87c50cb245aca73968b276e3c44b3559aba0e2268c4da98393106265ccd5968b28f25a041cd8942a8f3663483889a3136a60e4c4190cd132e1bcc2b599ab2d1651e432c97231ece3dbcb9693c327ae3c7c95484592e8a1faca0659ab9346663483889b53072620c2b589970de64334b98968127864f5c7ab99ab128247b4b9193c5281a3cac7b792ed9ef64cb2cd5d98d136a268c4cb907130721bccc4190cd2e625a049e188c30ad65cb4b4597233356251ca0692d325d947964d8803d03ea540a99ac45b136141c64da899733ea06d4c7f577b8eba5042adec9a30f8256f2c90c9a327865ad4ba099aaacff26eca5087c12cfe513a9c6d38f271a314c96f928d324153be4d394ef09e9646607f834529794cbe70c9934aa2f25644de54df8b3a505a95ec9bd0c6e18e495e52b9a572268a82ac3e108154306cc690c1137626d4b36884f20a94306313998d136a268c860856b29be545ca50932ea9bf66344ca862713464334a6f90c10ad664644d8977b20e24cd422889a123ca4ac4b49533590ee4ad4b569334ad272654b49816d285e61d4b6489b2ad2715ac32c93b702fa5a4c1cd9818a0e36634a6f89950c4e41c44d190cd218215ac32c93b7323226c44da986731625dec43b94a105324f0cbba93d72192542c7ab8f1f0cb626cc22c89a1134e60040fa96932c9204040b685fd1e563dbc34196e51382578442794eca18366342b58995331a189c4da8877063a268c86690c129be5dec8d899932e9201e422889a0ae9326c4cc690cd08a25d22cc9d3d7315e5ab4b9a5749b31a19649db89a1208a03e44d9817d0736447a8d8d78b331941c64d189b520e2537cbbd8877132a46c4c7f974912860e6c1c19992aa2f663403c816f13424cd48f05749b31a4ac443b89952e9248b4a8b942ea0e3268c838998d0ad626d4a6f977b10ee26548669919236219644d89867276e0a5c14c923931fe51e49a18f11a5a6253aa3cc6590d065c8a838c9b52ef626548d89867247204fc0f752a99eae26a4954865b1e921b6c83894790db9537ecc6856b1346537c788998d0c4e52fcccb89b0a97f6634a5f831d30613c464d1998d10ee189c302899530ce3dbcc4d90cd0bfa4f5c9e18f351e3e543cba254df8c4e265485f577baef626d2ccbd731116a0c6ca27577b836a46c295cd3c314564812c18d731116a50ba7b0d2a91351664e4a1894f21b2102aba4c40712856636cc689b4a66321449984efba85e3bec99d558dab1a17f2ce1c9bd07c20734ce150b79336213c9a050b5a1da4a74a105935b26a42d2c84d90921694a9695290b4a117422c85a55f78cbe61cc87f4f0fa22a0e4aa1fc6b3287d5cce48889132e655d36ba692c4ae675ccc4d4598db31a3c3c4be89bc9e1f3c3c4dd95f7037642dcba489a3067a0d0cb4099931cf53c3e4c7998cb3274cbc98159e397c2662a930cbad204942deafb84052e9157decc6898f137657dc85b9681134542deafb998d132e26ac0da90b51c4e264c4be898f1c3264d44dd8cb1137a42dc5dd9749222a30e484c926133c65dfc6dc89a718a24be40df89a3163a4a344d48c7925224234a7d9993210a66145d6917902e205dc5e195831de24edc73f8be3331631249bd9165224e39ec805833f1e1e2fac6998d1b302a4294bc88c4526fa44accd08cfb26d63d846d48dab083a1ffc3f095e1306226c495c858108b65dea73dce7b13754986afb998d132e26ac0da90b51c4e264c4be898f1c3264d44dd8cb1137a42dcba4983906fe4fa4a178beb07560ebc93089a718a2665c4d481bf330a36e40b881771de205340a78fed29be3c44786829933d9665ecc6898f137625f44de95f7132e26acba4837f27d20ebc4d390b7307206d493089a321da3af4a1791150c0a176c76889b10532665c35086950d16251480e92af330a22fc9378177200a54c2ccbd98d131e26ecafb899713565d244c9837f285e42dc5dd897d137a42d47138e19326a60e40da926127d20ebc4d3928d1346445430285db1da226c46dc8299163a4a4462883ab17d632c4cc2817102ee3bc473f8fed067e3c3c4d98d331a36665c96e55f7b31a265c4d5897d131e26ec4de9749222a5cc4afb99e32efe4be40df89a313523bb499c87b90f5e26c418d99d921da4c1ccd88fea9ddb66344cb8cb1135625f44de898f137657dcbbf81bf18f2678c6288c39216e2eec4d3928d29f626a40da8b1d13464a448469993175a2f0c5f1998b18924dec8b29127213242148bc93e501ae071c0e492f91b720e7cba48eed2e6242d471389931c3264d488a97cd33622f744a2906b2152)))) (q (q (ReplayFast.packedGroup 6 0x42d68198f08aecb5fa47cf85bb28415d564d199bb134a53447f593c31e8a4ee2bf4d3d7221a48d2ccfc9a30f8a187cccf813f132266ec4d286f3278a503487797e925a63eacbaa893512b222d4acf9764aeab04fc4d18943245a5d5418e9740aecb26f44d187c5132266ec4d2940d24725cc4459987f207212dcc548175223a26a4bb290c727f242d48aa98ab2e1d5fa64a397e924f244544d995992ebe26c2ad4d56d2b523fbab85d70b13655dd64da899727894b2eb988f3322455cbe4d284892e5d3b96c648feca283450477292caaecb4edc0a3814d134e5d94a6750f79f5a3ec488c55798c3e23444d388b5116222cc46788cd2af25cc44c890f7211e42fa87bc8d1134e43b445888b3119e2334abc8145132243dc82f812321da22d44d38145132243dc82f88f111625cc4cdd89a52eea12044d098012fde0404ad75801a11e65c2bbac9a7116a264447888b12e625dd484790beaaf366ec4d289a90d72445c4899578aeeb560c4d390ed028a43dc82f8fe32d1d619e4d291b927bd60668c78942aac7558c4de5875a51a2eecaf34e81911e4a2acaec9b31a6a6572a8fc9a92c12547cc3b8e80ad272cbca9f8b2ca56322cc4a1574591662522954c17513fe05eaa2ec9bb063a5172ceacd111a1e61ec67852d7923e454aaf7c9bb2bde4b5c7f6581f856e102abf8d7f1110262a4c0f89a8b1870d1cc615137857a3fa2c35c9a7028e4a9cc3552a3a54626eac71d8e328313ede9db8178ac733fa4bd89638a99b533486d973d1f6e44dab1cc1532c714d8e9b19934a70f4e049c399d49ccb26ec9e1988b0cd222cc89154d1896e534280cc45b203158964d289a3098a50ecb6693d7278650a479a8f512c49419e7d58fad128e17e48a257d3934611c4c4497d2b2e72614cb955d7ad56575abaac9bb0f8a6622a3cd479134952d64dd91f7307a4c7acb8c61f22854bde9db862f02e9579e84690cf21362f848528c4526fa44accd08bad17862f74cce8c41271e4e24bc88cf7206231249bd9165224e42648ba917919f64dacaad93572bce66fcbeb92f6ae2b3e0cb8e5479a5fa4f82c54d8a902e15236a469076b03f3c443448946a3331ae44bf86f2affb15bcbfe51d78f6213a491a52279faa17f43038fe31f7e4c6a7c6c9a33376544a770c9d702ed58fe799929d24a226a40d9817ca4b306cc91e4f339e66265c4da581db03a511aba9d58320725d4aa1dc9a5098a4f7aa1ed43d2f8617f28b7d16f134966f64d393ab32cd3cce1cd99bb134a5cc479999bd287607944a19259222a58fcb41974121de3b84a148f8d32f612dc4d14ee1873666ec4d292592e62250c79999bd28760794b1f92d3222a0774770839f073a489c35191d72b4a5fec8f49199137a187c92886f2a3af0e6c4da99bd1e665cc44a1911528760794b1f96830f6a26c48d2911f1365489e1cd99bb134a26d492c973112863ccccde943b03ca58fcba090ef28223eac91391152d0626a4346869d25fa475c7c689b127be469424489b2ac7f26d418d89b12c7e0f0c799943b03ba187cc0f86f2a87750ec1e283cb1e6666f4770839b337626941cf839d2e62250c92c90b9222a4b4ca579839027e076c43e947907261bccb8a86c10d6643fc96291331352568ccb89229029a52d4a1493e11fd25d5481990670b8d5c569698f331dc20e744d3918f2a4a5abc35c9714b03f0e6ccdd89a524b24b4cb9889431e663b841cf839d12b226f48c7981f258a1accb0199712ff626a47fe8e6502a6028488e817b09aa50a2a3cd9f1136952beba099f1136950ee1cd97312876447c4d9543b9e663b84a1d81ef2472187c379543bb0720e6ccdd86f32e62250c79999bd10fa04fc44081db222a42e41ce89a31fe2544c4d889a106363a2c0fa825d28765b2485d90330bf6171c2de8f0128623f5478a94aea8770e6ccdd89a524b24b4cb988943222a66f4770839f27be4f84b17983f207213147d8868d1fd626a4801963d2ae24944b1b5571aae226a2cdec8772d5963ce42095eb21b65fb42e34f338c3e42faa88c9a5090654427afcf111ebe46daa45c9a51f0a3e2425b971ca90b3f9c4d2962f27c23ec434e8f31135241ec914892b125a5214a4585e91e6614aa770c9b51dc2187cc794ee18c3e3b841cd9731337a463c4da8997128566f64da8997217d3b8630f8ee10d7226a40d599bc9dc30e6c4bf97311dc226a40d5943a9dc325fcaac54418902130490a51d793521eac8eb87b528825c72aebd7992bad3c5e78b8ee11fd93c4644084890c0166ae4d492fd1fd6246ca1956ab8bba5aaac79c997217e63ccbd5555b99f6556acb3d967134d5b9e4d4929b24825b9a752d3df1e524ee2ce1d8e728513be677c96b9071d63e643b98f8ae5b26ec3e2916ab3eb210c486916b119a463a7ddc9bd1f663ee47dd89872101648630d8ff89f433e547d093c2b10726f4c9a99dd337d539e18e92a2a183114402089a0ab63054cad859bdb37a42fa838cbdd30ee2f128a7c07b229d5cdebcc9736a62743bc98959bbb31a268c86689b5337626ec3e28997116a4644944916b315e41c4c5894fd218216d4a7385af310619644f993b733125a0c88a83ff2cd566ee4d189b5337664841cd9680b243268c4da90c1331a4334ade89b13242265c83894fd223e26cc8d29115128566ee86089b5331a268c86695bd1362) (q (ReplayFast.packedGroup 6 0x2644cdd958321b25cc445993292d2543664dd8991129e250c86c90bb23ee59b44da50bb93762644cdd89a5251243e44298fe7121e26c47888601137a5bc44d189b32066630c379988504ba07d48ed8393224642ec89082b722aa60a47609638a1b343644dd899133762694a50980f23ee45acc17983d21f265244d88fe7121e26a4b788f110c0226f486991332b4640ccc6191e523fa476aa09c1db282660e44da9953245a26ec4c88877129e4364427920d21da254c1be90d2a8270784ac189bb132266ec8ac88b320725a4a7bbd66d2a1d5ac673396b0af0b070c0df8e90a27326cc1619138a0c347e4830522b8d9a26f28fcc9b513465364b4089baa40724e4a0f514f8582453a748ce91240626ec8fc998d134e26a431789b513463cd4b9888c32d0266344d195b3136a264c4d4862f278648acc454f35ab661962748d98d134e480c4dd99bb135647e44d4862f1d224ce44d889a3136a56cc32c97311182230cb4095e12efe622c87692f91236468299cd3391346116c8305523b37626ac88a88812f8626cc8d2978b13613a464d39203137666ec4d591f9307204fc7489115110221b443e90ff2a46268a748d9bb135604fcc1c998d134e47e44d4862f0bfa5c8c79585cd0bb63a4446088c3222e43fc90593171fa23cd44d19419282e5e14c0384490d0e1a2426d84ff136a5bb4a058f7728253a468fc89a9331a269c31786592b66268a901d1f9331a269c4d4862f116a1964ad989a2a3f315accc650bda17a66ec4d554dfa9be4812830d98d27ae56cc4d15131974644c45d259d599ee6752cfed4d927ad5e064d486cd2fbd5e1627184df2f0a49ba7aecf5d135150fea1f89aaae77187c8a159259f066492880d2d3129155ae28089a2a0f766ec29e89a4a42326a4908907aa0e726cc4d0820520e54c8e18693229ee33dc44de4f5d8afe3d72865c84f219557de33295f6a1c343844de567f8f8a59facbbc7c532ed614e15b98529f673eccab556a58c3e5a92bd7cfb92f5d4336a50829cb03b60744d4564fac9e26aacb8d9711355646618a9918a08b15accc6580fa942603ab34d7c32cd1562e2b5998c9d4b66ec75255a7b3764f7ac92cf87324948ae4d184df331a56cc9eb8f1f278a543c3b79784a04f4a3493051e3a5f21ae49f6588d93462364a68988aa17b536485e988d136142f643b998d116a263485e89a32df226844a191e3204e44e285ec98d134a6634cdd88b529b242f4aa589b3136248ac43490b9129e478cae2977f2b4e4324ac5522b934a53644c6954b136242f44d9922b331a4324822522ba4562694a6c998d134643349e1898d278a43bcaa589b1217a26cc45a99bb109e432448689a100b644044d3973b2efe5e04aed894f23c667f2b9dc9a71366663486489a100b607d487689a3136a6334866950b2786035406b983903b25cec32c85c500f24edc83091f9240654649e094ff1d22392c04495c725e24f22b9dc56b3319440633086730cd2440432c522b931a2694cc688b5245666ecb9d89a927c64be443b894f2b8a244c9d589bd2336440432c90cd13455ceecdd998d035a5cea8e2c581238a43fab49c9a3136a1f14c3f5925b24a5a4c4d2577d934e4be4bbe81bf2a9e508cb3d89bcacbf4bac7f452cb8b3a601ab12d2f9037e4c52a64d5b3331a269425b89bb29a21ecca6455b3898643344d254a1a94226d2838d37d26ea314c620928d20e26672afdc9b5235e1ee4afd578baf16663299bd5e1267626c499b988caef726d43f5977aac2f585cad95911863664429c1d09327064e32924c9b50ec24922813c9b50f8a6372b3ec8d1136a25f44d187c52cfa6542cadcc5318a2656c8134f1b9346651497187af29a1610eca29385134e0ebcaf053f9937a510c9fc83ab308539964d189bb1f0613143de8e64a773263c4da5817aa26268ac55c9ab03864fb2cfad9b124dd667e2b59583333e15844da898f3266436c87c89a3136a263ccc695830f8a67d40ba903927be61fc2fd92b0b3eb263cb98939b2f4e67d2ccfc1b72e015706459987eb2d31204cb485fe9cd33e0c7c089a329a24f5a735ce6b1cd1440688095c0a3cb4aa4c54814d07464552c4dc9a327864ae4c4d91e4a11f268ccdd908f01f2544c4d0508f934666ec84795131341423ecdd908f2c5226d44cb908f333e26ec4d199bb063a62acc6d89b32a6a3cccb9a93d727664fa4a178ebd0c3e450c379981724724a74096845b135226c40d5829904ba07d44d889a9134a4f7c9dc903331c248a478481651e35423eccf89bb33760c74c5589b531b626cca9a8f3327d25cd475e861f132e450c3799817253a26a40d5908f315205e44d397b1029a494435e9005137a622c9e298970ec25892c55c9bb134666ec4d2861f2072130c26089a11e6603e44da93e9315226a494e89970de5667ecdd999f134603e4a8989a0b33f667c4d199bb0c3e62ac4c891430de6605c91c89b50f8a4b2cc5798db27864ecc2dd89b3121a47dc8768669063a11444d3812d1342042c08a95351fda597cc6452cb934626d43e292393376269481c84c3036e05ec0b8933f229649441d192cb295a16ec92189bd20da48d487788ab0cd25ecc1c6565b937a06fcb2d58abb33e24f44d198ab0f8a26d2c55d99f0c3e450c0db99c3ae62268ccdd89a531ce4f0cce1940d11664422ccfd99f1369) (ReplayFast.packedGroup 6 0x630c24489b32d6a07d4ce1943101ee3be297dc61f0de63e344d089bb24a666ec42793c52a1e670c45492fb1ed7560c7b597eea4a706dcb9d52c1b37626944d184c1134226eca7e98b12eba639cbb38e7f2582187c08090e313621bcc92889bd22aa5a149299197266626cc280825d28420e5487683091dc962be09f95989e63423c4d55963b072658c84b813f2285658e22d92b4b167504c9f1531b936a5cc4b4051c5a7c64be40df960d137a269c4bd91c49ec318ec7b04fe38c0e3f8c98d572d934656ccc1888c3294261faa09d413132e26d2a09d41330720794b96813f03b60784c5989a30de626d4b4099630c0e3cc491358b3b166504cc1c98af03ca5cb409f81db03c226d44dd99bb134a46dc4d998bd1e0617f43038fe3244e4f7c9f0911510fa55ac34394e52d4655b49a595dd0b8a3ffc944983d07263c047c689a09e034a244d881f52cd6010489d90cb1e0226f47f69251233d3c0ecdd89a5317a26ecb3689a3263b539424089a1206626ec8db89b3248e26c4b5a81f5263a50c4b358f032f5a4b4c78c89472ada3ffc8ee93689e0726ecc6690b91292448c865895313795eb64dd9247136259aca7297ad0c0a24d4ab68fff23ba0e4c944942121da55e486951dda3ba3c548aa89a71fda26f47818eff2a4959ae18997daaf5b22c445985f5128e5eb4b358fe7134e5cccac389bd25125f6c865531da36e26cc92389b103ea445419f83450c0a48044a392b111624b4c7f3966b2f5a4c747f79733134e01047ff92c52b0e611c89e58b3b16666ec4d258b3936a268cc59972d315e04fca0981db03c260e487199bb132e1bcc8db89412a2626ccac485fd0c0a268423d84711ede52a4c0f840b057a4a7492387c5116258b44d894e52fea5bc49a5966b24a25b9a94ec9bb21ce5a04a9a942f1d7a4fa4a0693c533e23fa4bd8929d24ba3dec1c995b113524904942814f1e2d52a6200970b1362116c92385bd137652a49ae551787d2607ac59c9b531665cb409f941303b607940f098392a2e181c9138f31934666ecb4093e11e62265cc5e8f6f278a62f4a068f5325d9489e2de92270b8d545e4cb98b32e5a04fca0981db03ca0784c1c9516a0f35284b36933aaa2f62f4cb196811345658ecdd89a508f611c49e2940d1eb63deccb195171d3958b6cdd89a508f611c49e2940d1eb63deccb18e9d2a2f3dbc36295169d3b268c4e0932d1d3a171acb1c6bd2fa562ceb9698af027e504c0ed81e503c260e44dd98b3136a658c4d899bb134a438c8db89b3317a0974b169033090241e44d099732d4a566cc6093112de207d44de89a91096607c89090cb2cb65ebcb35562db2c626c4cdd89a5236e26cc12e90e3137617f43038fe32b1a569c9f089391ede55ac7a9868723ee5394891940d251243e44b08f9f2c5a0e4c7ff949113425bc48ee5079937611ecb3694e522464f14a068f7b12c23e7ccc8907928ce1dd2c59c99113755cb6b96983903c207940ed9413027e3ccc4dd97313376101c1fd8405132226948db89b33166497c4d8825d2b0217f4303958d10fa569cc5e93e12ad61a1c8fb94e5224646149a590ed1ffe4a6c1d1998ea4bf658c4da58b39e6626ecc59925f136162ce4d19413307266ec4d291b7136609740ed813f1e6626ec81c81632e5a0e8c4c88405080e5cc437998852682448c42598b30b8e1144ab793deae5b04fcc1c94131e66268ccdd89a51376491c4d889912e625cb486089b50f8a448cbd08e6932015cb6c1c9413027e076c79989bb1346491ccdd89a5236e3e344c886f3136a26c44d989a103ea09744dd89a513225cc4c6687c51286490cb969289224644544a491012ada540c75d895330523ffc75793a7258a50347f48ef51f3e3eac97594d120664f7abf0c5bd0b8e3f54bf054a9a622269c1da83b7253a26a41f089bd2952529cbd898e52c7d497635f86c724b93dde4da8761115e3dfca0858af83c207940ed9413027e62bc7bb9839136a654c4ca933120f63a947a998572a1e268c7b9932d27ad3dce35e8f730d8a269c2e298671379615eb989413294223f4c2b942f063626c2998d73133762694c1c89b532a621dc81c865702ee4944c7c8605137a11c423d8f6f26625284ab598d130d14cc64ca940d2a1e3d6c4e089a308924a14c3489a730cf0ebc9ae4f77b07226d4ca98877132a26ec458884f26661714aa38f211ee63ddc81c956b20825394a06942124a252dc7ad866529213ddecdd89b5132a41ec7a98f7730cd62be4da8995315e26ec42798cd134562be43b9839282618144ca8877129e66ec4d2813f282607940f0983931f211c4c5789a2b0af615c99858af936a21dc4ca96ad3376654c34489a92d0262bca878fe7136a654c7b78877265a63ccc3458af934a3d4c35f9429134e0514bae50d9af6257e2a3bd4770a55504e0f0983928264364c574f759efa3dd2c57d9bb134a560c2b5856d13423ccc994817102f2020403b93b7134626d44cb95a72b7a1bcc4d89251137a62bcaf090ed075e0eb4a6f89a72f621af4c449005308613fcbba8f7b281962be4da899733765a4cb3698af116650342d7894f121a580cc1450d98bf615b44d08f332652569aa09d9bb03b60784c1c89bb1322504c2b5856d0ac2268486c956d0bf6210c85d973126524f7a85dc9bb23ee59b44da50d98ada26842b785611376))) (q (ReplayFast.packedGroup 6 0x44648829119331a268cad989ab2f424f0c78f8459261206f4bbf91ed0ad65c8c7958f70aa4766ec0da89aab26f26d4b98967f134553664d597852efd656626e9958ad1766ec4d597c32d1622044d98877337626acbe194d9331a15ac436887d326e445406a80d72f1626d44d19523136255d4c1c813f027a3a2ca8594a130625b24bf08658aa1726cc12e89a3331a4f5ca8590c92d9239644d0829713ba02c4ae381f5320955d618d8f8d13615366cdd89ab13765364cc689a3116a26d44c79123326e4f0caba867333fa44548229213219219644d889a11ec222044d98e5922720afc15c95db317564decc695b3134555d6cdd89ab134655d44d39115326e60e409f8881208a21dcbee593790ee548cabac9a7222a66344dd89a32b6655d4c9b94d92e1e415aabac9bb331a22d4cdd89ab307204fc2b586590c6221f443697c321f255d2c11d823134542f61f48347303d45fe8bf93e5307221dc09f837d070e0e0c427898d217a62cc8a094a1079e603c48689b52732253c969954f2756571420589a71d56234446b88d9137a4fd4ac390db037e3b3475c989327e226a47f4869d1ffa3fac7c89428a28321dc427898d2d5a0f6c876890d2cda26d28bfc98d31664be431686f2aa234edca1a523d835648f44eb92cea88351044d25469a1da0ebca1058e9935266344d292fd2e3a534481c98e7123605d4bb593b72afd466630f91989e633cc44d188b511662914b9898e9135206aca3458e9916a66344d19513134203e452288b32e6263a40ba90392d2563a652288b3116a66344da89a30f8a522ca8689bd31d2544c9e290ef1e6254444d9973122fe4504aa589b1276640e4b4953b3b31a268ca8989a101f23cc44d989a52e6257e4c7081b727c2251c34e964ca2ff268407c998d134626d43e2940d1d1a5a4ca3490392ed645fc9d997e8b1d322d4cc689a5136a268ca8989a101f229143e2940d278a3cc44599731222a24d443b98e92d2651a481c81ab02ea26a49db957f0a365d9497e573bae7626aa8a0d141307204fc85f502ba81a443481557f1935606fc9f65511934622d4cc689a5148a5cc4a8889a101f2220424498a527c240e4c7398a913525fc44d581b7128e1a74b2657f1a07266344d2973b0c3e06dcbf886f2a8d36634bad9692a15342a4be68bdca19b4334a3480d8a63b2f1494698769f1b268cad995bca29b26d43b191ae9f8f17f47e3914caeab60e430f93eeaeb756cccc689a520721304bad53878f8a63729acd83929994b962b092e4a04b40c4a4990cf272a424c8128be1214a312c9ac8bc517ba6674623937322ca449c9a8917522f2427496f8c4326ea44accd08cfb26d6556c9c1938726c34d6484e92df20424d849468c52a0f326f41d781ab135206dcb52918f2dbe251c96991d912863e4c4da9079281a1fa4baa52fb90ee26344a15915a7ae6454902549f8c5e3eda8ebd1d71345613e4da8993281963567c38f812072622a81fc9a9122640fc2fa9432ab174a2418d91f6b1f763eccc689a32b6667f4a6c93c31e3e27ccbc590c908b226c4a0689431342253c9e28fa11f563dec7ac958b22724b4c32c96f11ec23d24ae88feb31aa613ca4f591ba7564f8ac7dd98d1286253c0dc958b25a663ec4d998bf323563eec7d9839236e4beac7dd9bb31f5527e2ff97172bae26a4881929aa5f72694cc6856b027e268cc1c9247136256cc32c91ed29b24f0c8648f4913425746cc689a32b66250c4a7940d278a44e47d08fab0e8a5742c58d8b1316762cc0f758b1a756253aa5dc9a32ace52eaa7ec9a329fa62c497d99bb134a5cec0f1949f1376423c7c689a10c3e4c7488a8877110221b44d9924b296a594cb9888b3284255e4be089bd08b626c4b42966b22aa03dcc739692a49726ec3e289b4a63b268ca7e98b125f666ec4d2973b03c6527c4dd908f1f1a268430f894712864ac49699731116253a424489b3263a528447987cb249626c498c94292e3a3ec4aa1953f1fd642444d397fb1e9a5b24c038313061256b298cd7312652140498c531db376187cb9d81e31f1a268497d89432e6253a4a7e98b125f65cec0f1949f1376250cb9889472562187c37989b5211e5cec0f189bb1f1a268430f99bb134a268cb9d9693281a12dc9949931263a213ca10549f9f1a26844d1861f0de666ec4d2973b1e6626d47f8968113625034bba96b506363dec7ad949f09124b044d989a72a6a60ac4a3894325a62564b9691d9137a0b4416783af2f625d32a4fd3df265217f4c7c9740a5f766ec4d29253211e187c97d8f8d1e662684a4f9115318653a2a4fd08f1f1a2684cdd89a513465cec97d8ff113625bc418d8f33136a5a0430f86f324a662c4a7e949f278a5a0ca0683950ec222a43b28f5b29d226cc819932503ea50c415b8f152582269cb93814726463fb2b93c9a12e4e5d747f6950b01ee3c24c3552c1b376269435e97d2a5f726eccdd89a5134653f492992fb207256cc960973107465d8c4d8861f0de6670c88a833d21c6630cac1975324a226f48cb933f216e45acc1e8fc5322645ca8cbc9a30f8a26d2ce1c9a3137652d43e289b4a5f766ec4d294fd0c3e4becce193d723ee52d42d790e2b38726ec4d187c513694bee4dd89a325f61f144da52fb9f1a2684cdd89bb2e62494c9609213136253f497d93df2de2494ccdd89a52066) (q (ReplayFast.packedGroup 6 0x4bf4a555233a46652aa914d229295547568a791d4a1c7438ca5551a3a34652aa8ded1bd2955471e8a791c6a37346e4a5551b7a36e52aa8b8d14f22e145168a79144a45b11b4a55583f88f652aa7c6c47729553a9623894aaaa8f453ca14504da09a52aaa0ad14f2829662624494aaab831204a5555a7898a52aa7f8c4d529555eae25f94aaa96b12dca555677898252aa7e3d14f01b153968a782c4a57f1464a55516b8a2252aa8ccc5312955600e28f94aaa473146ca5551438a2a52aa90ad14f24294f868a793e0a0f3453c9ef5551934649bc9025793af265542973d4ab136a131425b92e729a164564d1845b32295cd6b9a93d6ae2b453c7c39714a4a7453c274971c9d7f2654b9d4e75a29e39d475f90ccb1ff0e6cbad54fda29e58a2b4ed69d29553c26784812c9e571a3434b92aea95b3eac886598da76e6632c0cc1b730426062c93d92713695dd60a481769e6758e47f6573bae763ccc4dd87c513693cceb9d8f332d0226d2b9dd73b2eea3ccca5657758c3e5dd48778f2b29fa63fc92990792b06450c37990e724725d04c5989470356600a795c62d0de641e4ac1908f136a5034bba8f5b1ef61dbc43b86050bfa3dbc7958e9cb1ff53f4c7f574fa2aa5d3c8b958ff937641e4ac1908f31fe06ac8cc89a922d618b443b88b12fe963fe8a198fea33352ac4dd90792b06450c84781ab135245ac30f9199257e22c4a7291b71f8e26f44d894b71366120488a956d134259acb3b9684a0f341e44da516ba4a626ec8a191f722d652d442591151296187cc7f99492f5541e683c94ad1fe1494e8a181b731fd3fc6a55914f2df241e44dd940d2eea3fc48778f7b24a64f5cad3987f08b257049d691f70e8a3f0c839884f332252043bc54ad93765cc48fb884f295a450cb4184053311494ea5584c5207226ec929914331ce62a40db89a93266187cc7495472512210c425982b21b652da83cd4ab24a63cccb7c940d2eea26847bd907927ae4f0c7528f59265a187437986b50d7a26a4b52d23d134d41e6a5592531e6640e426284b731ce62a488289a920f25a944d35253a29e56cc92988c31f1a61fa929d14f0c3e3e3492991432b6660fc9168943217217ec88a887d0cb2423cbf0845b1362562cb5a838a9f1b3e344dd87c513693e3679996811369494eb9d914329fa494cc7f5143b072504c8a15785a29e4f7a7a2cf4d1e8a534a89bc40b303e44dacddd4ab13461f14b7c598d8c5e05da8e1c9b5130e470ab45c97d1369500ebf889bc9e5f453c5a354aba29e26929c8d39120455266b0192c2a3f73ac48fd55338b9e172c87c50e9837a62cabbdd0ed11a24fa2afdc1f527813fd63b3847f0c423fd2afec9b30eca261c4d195b3134e57f4afd977b1f1618cc26d994521d2112422c85870b02163c9459533293252ac7979402a9b31d9426d95fab1f71dac3af91bca29f268c8a789bb31f626d28a7d14f29b25a2c4a7998d2b6653642b5914f136a63eccdd89ab036a1964b45897d137a2514bc293e32aea62fc7c68ebd2d024fa44d890c9075e26844d38e910c5e0f849e6514fb37626aca6c998d0ad656cc32c914f13525dfc88189bb2f0a26f45249339136265e418d9518b2f366342b594d9337626acad98659229e5dfc4d4910313764ce44d89785137a2924cbc906b063650ba835d06b337626aca6c998d0ad606d4ad98659229e26a4bbf91031376553c0de89a7136a651499c89b12f0a26f452492d31ec2528414c9899248a4fdca0685e10ba2564a835d9bb135666342b594d92b6619648a7977f135206f44d3954f220626ec4da906b13424ce44d89785137a2924319968b0bfe65e4b4095d0b2f35a2cb56551993765a2cb568ebca29f66ec4d581b52d16244c34d8693137a3a44b9198aaaeff6634ad994d90ad619647b099bb135606d496991e930a226a4b4589b531f63e344dd89b12efe5c8c09b81310636453c4be90e1073a50bc75e82992489453ea6c998d31f626ec7c695b30ad619647b0968b229e268486496810736250a8a7c9b131f626ec18d99bb135606d48a789b32a320974cbc9342a29f63ec4dd99bb135606d4a6c968b223e5ab48a78ebd268563eea6c968b337626ac4c798faa9b35364cc690fb0caa22d44dd99bb135664dc4d38e91035a230446197312d16050409e97232efa03540ec91f920c226d44d195753132661486493c33116116422495bd30623af44d084eb200a26c414c8fe9248a053ca26817d0026003408089bf2bae3fecb8b9446aefb663445a89bb337626acc9b89a71d2206b49f1977d13620c6c966983129424352bbec9b52b7a43eecc695b313454b36cdd89ab331a22d44d189bb063664dc4d38e9111865a2c97c9785137a4b3487689b512fa55dc87d89372ef955de4de897d2aed4f36cc68f6123d64d0c05280a727995e2e5f590a4a9b364dc4d3998d3376268c4da88b51376230cb9894d92d0226f486a897d2a19548e96983e1128d64decc688b5137664dc8449575136964de4de993712fa26d2c9bc9b5331a22d44dd9731326e55d49f45937b26e26f4cdd89ab331a244c4d488b513764eac96983b72a4655d4c18978b1362051414c9342b26f43b4cdd99372d164c244d592f92efe66344d195b323da15acb918f2b27864f5c7ab8f1f08b23dc49358f7521b94c2687699bb137a64dccc688c32d16) (ReplayFast.packedGroup 6 0x1faca088f7d24d546a67db8179030650629d8c9b3331222049d858519ec26144ab895470c925cdc302581d8ad646da7f0cfe1296d5cee4da89a3132e5ceac87d5bd31b6643c4d851a19236252295ac5bd256a560cc54538d90ee3a42cadcbbb271e656c9c659419362113438b8eeeb25b268cad99567325950a6a1488b5137559b6a1488b51375618e46688cf30c55bce91c914325fa5bcc46789bca5af26a491c92d6b163269cc4492aea637251c34e8604a853230c32b942913464c6cc3f58ddb1ba26d29c3d387136950a6a1489ab132e26d2a14c8b5137650a44d398b1137a4224aba89b4b16325f44da5429916a26d44be89bd0cae193c32a9429125e24ec46088c313765cc4c5294fd13662684a9a98b12cda42249f48ebd21da6504aeb91a10d3e06aca5089bb304e622c4d8900530060a647f4814f303946864d48687234165064da897d137a265cca098b325f206fca0f58b3ae464fb2ca0d4a103564134c45566daaea26eac58c8b5137626d4b989575285d4e664da9399316259b4ca089bb134e22cc45889373166504c8d490c4b167264cc5992f923be4f928d4c8d12f2e46a44de5941acda62c44da899331664be48ef9941116223d4862d8b325f221dc31190c5203a50648e29872b2834e644da899331664be48ef93e52cda24dcb9898b110ee188cca090ed1f7622fc7e690c51d7e06fc4de927d223255dc44788910fde17f44d3983f1d4a46e494596009eef05e40bb89d71d22268275fd3992cda24dcc5992f90c4621dc4da89931d7e62c4862915313523eec7e68fc1134e17f4c1f8f77243a1712862d0611d2226827ddc9b5132662c4b369399126e62ccb9892f923be21dc75f86231f7646a44d490c51f7261cc83092ff134143164da8993273262cc97c91df316259b4b9889371d7e4f94ca090c51f7646a487689a70c4655ec87f88410b8a560c7db924c9f77264cc5992f923be4f94ca089a70c4626f493e8fbb110e269c44f9586a18b43b497c89a71182468486281bf2bea420275fc9b5132662cc97c91df027e4f92b36d66d137621dc4da899331664be48ef93e53162188cb56994121da3afcac193390bfa60fc75295c11342275c4d189b510ee264c4a795c525f2269cae69013276e05dcbae90e8a0274abc27f90129d7f21dcb3689b5132662cc97c91df27ca26ecb56994121da62c475f817902fa40e4874c9a7134626d443b8993129e553cae292f90ad6431479a95eb0c66679c9e1865d220d3afe9db88772cda26d44c998b325f2477c9f289bb2d5a3afca508387285d3afe4da8877132659b4c5992f923be4f944dd96ad328243b4c5886231d7e17f4c1f8ea52027269c4da8993249a613ca8792af1eb24a2a75fc8772cda26d44c998b325f2477c9f289bb2d5a6504876894f2b8a62c42b7901ca2ff57044d0566dacda26d27d9cfb321b559b64c9884f2cda45fc8fb58b1936a264cc589731136a268cbbf89a11d7e264c80990e9137a48f483089a92916621c45987c52a19621e9cc89372e6226d44c998b3266e4be48769887117e55dac58c877316143a69cc89b513265cc449b88b5118623044dd933721d262cc1d789a925f24af4c435399936a264c43b9399274662ca9ccc9b510ee4e648fc88b31162269c93c899331664be4ae2954f13465dfc93789a120c24c9ca0d51f9a3f24be4c5951f9936a49e443b93992e62264c4d199cd2efe26c44d091f9320e41844d395e1316643b4ae290ff249947e64da927913465dfc4d099cd1362269c43b93992e625784c5990ed2b8a553c93791f920c243fca0e5061ae62193c81251f9aefe2684b9888c1255e40967db94aba76e3b82a74d1432472533a8ddc1ab2375453e8a794e8b1f763eca5553dfa29e4f7a797cf2f20494d867979360ae5b453cb965823b04652aa815d14f205550a68a79428b0eb52ac7979874a63b3cbc98e55fdabfa52aaa20d14f288143368a790cca7073cbc9c1588db11a52aa734ce6929553c6e78d94aa9ccb3994a555325a64a52aab3ed67d2955605e8a79816aefb453c9ef587fa29e61facb4d969295541c67979070ac4b5894a55551f9e5e547ab49d14f2d255cbe8a7972ea9a35344a5558c3b18652aa970d2e12955522e8a7948aa877453ca1d4f5f9ebe52aabe9d7d329553c4678894aab26f453ca145479a29e51e28b7d14f22dd419e8a79066aae355c4a555485a29e5212cd5d9ab29555c768a7971cabcf52ac79795e6a71b3cbc9c6559fab3e52aacb0d961295561de7979876a1273cbc84950cf9e5e433ac13d827295562968a798a4b25b64b4a5558e7b1ce52aaca8d95129556386c7094aaa1f71224a5558dba29e636a9a1d14f27bd6256c4a94aab1036204a5555d1a29e4f7ac44d8892955618ec3194aaab27453cb8e5315a62a52aab66d6cd2955451e8a394aaaef35de4a555513a29e544abaed75d29555e5ebcb94aaafaf5f5ca555565a29e5592922d14f2e395be6b7c94aaa0d75be4a555519adf252aacbcd14f27bd58ceb1994aaac17582ca555339ab3e52aaabfd14f2afd58be8a7962eab4b5694a555645ac8a52aa982d30529553d767ae94aaac53453cb14562ba29e58aaaa1d5432955557eaaf94aaaeff453ca89521da43a52aaaabd55729554f368a794e8a6ab3cbc9aa52d59e5e4b52748d30529554b8e97194aaa5fb))))) (q (q (q (ReplayFast.packedGroup 6 0x665426f87df1fed62a64d195a724de62a4a6858ef9346140422c8449206659dc4d09039211e477c4de99891d4a26cc12e98ef1dea53448c493b9936a263ca0687db0fbe2702c77d03913461ecc274923508923bd48c489b5131e6164a064ef59096210c2da8ef5296d3ee64d199ab211e477c4de8f832876569c45987bd2efe3ee4aa38e5127865b344d089190d2e63bc9dc998913660974c1f92b131865bc49e2940d21963dec8c491bcb1df16bc7d9867327722432a64c9a32efe2684ac59239228666ac9378feb2ace1ecc46c90392b66466491a94c931de50f4ac1859d0d024edc34b92a9230153264d1923924de450c7f587b3246a559c8cc88d92efe2684ac599ab299217f4c77c9a3247249bc8a18feb0f6648d4ab3919911b2168c34086912c99532681c95830b5e1674a64868131de4bdaac5d16b2472450c4d1943f3356423c8ef89bd222a5f0c440886d10fa26cc87f958b24de3facab387b311b2466491a868129da4edc34c86970d2260e4abd8607333e592aac5c881136607d412e886d10fa43fcbe19115134650ecad388b30f7a40cc2fc91c50bf6484cac5970b286243042e28ebb1d9e5ec477a59aba87e66acb7f9817314a484cab389b313620974732931f2a8e450c34692fd297622cc9e186691ca25f0c4864e51929e263c4da4e65936644541a395470d1a4602c0bc9a32dfe66ac36594d125c21ecca4d92351362605c8198e65136653b488a964d0d0e4512a76c25d08b21124a6887b3263e53248d28877131a188ca768e50a993534446c87b32991399644093e10d0e5932a64d3e7148a5322c0bc9a333564b84a6887b3293626c48ef89bd2dfe605c4d08e652e9e26cc44093e10d0e5932ba7c25d284e560c07b810131f25d3a732c9a333564b84a6887b3293626c48ef89bd2dfe605c4d09989136609740fa94272b0603dc08091551cca6444c61833f230245cc34486230c09644612e931f071e64444c694c89ccb445443b8ef928615bfe4d1943f3356423c8ef89bd30725bfcbe1888110da21f4bf989b321fe114422d89a113620974732903929a2140446c940120663bd4c15540188b626c422c844927c221b443e90ff10ee44543648687237a181cc1685af0e3e592ca0083671d153996ab389a3287e5bfc44089b33072423cbf9845b1362097422889a110da21f487f97c3222a477c4de959320f239942fd953521961712b7fc9a3287e60e4cd5908f23be26f49728e9113425bfccc489b3246e491cb9189b10d0e176c34490f90b8a16f4331866521fe401c45895472066268ca138501129e251407b93e7131a630c8aa8e8aa46f5bfca1f95830ad617c491b8f7f2772437a7dcc9a32aa21ef49eb50dfb31226cc81989a33356437c732926f1f72509e4d1903929a24064c54c7b32469437e86f8fb920724664c5496fa9f735a4c459894ea46f560c4d1908f2dfe66244d99033287e60e474889a123be26f491b8fb91086163c76897fd305626c481c93b904ba07d48609567284e3eeca9a831b333e5b2475d8e8d07925af4bd84fbb9cca4912b7fd64d0d0e4f827bfc9190d12436cb915181928a29144a34ef590a626c488a886d2fe6432c80c8ef52cd566ae7c18f870d9628d484791df137a268ca1f916f2efe49144d099ab036e630c8c09995131e26d2ccad16f331226cc7c38f83248a56cc81c977f134260fc75290332472246c4a788b1332a3dfcbdf982b08b64064c1c8623136203dc08096fe9eff48e42c7928b21fe445c39d940b1efe501ac15c5bf2fde4062ccad7312512214c47c884f10865f6c4d891172d6a5bec1c992c922a94606c619989136640e4819893f10ee21b443e85f90bf643fcbf992470b8a140480c89b1251203dc08096b5230166ae7c38f83248a56ccbbf89a122de48e448d943f2dbe5f0cabf886d10fa17e42fd91a121fe5fccb9885c509f623c491e9416a11f477c4de943f027e423c8dd99ab246e28d49f69817036e2684cca891b24723cc4abf99b0b32b04fccca98a5242626cc4d8825d064260ac9dc8fbab32b03e409f89a3296a534497087b311b26654a4d9235136216ec2db85ab0b620c8479891b7282e04b497d93e71366042c85a59aba3be26f44d1943f211e04fc8dd99ab325a626c81c9677296a534497089a10f662364cca949b01f248d44d885bb0b6e16ac2d883212fca1a04096810b25ee5cc48db92fb27ce26cc85ad535312d626ec9689a3287e04fc8ef89bd211e46eccd598a5242626cc4d8977f04ba0c844d0982b313649bc9dc92b0b25b268ca1f813f23be26f484791bb335606dcbcf9817134203e4c9698a5242626cc4d8825d068e0c8401e81f52de20e540968353216a5df2c96d0392cea5d12cd5cf8b1f0e3e0c48d916f262a66ac922992d276e17b42fa90391e62567c95499b0adbf66c452296dea87f26ac4c8943eae8b52d4ad394ce9f773cc44a151dfa3be25e448988d10d9a3eecab393d72efa491445993ad2e8a448c4a7890d0e4a10cc3a48fc931860e6c94488a5136226844d996d11d165ad443691bf219649ea7ddc9a312f2477cad39950a38b4454cc488770bf226ccc5797f2a3bf268c3e289b4a37746ec4d550c587c2431a935cdab1b520b3c4da959113794a4ebd89292a61726a497e8feb26165052b04d609134d3df63489214a92f36e4a4b5411937a) (q (ReplayFast.packedGroup 6 0x176c4a189472e623f049ae869312261a24a6389bd075e4072b56d0e3222a3a444d0953313764a24b568943285241844d1942f136a44544a18fc1128e17f4c1f860532e23f54a50940d278a3dec7d595990b8e577422489b1052e4c6ca5a98e71f26534477899310fce575cc039717288d4c6e30289471fce250c7e08e91134217f4cb8954727864c6c7a889a9237248f47b785cb32864072accc5bb2eb64f5ab56d1152a665ab44dd5533afda54cc88a85fcaa6746dc42989b1109e26cccb88fd52a66171c09f9598aa67268c94497ed1096210c303953321ea41e44d996c92942112422c89b5281a4ee4c2c94d0afdb213c42989b132e23f5494490332b8266244d089b304ba07d44d197ed22763aec7b396f121c65b4cb8598af01ee0adc2e397b120313d9e4d1903310a626c44d089b303ea097494497ed1d763d9cbd8900525625984b8552b19086212c88a8943256246043029731116a23c47f39305306e43e27b3c853136226844d981f5109e097494497ed2276210c42593bf01f203dc08085c72da644544a192b123025924b9888b511e23f9c98290f91ece601ca0b8fb109f6551ab69d4312da60e4abf6c041007a171a7ead54d134e50ac89f89bb251226d47ea85852fda4fa49ae92012e7626acb3497c320be5abc4a457eda85644fc4dd954d134e0ebc4de97ed10ee22044d991150b4a26d44be90bf2cd23f547ff928931a244044a4955930324ea44d1929b2a262684a9a8f171d160e4c4d887c11dcd6346bf685a5136a25f485f8fd51ec644fc4dd954d134e167c2d485ad25125cc449a98d129425634ae089a12e5a4f5c91e91992afd5fb62d297ed1fab44fc4dd942b2a9a269c4da8fd5251255b49008fc126ba0ebcb7a89bca403269c4dd8943128a48044be92d3135626f4bc983af27d2434c1a996af2fa2485ccde5305a60a52dc4d0923d13515536aa689a2adeb25f4ad44f6dae623db2ca2d00329a1553689f89bb28563f542c0956d0b5255349eb9547294263444a28fb1328a26d2cbec9a101ee65f2aa6d13f137650ac7ea85812ada16a4944954d0cde48d4a5098d1289e47c41d789bd1edb5ab45248944aa9b167c2d2913f137650acad394b51faa1604ab6858d0b5216b4ac68ea5307e55344d88f6d128a6344a50923509be5bd2aa6c59f0b4a44fc4dd954d2b6659dc4d08fd50b0255b42d49289211a5cc47e098d11d7a52dca508299135248d40d595c9200a4b82846d13f137656ccb9d8cb10b5a2eec94694fb25222c7484690cf175a2f0c5f1998b18723124628937b17d64294622937d26da449c9a8937122f216942cf85a9285656348cc8b2f272a61dc9ad999d18824e3c9b799a119f64dacb4f9791236e26cc7ea85812ada1814aa694b52b4e649cb3b89a12072389c70c92891286251452490471fce26f49528d032b9a43fca308dfb200e3f0c12e9895285e47c4b1090ed2c6e06ac4d486930d1267d49575637ab660e7c4de92d32cee268481c9637262a4edc34989a92e6e06fc94d5637a5a64be434489a92c7a438419f9636a62b4b4cad392af25c267d480293152a9e5cdcb735895a94248d4c4a8db90cba198c98a9345035658f2a15d13f137616a4944942b109a26c47df89a707365cec4d581b7285e3af4a508299246a26d432e86632ef23c6ca8c90051342572498a4fbf934650ac89f89bb1f7e21344d890071faa16942d492890736513cb9d94a1053226ac9f481b7076a5de49eb90392eba4b3c981984d13523fb4cb0985313655536b9d89aaa8574a242d4859f0b4a3f5489f942b134626ec1cd942f1d7a4fa4a5083af0756269c2c090ff1fc666244d992350cba198caa689a91fc259caaa6d00b2e7626ac0d7956d27ae553481c95b3069a4c0c7f6554dae7626aca5b954d2e7626aca5b860513524d2c95083e1248244daa15d13f13760e6cb9d89ab036e4a2489f942f294250accc49033137a42f47568ee7224142f64d19289227e50bca508ebd285666244d995c113423f542d2859f0b5242f44d49117296e24e49eb975d2332544285ed779217a57267f497b12b9150ae2d2859f0b5216b4913527b937a49ec520942aa88f26a40a281bd259e511cc3e91faac134a34b0458898f7a39a289fc5a5136a44fcc4481b72dda263c2cf90e310a626c44258fd51fc646dca5b97ed0c0a3a4481989b3135243e47f2934b134209747f3928103ea5c2cb78894f22420adc2038401116a22cc47c96e7247a65444d356ed936a263c2d2859f10963f542d4886d2ada416c2c18fe31d4a60fc4d193850f8a52d4ad392352dda5032c44c5a9136a263c4d187c527ae39a49e2940d246a52b48848f7b1eb24604b1993e0a3bf3aecbd85675acea28d4a0b5675acea1a0280cd033331240644d956f5936a161c94596ed2de9423e4d1908f23be26c43e5845b10a648d44da898f1e3645c49e2875f3112161cbdf509188a25704ac6566d8c5e59b479a51df9346477caa39239212211444d09567248a562c7dc51dfa3be532448d916f287e17ec8c0543f934645bc81992391236477cac19677134256cc81c943f318606dc87d970b335617c420392ef0d6153268ef95831346569c93794c927c240cccc494271365477e4d195a723be53249f051df9346423c8ef89bd287e4664c7791c53152246c8c081b7318666ac7288a45136a) (ReplayFast.packedGroup 6 0x5cc47b697c3223d556627493432b4e66eac76c91b22de17b4b7d58ff836e63fab70c97d128d5e867ea85c6a3431ef497e51a597862f8a880d4290cb161ee9cf93fd1ef23c94b8b50f3b072187c8794e6b9cd657ceaf98190a0fb3ec4aa3591588b664529b5d36b20fa61ec67c511fa23e250ab9ad75b2e69447e88f89b4b03343fcbc1c45b2f7d447e88f89b32f06606488089bb222a21dc8d289b110da21f4b9d91a1137a60849f689a3264e5e8422d96e131da0e2a8d0d11f13665e0cc0c91011376445443b91a513625cec8dd89a9234255648c793359346116c78d5101a2024454bc1931f13464cd42fc89b50f8a2434b17943b32014cd6c0c9783223e26cc4d189b510ee21b488a87c5319a2434b7091a5266a5f02adad5b52a8d3fc67f897ab223a59bca065915b22a475ca6857a1a1de09744da89b10f824f12880d0ef223e26cc12e89b513621efc9e25819ae7626aabc1c9b52f06250cc0c91012f4226ecb9d89ab03be268ca1d85fb307e40ccad3977f03b221f488a90b912924004aa2813f028260e488f89b30f724eb4bdb92ab134e463c7738913286248644d48ecf028a53948f494731ce603747e35819af06250c43e90b912925e844dd973b1356551409f9839223e26d44d187b92a26569ca1d93ad307e17ec95589a73032646a955d2ab20e650349e294811ef61de4cc8560d935606acb0657938bf64f7abc1c94913465e844dd973b1356551488f89b325a65e0c7d589b5128642e443e979324de3c6c98b90ff08b6116478b94b529a24474c98997b0fc64764c03999128461ddc342947f24215e4e4da89432e7626ac4d3918f30325e4c3f292e72a86551abc1d7a113765cec4d5911f13665e0ccd989a9035658348d393e3134e26f4aa79317934626d478d92e71e2d66ce4d191a1136a5034a4599e6af07268cb9d89ab03be0764bc199b3281a447c4d997a113765cec4d5813f1e2e268cc1c89b525a6250c3d790b92a8e21f42fd8fb12a864c5c4d34f179346116cc3f89b129420c6cb6459b3aa8a447c4d997a1137657044d0953533665cec4d5813f307240e4ad98943217217ec78b850128193c5e43e92d32e7626ac98b89a7231e244c4d481452c7a4b3c94d91151e2e0e4c82483c320b95e0ea0697a113765e0c4d8831b1346447c4d994a12d924ab491387af13694ab6bd089bb06365cec4d594a1285e0e7c4d1911f13665b240ec81df25a64ab44899215296a679c4da521593524854aa895a530d95e0ebd0973b135607640ef92d31346116ca0687b1244e4ab4a689215322a550c4d35227a94226ecb9d89ab03b2077c96989a3027e60e44de9631075e269c91397850ade5d4c27e94d1276e5e0c8c3554590ee250abd3cec50321623ec4789a2a9f340e497985fcacaf60e4ba985fcaf6f5edcb2b54b3a96653e48dc57a1a0c65e84c1c8943136a268c3e297a72a8a210cc169532aa8b47dc4869545231d5e9e436887d2fe66224bd39586b11316bca9957a1827e418acb4c25d269966eecc49478ac9f593c4da88531362212c42189a333761f144d096b5281a65a49eb97a1311248d4bf49105223a4424a568fa9137a52bc4a496f1221a0e6c92190c51352445ca1993e12df64be4a8497b3280d43164de81bf218944360db910ca95f26d44d187c5281a65a4c4497e91f524f5c91a94ad22125e84882885313625ad4b2788432e62579c8869067128e60b4a99510d936a268c3e29779337626849eb90392bf226f442989b12de24514a03d13f109e4a24c61839321964d341b385c70be217eca0359698b6a16bca9954cdb3125332831d73b135550aea1585c69f832c7c7975971b3124f82af3c1ab135206dcaf3976b32e260e451886230b6a4a244a189471f82246448989bd30c2210c4dd9063285d618688b8fef30c265a47ff9989134226cc887974b312e0dd4bed55e7a512445444088771366579c12e934d22195ab6ae8914524724b9a886d10d2d59579e43b92891362214ca1795e7307252baaf3d97110da26c442290db2d5965c60d589a925ca65c40db95e7271a26ecc9790f8abcf3f044a159718b5e5ab2886c5af035626a4944982d0bf6210ca1789a329424f7ca1d940d246a45c4886538d835626a40db938d108623ecca4894aa71b5dac0d589a9036e4a244a38913137a50bc831d3e929424b8c83156ad835626a40db96ad271a2684cb88943035626a4b569533271a2684cb89289236e26ccbed8fd510da21dcaf389b12bba4ebc09f8fff312e26d4c1089bcabcf26ec9f4942f036e21dc8db89b31c322e940d589a92f9a5cec6588c7917d6389c8d298af05323a2c5dd95dd13462c744da8db93042606488089bd326a55ccb369291082e314461c8da92bcd4e368db89b32b823a449c69671108a26c44d198af212165c67e081b72a665ab47ea81ab13524a24cb88877285e51f44d895dd027e52baa3ed2892a6626ecb5681b7035626a47e09971285e528443b9429236e26cc7ea81f5315e097414c85c72bba268c2248459281a522c9e28f7b33221ddc3ba877928fa40a4a41907728a23e04ad3943b1f9e64dc9e190330bea3d448de970b28623fe476786c929dd65c68db89b3137665c430292e5296e176caf593af1fa226c48d2894703aa4b4c34989130d124e9480e56adb2e254cc4dd91152d5a06dc0d586051352))) (q (ReplayFast.packedGroup 6 0x65ec7c189b5131e268cad99692a89f26a47d89063037a26d4a2799012e624e944be997b0ad660e44d190e7a1ce5cb2c80d901223d513e831997b135206f40d7944f137a4e941d783972b46600cb3a544f92fa3e0c7c5950d32de52844d8831b0736513a8b2d493219e426c9b39351189245d48bc8be1214a31149b99165224e4dac9ca909320e244accd08f2f2be2397c81d4fb1b2f63ec4aa395b3134559d6aa395b3134565eeb9d89ab32f659d481f92ab02923a9c4d481ab037a4b3cb98839d1eda4a6c96997c0a53726f41d789a9253639acc0952cf935648f48bf92ce9d4f40fc95581492e7626acb3a891b2f825cc47538e7302ea560c91c9415035665ecb2b89b322de47544d0810101f25d64a7b96df116223ec43685f92afe268cbf797e121ce59a49ed83c92d915d66b3a891b24f226d2a7bcdb92cae26cc81f92ab02925cec4d5967512365f04b988ea71ce605d491c91d513420404b28997b276a3fb4adf94f71bf6386469a8cb1282a06ac63c8c3917d65f348188c49324a524c86780f91776426cb9f9023212653cc5f190a9188a4dcc8b2912720e244accd0955b27064e24bc899d51a5a5d6467b909922ea45e49b590052d82389c7c58f83324e58d4a30966325a2406cbfb9381163a4d82739d00520725ec48bf8e72a07f5ceccbd839f207e2684ae092cf22de26a2967c9ab03564b3c81c9078a07f65ec1cf973b135648f44d491712cae26cccbd89b52cea5cec4d5839f247a26a448d953524720204b2882011f063e2c819903f2c3626f41d79149258a4474a058e7b2dbe5f248c74e7b936639ec9d08f0d046a3aac907561bae7626acb3a997b073e48f4b2b89b3136a26a491c903f2b8232c463c8c3921322facbe69031189245d48bc891b24f254d46fd80811c4e6494a4990cf2dc225f443e886d0bea17ec2fc95e92df655548269261175a314c0bb817517c24decaf380f9214a4594622912726fa4dac89599a12c36449470c946121160ebc9ed85c4a24b3bcc4d1503f83864be44de897d207d4aaeb9d89ab2cea40147f492ab134244940e181bd25f226f44d4923928565a2c81f52abae7626acb3a95c1285626a40d591d520f23ec481c92ab2f814496cbd83b72cea5cec4d59125135206ac0a2923d2e620e747b697c125a64a6c8f491d930263b14af95125b2f60edcb3a973b1356595c4d9923912365f04b98935d247a449443e886d2a6a50ac2fa85fb0bf25becaaa92a727b63c5c09185c4a85748e49f05125ae7626acb3a891b2f825cc491c997b076e5b7c75e933b1d7226d4b9496e12ca24494a60557f935248e4abf5675b2f60e6cb3a89a924725cec4d581b7282a051c9db8f831f0e268ca159289063626c422d92452ece631c96b977723c5631e18883071fda26f41d781c3318d50aeb9d89ab32f6595c4d983472cea26a491c839b036e50ac8a581772b064edc921944131fe2684a9a93e11236570c8d1939b137a0ebc1ed93e92f9e0a6480f539bae7626ac0db997b073650ac0bb9675135248e49f0903328822684b2b89b3200a4e6cc2682bd2626479a9cdcef327d1490e7c18f87248950aeb3a89a9247240e473995c12e522682b3ad97b07365cec4d581b72cea4b3c4d090392b8241e2cbdc9a32e7665ec4d489ab285648f4bbf89a0a85750ac4da97311376263c921542ba85626f4b9d89ab32f626a40de8145035626ec4da939b07c20e941d19691218a5e9c8f4539bae625cec4d5911f2f864e6aa15c9bb1de6268ab91d73b2e4626aa779c9b50f8a3bca8f0c56d23c21144a15561b934233ecb9d8cb117d630e4b2b8d3513663e2c7c19927324a36e4b9481752ca2040407c961b1776428c5e198152f2258d480495a92a3e3da49c8541582ee05e481c89d722fe5052cbdd97b137a26ec4da898321e21f144d1597bae7665ec4d589b51f0e3e0cb8e903903564b3cb9889bb131e26d44dd964f319a268acbdc9bb32f65c94b6f85f522dd5c96cbd85dd2e7626ac0e192391376595c4d98f831f0e3e2c0db97251342246c8b792450bea40e44da898f129e5cc4458904122b2594488b8149020240247f6990b07ba44dcc5091052816455411a94489de726d44c190f0a4af26d44cc9256ae4b48e48ea597b923648e4aaa94332e7626ac0e189bb2cae3e0c7c3997b036e42e492291d527c240e4ba989a1206605ec82081772e465c9407b83fb080e5f0c779970b13625eec89190ed12ca434acbdd73b247255544d589bb2f825b7cb988a45116221b478b997b2082579c4d195832e7626ac0e192392e2a47549f089a10bf2040407c97ef27b616f42809468b2f73e0c7c3903924893c5e7c18f8702ea40e49225317931a447aa40c979223d4cbe7138993131e25f49974fc7ae7606f40d793ec9ce748e4a0a5473acee56cc91e89a0a9cb22d488f52abae624b3ab2bd9bb13520514b9d89ab03564c8444099892cae62929c3c9b513324e1aaa2cf831f0e4912b3ac39b247944fe89f85c6a7072eec9c154f397862f145dd94f330ed66ee7c38f83337562a61cd89baa8f318bc8805559ab06268ccc49559268640e4ad394791f0e2364c54859d2ce959764d883472cb942e6b9d93eca3af26ac0d797f0af5750a461c57c1a23e6406be18944ac5f23f4480911ea09726a42ed89192df55236cc493e09f973f2ca46904a9edb) (q (ReplayFast.packedGroup 6 0x21f443697f321fe62242e297672f255266c92973b27f226f41cd92cf134e26ac8eb9839037e0f847bb814d029e52648a592f32c5646dc4d089b302024b141d583ad321644daa4cc9b52072268cb49964f0f8a4004459940d29322432b14d73b27f226f44d5813f23ad6496c929629135156d6ada9479231e253ab14d629134226f44da89a30f8a56cc7d8944f291650349e2987f27ae4f0cc529545206660fc8b58f7b1f424004c2a96cd28c626ccbdb9717290e13e43fc87f5059e580ca7792eb2b0659b2a43c723290e522483999910af2188cc495925935226d4c9290392a8e555c7d988b330fd3ece4da89a9324a40e4aa39557281a41e4ae089a100ee26f4040960327f25c049db973b13563eccc55908f134d3ece4da95472aae4f14a068f7b22d641e4c1c8fb3027e17ecb2796330b893ecec1c9547129e4b4c48c868d0d3a47647d98604b24b26f44d4973b324a62ac84789a6b24b26f44d493f92e7626ac8a5839b02ee6494ac19303220e26d4c1c81d91e4257e43e289a2abf3560c4d4940d278a3dec48690ed1f3e55944d081012fde57e47ed85bd1e723d5449c8f5d2ad93d564a792d325893c86c1c9532b24b4edcac193f92e7623d447d88fd116624dc4588941281a4f1479d8f7b324a60e4ac181271e423d544d35925935642e4c92962520553c862e2858f296d3d56c558f5530725c8cb8b85c51e4216f29f2d989110265c4b26869d128d4fe6b9d89ab136a263c88f88fd281a22cc4d1987f296a543488e93f9035626a484789a7231e47649698946a7f326d44c7911f116623f44d1987f296a54344de940d223a544c4d0973b13565cc4c73906101ee04048aa985f22924fe41d789a9211e269ac2fd2f903865894ba25107936a5cec883898f30be3cc488f5107936a263c88393e52e7626ac98b89a9035643ccb0691a727c626f497c90f71e8a5cc4a0a9547276e40e4a6992b509f6268a7a2d73b1356441c98b89a903564f8c99589b5121a1f144d150f7a6564be44de81ab136a43dc7a2966f121a585c4599562ac2f269c4869731126a585c7bb5317ae7626ac4da93172c2206dc88f962f11665ca48a1918125a6244c8ec911d28194606b9d89ab2c2206dc88f88b32e52450cc9988b12c5e46049cc90ff2a1a463a9ccd73b135658440db9181110226cc88a911f11665ca4b179399262e441cbdf955303865d54a9e85c51342667ca9a814722aa3a2c4d8845b1345554e8a1950d13795ca6b9d89ab2c2206dcc99911f116223d498b960d220e5ca48c0955325f25d548ab918f0da64ec4a1985c52f8e5554ccf5433936a460488f88b111ea5cec4d59433286a55547b1999f2b52181c7eb96072c6550ce2fa93e0a7634c5cb9d89ab2c1a58440db911f11ea22c4c9997292aa646048839157231e58bc4b5940ca2af199cbe396faae535cec4d59611036e447cb9889b5262e4f94969893512264eac4de975527de0ebc74890d313420ddc1bc97292ca24b14a9a96d10202455c4d989b10df21d8c9d85553936a441cb9d89ab2302554ca19999f0bde445cbe3968f0b1e3f5cb34996724f5584698b93e52e7626ac4da93e32c224be4ca4911f32365cc4459955f2aa65052ca4c9b507366524af2859d2ece4e12af2d3172e7626acb0889bd27c64be4af2960d310a441c9f289b51f0e244c88185d90b9a268c3e294d12a8e4f14a0685bd22d63ce43f58e9ca7474edc3489414a207507c30393b72b82440aca4c39b262e5cec4d59611137a4f8c97c95e52c1a441c9f285c52b065d9c7db90790be25f7a98bd08f134d4e66b9d89ab136a188c9cc81ab036e26a498b997b24f221dc45888b311ea4b4c48d99492746269c2c798f113454e8e4d589bd27460ebc9f7837d21a54e66b9d9399135541ae4d187c520d5441e47f964ea2075c044d053e5a7ca23fcb2753e5ae7626ac9f281ab22064f8a9f2c9a9134626d44c795b3136a1f14b9d89ab28525394486985f036e43b49f293e31f624f14a0695473072441c2b5996333123a94c1f8f7b22d65bcc90e8659136226cc74e90432002269c7b082b70b1653c2c92c9ab27da62ac97c92aeae035cec4d581b707363b84b805657b10a269ac78d8f1146a601a8f9cfeb32b322fc37d93acb1db26a491c98eca5c3268c9eb8e6925c265648f95413835e5cec4d55063aada593282ac1af20a9539ea7389ba9f6356ccae84f879f0e3e047c489bd1226558acbdc91324f140becdd94d1205d5596ae09564a20315ac8805043a0666624ae089a1068e5c2a817d989268563764d09547278a63744da902f208626cc80081f52cbf0adcc40965ea437246cc804f8b936a25f47c18f8b243626d2c42d885247265eca2789a2b10b62147d889bb32f6268cad98f83136a513c9e1898f205d62167d889bb310a268aa31d463008226c2a27d5b32a8d3ec64d4997b1f62513c8318fc728526402831d73b13554c3e07f94bca89f65ec4d48fb1289e4c3c46088b52f565cc48319413196260e463d96571f163e0cc939925200a26d46dc996f0ad604fc5dd8beb21ce5f0c4be932f2b1259144de89a1075e42241f693a12bc24d74188838506fe53044d890d123fe64a487296c11f81439ecbd90e7134565be49e83e132de26f2987d06332020f844de89b512fa65be7c18f8b2a1a65bc98753a590ee25ec4a7544fa89e) (ReplayFast.packedGroup 6 0x4f8eb9d93e2a84704fc779593fb31264fc2d1859d0bf93d663d988d927f13d6e7ad8f592845629e4da98a7238655744d896f120d62682c53d1c3136a3f1c4d398a711a2425c9fc87c51345425e8e1964eb14f629c8e189b51f8e269c84b94291de6504c4da89bd037e0f8484b89a320d65cc43e289a1281a4fe487692c3258a0b3c16897b12591629eb2791c3931e26d27e3d73b1de63f1c9909839238662a491e98a713415e86bd085bcb0935cc49f38a472681470e0a299892826470cba99978a3873bccb9d89b529b23f1c4d187c5264260e48f089a1247a470c4c189bd07465cc40a281bd309217149f390ed0ce26312c24cef33072504c42588432e7a6124aeb88812e45470eb279340a27f44fc2de4fc7b3123ec44d154d9ae763bcca6c9413136a04fc7e397f1134e26f4b9d8ef3134604fc9f692f9219e470ca5098a92e6a5be4bbd85bb0b5616c42db89a12fde4fac8d45325936a4c944c993c4a38762a4bc755998f6623649f3512391a2448a84bd1f70f8a268aa01c8d127f15a9677989a328525cc4459951331165a944d054d9936a268ca6c9403212e593aa6cd73b1de626d44d194d928265cc484b959927f24cac09f93eca9b326d43e289a2a80726d43e291f7212f5ceca0990971306500aafec9b1007a43640fa8ebaad9755d499d5421af6258e476c8feca7f34fe4a1051f7a7f247da9f3d3f927cd448e9fc9122acbf0e7c4dd4e8b873a26eab61c3b5137543261db89baad030eac4dd5575875a26ea902c29913755fd618c89baa9670ebc4dd50cf863a26ea8bcc3c513753f2e50589baa46b0c444dd5485a5a65212970d2e124693ddec1c8f76a82350444da4ed9b3823b629dad3b5137559ae1a2966aa51f0af49474f8f9f1e3f2a7fac4591fe94dc6b3e937122f145d6b3e917522f14586b3e916122f14216b3e908522f1524ea4990cea6db59f49b65939acfa64e2cd6d67d33593c264c9911eb38306dc77950c1a182268ac8ccef3134226c40fa98af027e646412e833f33823c227cacf9d1f2a3bba7d2c9b11f023e94a59875f27795976429965cb33359f4ccc58cda7f2633445c97f49db3040476c4f87937a260c7c3567f91524f12922c8b324894fae8718ee6a323385c9fc8e18a51f0e949474ee7b04e3b9aa79d09329e53b9e77389a32b6626ec8c893849dcf3b9c4d195b313624fe49f5967f240a55d4b408ebd285e43249eb829921823ec481989a113625b0cc6d89b32e1607d412e8e8b2cbe5b2ca18520593464fac4d393f9137a56cc90289a12aea5a0475e942f27864f5cc4c829921821164afe94d923863ec40fa825d11561d8445690332a8e4864794965f25165fba902c987134656cc2b9951908a265dc90297852b96137c7c6922d24924a2ab3fc9a32cfe4fe44d88ee727d657844de89a32b6643249eb90c12e2a3ec47799033200226841db83b5285206dcb6193ad235e1d140ff90ef136650c490c98652cbe5ec47f4984d01ee4f047f68e6d1e323c7478a93f71d16244c9d257159dce26f44d195b312fa61fa9f5c9bd12fa50a488f4ee7934656cc4d88ee729ca26ec9f597152916679c9e195752112494c4d3862f3249494e4dd83af2bc14226ad988c32112494c4d353eb9dce4faca14911ea7d715ac9f594fd13414faeb9d8ef31dce53944dd89b1134655d49f589a9037e56cca14865903565b44af093ed285e6404be183ab30720a649699850a9cb263ca724ee7934656cc4d88ee713764e148c8c9bb0f8a56cc4c7919127be16d42d797ec9dcf4fe4af090ed075e269c7738ef3134656cc0df9167239e26a427494792e3a16743dc8e689dcf4fe4af083ad1dce5cec77989a32b6626a4a0983e12fe24154c1c9547303a26cc89b82bd029e55c2773d3f92bc20ebc4d389a32b6615aca3c567dae7632c2779d73b13555e1ec42978713453df688a98c31efa17fa883c8b32901449e48996e0a6db4db489351a5a1364d9c624937b26e6314c622928d214a2eb48d252cf8bf2253a9fcd3f9259e5cec0db89aaa59f26d496789832c9e441c4da92cf13063bcc97389a2ae034d348db4ef3a59e3bcc4d150f1935660e42d193ed25f25062883d10721e226849fc9701276e551c4da92cf1306268c9c287c508b21124a0693c51ef61fbcb3e8145135246f4b8b86d12fbd59f6967967d134d43c6ae09078a31f17ec83c5107936a4b3c4c19107231e43c4c6d89b327f25cec4d5839b28520d1caa39079281a3b9c81987e530ca552c880890d1ec23d3487688d11fd64004a7f81d9321d552e4da92cf231e260c9fc98db136650343f793c51ef653f44d09079115a552c45489b10636410cbbc93c328c63c7cc6e8f6b23713d267f58f492785463e4da87c5134561964d9981f056e6192b14c5950b162702967c9b5131e4b3ac92c56b1e694b3e967942927f226f4c92973b1356475cc1c81bf07c226d42b595332c52269c8c79885075e05148ec894f1fe266f47f395b5024a5a3c8039690ac535cec9fc89bd135664948eb813f27f226f4b9d89ab324a06fc8eb9839259e15aca9996292852253c7f3920b200e5cec4de89ab23ae60e40df83e10736438c8f698b30816662435089b3303e0af4b7381372d5643827f3d73b13563f9cc595629b07204fc43e886d24154b3e9fc89bd324a5cec8eb983907364b3c4d396292932)))) (q (q (ReplayFast.packedGroup 6 0x47da98fc84b10a6210c88b89b1263e09744d9932129994c7e42989b11086212c88b884f2512629c98f90cb269a508c7de94cd23c226cc4d082b72e1640cc831530fa61e62a28efd4a120724f5a8c2c85325124614a3191df20314c3e84789a6afeb5fd4987585bb152616cc538ee71369616ec2d93213152594c9f18e6121223edcac194ab0c0a674430389392b823a94c1f89a101f203dc08089d702ee4edca1a923922d6450c4da91ff33ce3a7c75e96cb251246bc2e251ff90ee5f0c9db95c1134240ccc5498a7136a679ca0693c521de3decc3296330b8a4a24a17839323fe45547f489bd02925e044d351af936a1b348d789a72192578499d89b11cea1d7cb14918c9f6f62a47db90911d6a4b4ca0f817130b6399c4d39781137a0f7cb6597b12efe2682b65c9bd1d7a55d4b658eb906f25422733ceb5080262a4c7398a502e205e4733985b2642629c0a3956513664ed475b942f1d623fa4c298fed27f652f48bf86069d6f26cc91a83851fda614c78c8fe91d6e4f2aab2c4013152400c75e90c92aca26849da97d12d513ad6c54817102f2399cb2993e31f6e639c848985b1cc24c84c53840b1d6a6294826948b32f2551c4da89b31d4a60fc8b599e7226e400c75e9593251244cc4898e912fbe25f4bc0940d134e259c4b087eb028e43244e095e1267626c473a995908964634a1193b52fa24f54ad78fed1e4a170c8059750a26726f489996caa12362a4c5391a913664244c73817924b2053c0ce89a7226e400c75e9593136a3e0c99a99b7136142468d489b329b262a499098a72b06181cae089a113ae05dc0a7819d2f4244dc22d8ebd336e26c2b29d8a92642594ca6c819702ee05e44eb958321222682b29d85b25f262a4c5394ab31ce05c40bc8fb71cce507cc5297df25a626cc4de91372aea5b2c75e8eb906f24fd2a55d8a930b6560cb9189392efe507ca5589a0b0b74fb497c985b3152594c901998d2efe269c4d091c313ae26f40bb8913276e507a901c19702ee275cbbf89a0b31b560c990977f1342275c302998d2405594ec2d98a927da4be4c5398e702e205e47db81971cce507cc5297df25a6594c4d989bd226e55d499b585bb14e26d4c548ee6a64360e499093ed30b662a4ba287c513695d16c5492f92e624eacba289b32cba24cc8fb5745b31266eccbc93e10d2e5d12c2dd83927da4be49909731314e62a451889b50f8a616ca0f93e72a563f54b2e89b32e5e40bc4c197e5238626f29f3d3b7315226d43e29731074661249f390ed211e632a8d0c7b323414c86c1c93211de6188cb2998392efe2684a4f89bd259f26d44be92cf2d59527e9f692f9237662aca0f89a7331a275ca4f5653a7da629caa7948b12664eac4d389b533ce5a0ccdb933513613bcec1c93ed126e5dfc4d08ee1a5f250a4830941f032e3b82990d83927da4be4c5389b50f8a4c84c2d8ef3283e24ccb2991f69de726d43e293b72eba636c4d9965d23ee260c4de98ab211e269ac2dd1a9265626ccb2e93e6a64360e49f692f9126e5dfc4d09061283e4c84bbd932b30b63bcc4de4e9193521734368941ea6ab5e1c9aa5187a7d65d6aaded4b32b79629ec5384053382461c4d38e9130720d1cc6198ab136626f48178f891f0265e4c73975d1cfe642cce793b49d23445474889a133821014c61914ea89f50a4c928691289d3b867708178a30f461c1a389b29fdf22344448feea30f67042029115230e28c49a15187a30e6624ce0840521c660e49f681832eba41e28c3d8a7222a6624b2685db33766704202918721c660e49f6902f25f23e247c084e91efa5f64a6792af2a9a64fc8768fa31f3257847774f7db38210149db975d1ef9461e2b590db25e6461ca5098d5205d4d0ecc494f92685461e2c79583293e05e48c395592675461e8c384e9205d3f1e3d988cf27f1629ec5389a8ab7b56ccaf089b12b7a26d2c53c347235226ca878d38f333146a68d489b121e2629cc5494d91f8e269ca0989a308b65fc4ac1976702f2053477d94a127ad3beea178efb251248d491797fcafe346a44d894d91346116cbd098391346504cbf889bd229b26d43e0914ca35322048d49165137a629cc5495e121e2504ccdb942f294226d48d7951921de1d944d08f292e024864c854f29829a03dc0bc52199dfe0e34c1c91b6a353629cc54998928265d9cae85165b14e475cc1c98a93312504cc5297670bf943c6cc48fb11345448e3e2898322453bce3e2898327f16406c808ef2ae775cec878585fb0be3bca90dd21b1de559f6b3e9164a18b43147795363b2023bca82ad0551de5475eb9d91d6a8e751cc779532ba6563bcaaf3d5e71de546eeb9d91baa32346449b153efae764fbabf8d73b2fe163a6c748ef29e5f59f47975875acfa61d2c57d8af1de548f691e8ef2ac4b589477958abae7662aac41d191310564d68c89934af2359f4bc859b9b3723bcac84d1913211553eaa78ef2b1975cecc655821b0423bcabbbd7771de55f0ebe18ef2af3f5cecbcf5573aae63bcabb5d76b1de54fae0db8ef2a64f4c9c77952f9a5f23bcabf7c13f1de5517eb3e945ea7574eac7795355acfa4d52a30d19128c14e06b3e9380a6435cec990577b837e3bcab7cc1411de5575e09e8ef2b18b077c77952c983563bca84bc1bd1de55bc60e48ef2aabb075c77951c383863bca9f6d73b27d9) (q (ReplayFast.packedGroup 6 0x3deca688fad0fbe5f4c9f05403a942629c8fa8eb9136a263cb27911f281a500c9fc88b3116226f499588d725866234b49952320ce5d6c4369586a64b48f44d392c9204a528480293252d4649bcc45988d282e53447ea8f59148a5662b51d8a71166447c4c789b4a64b401491e89a725923ca481295e1136a43b478d973b264a2204cc4914ea64b26cc0fa89a72bc243b480289b51e365cec8608fcb2da24c94a1d914f300e163cb515325936640cc992825d1d354c9681989b52942264c99299f12cc1629ec5399c11352504c9a094d9136246a4c5489b3136a3b9ca3991f5240a5dfc4d095172b9151cec54934129b226c4cdb942eb1534d04c5454d9a9b226d2c5fd83908b65e82a6cd9c11352536422d9341282662a4c5f94732ece269c78d97a13072475c7c589bcb17f1f0422d93d6a68326d49a098a7317e3b9a9a0d3412c9e263c4da5341936a263c4da87c527f24d048fb93c5281a43bc862906b134143167cf90ed338226a4c53923d134e23444de90c520aa1f8445994d13102661c8d48eb322416706ce0938513624fac42989b527d64e144d8930f2ca6461c9095653aca64e144d89513134241849f5930f08b652e4ad397670b7a60e499090b90bda4be49f092fd29d262ac7c354b9a70a26c490993eaaca7594c9f55385a70a4c3cc53951313420404a5c5385a7d626d49c2906b13414e169c295eb33824fac98798a70c46213c4da93870f8a26644d9948b24ae543cb5a940d278a22a43b793cd2066607c75d913f064257f289fc6050f8a4fe47cf913f319a11247f587df2e2d3aeece089b5261e560cbb38ebaa70b26d4ce093eb270a560cca292bf1096210cb9e911726414afeca29971257e3fd4817998932f24e1407c80f72b064fac3e298a72d0a60e4bbb99b926b2171422484fb0b9a23547ee93fead0b670485c968525f245547c35945b2f2569caf5938501ee560c9f5930f314e26cc12e994520664f8497e900330a60e4c9a6918322aa54cc7e389bcb0a726cc12e99c106123fb4c298ef924aa0af48479775134d3be611e8f190815651698798a72bd667044d9825d03ea65e49f587c5303e448484789a7310a6514bba5979a70a03e407b958327d61f14c5398db32f226cc819983f03ea0974a1895471df245acc1c9247227e518c22496bb25120c242e28fed2016263cb2988b120b62504a0692450fc6471ab5dd6bb07254e1675d99c1261e639a75dd3eb0f8a670498798a72ba2636c819981f1d7640649c24ebbb1b626cc12e81f52f624e1490994631d764a244c791a1aa8e46849fc91f727863e9c92255eba61e629c77389b4a7d74c3cc5393eb20665704cc489a1136657acce0948b33ce616ca2797f52bc207d4cdb96d104ba448475e8393286258e477f96b8afeb5fd44da930f27d66704c2d944f0bea17c42f685db0b9a174ca4595c1134260fc4d887c108b64ebc76885c5134e621491e93bd2a8e45ac34e86871f4a3fac9ea987b1e461becc7d95d8aeeb5ec4bba8fe89f4b62144d887c11f4a4f529ded3eb3382616c2ed85ed0ba64ef2af5d9c1261e4fac81999891366522ccf397f50c4657044d0985b0ba6176c2f895eb289e4a3c9d18fe92f6239c40bb53a3afea616c4da930f27d64e8caa3869d0d0e45ac31185f10ba6176caf585c5307e3a9499b90ed2aea43244de927b1d02269a9d1d7f530b6174c2ed95eb27d617c49879033331226cca4599e70c4657044d090392b665d749d1928f1ce23fa480194d1310a269cc3785bd136213ecaf090ed2aea48ac95759e7936a629c80299e7303d39c64d08e7130de16f44d894632bf54a3e9479205339a26c29f5c9b532f245c4a5a99e727d64c3c8c989b31db2188ca7c88a72cfd464e4da997927d6616c2ed85cd0bb2174c987917129a252d4cf395a732e23fd48c9916b0d0e4cb48de914d1362578487692e3134e494cbd4514d936a4ebc8a69941137a494c99a89a69db326d4cbc93eb2b66616c2ed85d32cee268498798e701ee40e476c9171296a679ca6898a727c21a1c34e903d1362116c9d799691f2a5c62cb4d8a7261e26d4cbc95b32cee268481c8ed927d6639c07b985b27c21a1c34e903d1362176c2e685d322e25344a5a99e732d24ef281ed5e1336e0974876839322aa40f493d53bdafea4c3c9f5976708b64ebc2de5969b0721884cb489b108b648cc9d793bd27fa43bc7c7838f22aa4b3c4de5969b36e65a2bfad9c1261e461cbfa8ea11d465afc4d889b51d3e544c4d0982721b15fd6ce098a7261e26d4cbb98db32f240ccc0f985b0be2544c4d089b32fea59b486c90cf1d79607e4d9981f30ca0f7c87797c4afeb544c4d080f930b6629c98797f52bde513c0bc55ef934e0524ce089a7028e57bcc298fe9219e3af2987d8a9261e26f48f087cb10a661228f0d30f137a5cc4c5491e1134e448c4da51e1a61e26f4c5498bf23c24244c2451e1b10a26c4ce098a7109e212c4219117264253344d998af23c226847db97a12b06158498f9293056e5c2c8199062a63f400ca68938513693edec44898313694c3ec5483a3074a62fcce098a7261e6214c5591c3307242447db9289109e214c421931f13625334bcf89b323c209744d090cb072607d47de900b06b64554a10814701ee0ef48c292e09f6f5cc4c54909123ee263c4da50918f8a26d2b29c7c5131e) (ReplayFast.packedGroup 6 0x40cc7739731314e6404969977f223e25f44de90192e3e3c6c4d391c3258a3a34743905eae47560c07b97232e95569e7739731336e64c475791791d1652344d98beb04ba26d4c53977f13426404969911f2f8625f44de91f52fae524c9978b1d1b7240e4ad994b52b4e30e4c93963d135231e4be699b1311e4e54af098e101f203dc5dd93832e964b149c495d72df25bc4bc8967cb1c33b9cb9898a732024b4cbbf911f12fa26f49978b1d2032638478d8bbb134e3cbc8e19929258958f64de92c92ef658f4962548d936a629cc8092d3223e5f0c4be89bd314a5234ad391f113524b24bbd95a52b4564c6c9889b4a3e366244a295e1abc25932c98d9b7326256cc8f88c3921323b9c745965f296a569cc939677134240e4c539731223e25f499789bd2c4252ccaba89a718a25f5c946949324c22eb45f5990126ce31249bd937133ea26a463d92c923765e6cc9c963d3072508c5f0936b1fda2eec8528bc3188a2f749be8db9333a66b4620938f27125e44cae8f111ebe6624bcc9484b3eb3b9cb9898a7326266dc8f890ed223e25f44de94b3134e6404be195a7336267d4795997113665b2478d5931b14e3b9cb98911f136a25f44de99b731b641f48f889b329665b2478d89a6a0fb41f49b155e18d3a4f82773cee7314e26d44c7911f116222cc3e2940d2bc24b24af389a927f2522c7cf99311fd65e5cb2b55e1b14e26d4773898f0f8a447c459977f1342503483095e1296a639cbb3950d223a040407b89bd22aa617ca2193ed21da60e4a9993f8abc326d43e298a7131e447c459987e9dcf3b9ccdb942e9dcf629c77389b52bc248148fa9403135252847e59027134e621492989bd12fa244cb7092e7231d409eac190ed1352409ca1d93df1f6245bc81c817525ee061496592e2a04f31e44d497cd2c16524c81399e326a22c74948939521264c745f090a9189645d45ee8beb333a311c9b9993926d626d4c53977f1b72389c8198ea5331217dc2fd85f1224e26f49298c5126fa66b4aef8f091326613c7e6950f314e49e448d891925ca43fc9718f5b265a1b247f79920abbf26f4ac189a1326a15ac61c98152f22577c03b96b102e93f2ec538e27280626a47738fcb2bc226d4a08997b254a518492989a72c16524c58e9291272a424c98e966d18725f348138be118a25a04bbf8db9240a47d463c94a117d640c49a89085214a3124c0a8c4526f65e449be9939335a4daccf88993265e5f0c6fd8f8330464b8c22484592e8217642e690c09f075dfc4d08f83200a39cc8b899bb33ba3fa481989b31a6a65f4b359634a1832fac9488b1d30464b8c860844908b261c4c3a85b7236e17f44d9903332315d065f5964d0c0a3a9430c85b730e261d2cf8cbeb314e26a44da997b134e59b461c8c512f9a43b458e8db918f2528488f99f1278a50347bd97411f5624d479d93e50c4663e430285cd0d121a4cc5853e5b14e26a4c998beb2c16524c58e9291272a424c98e98152f2231e4be6902717c24294622937d335a33dccea903118924decc9c955b26a242149b5977f1c4e64d494693e5304634d4aef99912e7e1ddc96a947b25be40849c091b331064644a1d8d1d1d4a41d2ba0d291314e389c93c8947326a4454ba08393284662fc20b8da930e965ee4be8913083665ecb7099f11e1d504677389b5314e5dfc4d095e121da3f2c90291f5280626a4a5089bd12fa244cb56997b2dc2447ccf89411281a40cccc491150bf250a43f789b3315e476cb6883932c6607d477f85c52862579c7678f151e653b9ea0189a92942629c77389a120ce26f4a408979122656a47e389bd1352423c4d39885220d3f1e45895e7108654cc88b98391dc24fb2883d8a7290222c44bc910727f23f1cc3194d11e9156a6c5389bd13521584a4088b112f264ccad490f9119a4fe2833c9b5280626a483394a1131e63a4af398892a665d9c9eb58e99dce2684a0189a9314e263c9f289b303ea447c458993320ce52849fc90ed31d25ce479894230b8a5a3cafb93271fb63f8c82f94b7222e4edc49a943523324682798d8a7223e22c44d499331e6242e2c74d8a7131e447c45989a932665394ac190db11aa63a285cd0ed0b8a5a3cafb93271fb63f8c82f90b92066056c0ae93bea0cf5284c5398390c4628c44da898f33e25034a459933223e419c45988b12b7a3fac7cf93f8ab7b4a24421974130c13b9eb3b95c127bd500ebbf94032b66629ca1492c9136a447ca72897d23ea4814aa38ee7137a48a488a95bd2ef625144d3856b25a647ac79a5403934248f44d392c92942500c86c9005264a3d66c5389b5131e447cb278f5929a25a92992d325222a48f44d3928d2592500c86c914729262eb49358ea91d4240149488f29204a30e4a5098a72bc226d458e90ed1e364e54b9d844908b24304c3b931d229e3a94cc489b31a6a07d4ab4978b1f0a3e04ad398992a8e48a4bff93c5281a251c7bd86a3251646e4a3b94190fee1b5cb2189bcafff25f44de96812ffd5e2e62889a7204e2f8cbc58c4526fa26d478d84590892629c6dc909924de622cc0392af20725d6ca6885872c922eec5f598590d1646949ad99c9281a31ec8b0936d18824cbc9b590f0a64b4b2491e89a72806436480294a130464c9286cd23d134e4b24a5097b121b257249799001240a26d44c7964f278a5034b498f592312))) (q (ReplayFast.packedGroup 6 0x53ec81893b5246a48f484c8f8f283e2f8462489a918f242147a990a526f6582cb4e8c453272524c9be936b175a66b45e1939f25124ebc9f48fff136a36e4a598fed137a6424adf959128bd4e7e9cf93fd1ef256dab70d8bf134e5f4484b93ab13525b84c5393632e6241e4bbf85f51dc22682b70d8a7317e269cb7089b4a22b44541a298a51365445688a98bf134e5f44c5389b531b626cc19f96c3028e5b849f683771eee447c4a2897d25a626f4a5990d29eef5cc4a148f76adc34eac8e196e113795b0e7f693b52d865cc488f894525a629249d592c4b17f62fc77389b0b17f62fcc8a9583135248e48b7891b0be25beaac1d8bf2b06116cbe8942320fa5cc4a14817102f2477c0a68efaa0fb629cc8a98bf20fa629c80297d12ece5d4cb2f8e8b029e05347f4936325a62444aa798a0b17f5f44c539423317e4fb4a17954f26c550bea11845b2f426454c4297312fa2508cc5f93ed25f2116ca1785c1276e3e2cb1289bca85f50a4b98845b2fa24a242d2942f27d2477c87698e2a76f4edc32e975d25715f46be889a718a25f6c77389b108b6340496489a9314e389ca1189b5281e5cc4745911f32026084be18919137a4a948f899a528c226ccc1c8a312f9a5da4c0c8fff2512625aa07c9b52fa231444d397db1dce34044d892c91352629c7139423281e26f4952946132665f0cbe6951325122114b268ed121b660e4c30564d9dce26c422d97d1134e1f04964964d2095544ec5395131dce26c43e097d1134e116c96489a928465e0c2c0858d0b1e161c87f91171232412c831990131f66624a1490ceaf9b26a4a458db918f22facbe6903126a22eecb05949321362f848528c4b22ea4decc9c936b251a2eb45e18bdd333a311c9be99ad2ab64d5c7da856f1da259b4c768c3923e660547c097892f22649cc205933b14e4b244d489b52916544c77389b10f825f444d3845b2846447cc99991d281a579ca148f8f30324ff443e88bf1f3a5dac7f5540fb14e4b244d4897d224e64ccaf3887d30315f4677389b1259226a4c5394232fa226d43e0982112fa449ca0797312d5a5034af385fb0bf21fbcb1985c4ac9b4b244d4884d108a579c88b97c32c9a46649eb53e1936226a49f0969d08b62204777964d0b9a1a1ca1d930b0e2a48cc31094cca8776624a1d57d1937a52ccbe898a71c4e4a94a3091c32fb664d48988ee717d64b24a118bbb3202544cb98942913424ed49d093e9318a4fbc1bc957328863b5c75c97b12ca23fb478c8d1b2f0f5e1c63c89a92f9a40c49a88bbb2c16524c84d8be1214a312c8ba97ab234a64e49b58c45136a522ca8989b10f8236e458e9335272a5cfc849938320e24e4c7f499992002674c69a58c5935226d4c53948b2a263b9c4d887c11b72389c9529461137a470cc9a98c5266a64a4b9f91491fda4b14b5e8eb91e1a3fa492d900131ad4cd663c89a92c16524cbd591a532725f3484d8be1214a3114c4289b1266a314c9be99ad2ab640c49a88c4b22ea4daca458d0120464dcca799609302a22fc8f99791324e5862898d7db1dce34044d892c913522facc538e2728462eec9698913275626f4c9a94b32fa24b1489889b51b72544cc94937398f226a4be6903126a2582ca49909b17c242946259175175a2f0c5ee999d188e4dccc9c936b204661dc84e92df18864dd4cd6955b26ae621458e9827266a30e4629981520425e449c099d519ee46cccdf8d2d1a5249ac8599355292d5f6e77399cd136148d691a97daa19f3e3c9cf54239346629ca1193632e62433ccbb89a31dce26c422d9734a84765dc4d18ee71362553ca1193ecaa9f268caa793ab322a269acbbc9a332ee03e44d095c12cee4f7acbbd2c91352268c77389b1314e65dc78d98852436246c91c916f134e5dfca1496fb307e412c2e985f5275e66c278dd0cf32ee3c6caae98c5259226a44d18ee71362629cc8a89a7337626d4b41902f224e26cc4de910f254652cc74597b2ad074454be19682a05f268c4d8845b331240bcb2685d30bb64ebcc0259bb93463b9cce689b0b36326a44d189b108b6629cc4299b13376246c91c89a71f1e5beca4d84df30f565de4d18ee713621f044da4f1b9e3605a481c89a31dce26c422d89b532ee4f5a78dcf1b2f1e26d44d18ee71362609c0ba942329ce4edc9f789a72c4a6452bc7d78f29424b244d489a31dce26c4c5389bd136a67344be9127222a5fbc86796829e375cc478d89bd304226d278dd7311346629c96489a9223e5f0ccd88ee71362116c4da8f1b2846269c8e193eeaf1f268cc53978f2e6264c4be1911eb2634b244d489a31dce26c422d98a72e6266c4c9889bd136a3c6ca2e89a6b26360844da51f3a9a248c48f94ee7b14e3b9cb9899311e1226d2c98d8a71dce5cc488f9931131e26d2c98d8a71dce5cc488f99311d5e45e48fa89b512fa26f4c808e8b25a6569caa395d125925dec35192292b455746c539931136a569cae890331dce5cc483e9547336e3abc8bc8e8b291a26cc5f5977f134207d412e8d3532024b4c88f97c312fa26f499791f52fae2c746dc89a918f2522cbe6869d0d2e649461c9723203205a403b97b1272655a4930915527ea3b5476693c8a4c340c49a88c4922ea524c898992924c22eb48118be130ee42945e28c4517ba4dcc838999d327231049b59999271e656cbcf8c50a033) (q (ReplayFast.packedGroup 4 0x1f144d154e5a22a26d44c789a329ca4fe44298ee7136153964da89a329ca522c88a898f223e22cc7f59885211e269a7f5cfeb1f3e5032a72d4e520d65cc2a72d11529ca26d2835d1151166447c4c789b4ae6326d44d49115131e447cb98906b134248f44d3911520d626844d1898f2592593cc3f940d278a3d64bad93291ef61f7c7d691892fa6451288ac9a3222a59dc4d095b3207262fc4d397d1314e52d49f698392e62447c9b192d3149258eac1cd7d1296a4fb4c1c91151dce26c422d94232ece5e82a5ad1152cee268477389b1317e269cc4294b524625344ad9903908b65f44c5392f9212e4eac8e189a926c626f4b9896651d225d9c770987322a6174c9d7919927c23e3c9dd93fd24661c54ab68f3aa22b3b9c4d898bf134e5f44c538ee7222a5b849f193ed1cc26294bbf90792852447c4a292d3149226f4ab994b32cbe431cb188eb91cee4332a14c9a113665f449f68beb317e269ca11973128523ddc9da9235247a051c7f695bf2e624ed47f689a91dce629c71389b5339a449c4de92a5326a55cca5993a128c20fac8a48eb92f0d41e6c5397d12dc25dfc4d09079307e629469a89b32a8e4fb4c1c91151dce340422d8beb317e314c4d38e2728462eec43b97c310da21f48c785f51bf6447caf48bd52e625eaca14893520c2) (ReplayFast.packedGroup 0 0xa7298a7134553964da94e5222a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000110022010000000100020001000000000120100001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000110022010000000100020001000000000120100001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000110022010000000100020001000000000120100001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 44, 53, 56, 96, 113, 128, 160, 169, 173, 184, 188, 220, 253] 0x2000000010000000110022010000000100020001000000000120100001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
