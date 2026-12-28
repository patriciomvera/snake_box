import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b924c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123896)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb4561234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x138840)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043e861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1005f93f0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1288a0)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394668c5)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133836)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c460881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12c828)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12f82e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x12e25449883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4d81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdd5b3364)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10de14426)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5a034)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc157b2f4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10760740c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11ee36270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1025fd260)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11762726c)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xde1ac33863)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x87)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbf57723a)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126645274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xca58d240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x109151) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x114621440)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x131832)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1348b8)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x72064)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc357f23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd4da2246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb5563234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c63867)) (.fork (leaf 0x20220430841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcd593242)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe65c5250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x85)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11d80a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x125643484)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3785f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe35bf37c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c264)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615428)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf7de825a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e88c)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12964b276)) (leaf 0x10d1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 48 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758730c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13583a)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10d197) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11fe38270)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1ed)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x105169) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc05792f0)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043f871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf1742d84f03e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x114e22442)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a844)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11be3026e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110619268)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12e82c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc3d802fe)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c8c8)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c638a7)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe5dc4250)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x120810)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe35bf24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x113e2026a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e195) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12681c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10e615266)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5b036)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf75e725a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e80c)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x128e4a276)) (leaf 0x3c43a8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11620c05803)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132834)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11f637270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xced96242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe6dc638a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x104169) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c124e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12363f272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd259d338)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10416f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x73066)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13c848)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd55a3246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11e635270)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce38c63867)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x101dfc260)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xe65c5388)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d88a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x125e44274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x134838)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x6a054)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf85e925a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x129e4c276)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1f636c5d89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x115197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139842)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe75c738c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5602c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043f861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x128820)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e460881)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeadce252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11a804)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11c63126e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e8ac)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12be50278)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4727a2c8e302353d0e47380449e83238c01c4f3f84421b1c47c4f3d914212ac3194f3b91f622ec36c882a9e7308e41c24f378c1225fc3034f358b2a181a799c60b0b0a177a798cee50cf6199c3534f2f8ab615744844dd59baa3b32796ced70946125a795c0d711d93ca65e78edb17a13c9e561858d15893c9647981f90b3e192a791c06900c53c8647785e10bbe1c6c12a8461006a23aa78fc16b0bc136a612b8da904bd3c7647785df12ea177278dca2f14623c6625688f09def2ad476c8ab69de32b4c56a8ef38b42168c479812d11f53c06561893d15893bf65778af11df3053c2df88ee9deb2b847708ae29e0713dc05088f49e2b2a8454f8a73126e29d2787ca89019a2a2a78bcf1715362a245458f091e2e3c3477f8a9b1e1e292452c8a6b1e2e3bfc7858a9b1e1e2a745408a8314e629d45338a571e2a291a784ca5d126a297a787ca8b151228fc4958a409e2f3c5c7878eff14b63c345268f09147a3c145168f031dea3be477e8f011de63bc46c38d8513793bc677889ca9de73bcc4ec4f019e02278a77ecefd13e13be677c8a009deb3bd45084f039e06287a787ceff1e1a3c2c7828f0714de29c452e8a5f14b229245258a3f148228e45138a191e1e3bec77b89f913f627d44f48e3d13cd3c3e5048a03140a034c7874f179dfe3c347858a85150e29cc53a8f1314d629645258f15946e28bc4938a309e2729d45398a5d1262297a788cf1113ca3b544f34f119dee27a2787c53511d93bfe5278edf14a13c367858f0914753c2e7858f0d1dfe3bec77b8a0b141a28144fc89fb13ea27a471d89e69e1b3c1c50d4f0b9e0a28a2784cf091e0e3c0c50e4f099e0a28aa783ca131dba2852782ca211dae288a781cef51dfe283a77acef91dea27fa77ccefd1df227ba77ecf011dfa2782780cf011e0636146c189ba9e073bc44e44f019de6275a77fcef51df627f277acef91dea27b277ccefd1df2277a77ecefd1dfe360c6c089b89dff3bc44e34efd9de6275277dcef51dee27aa77acef91dea277277ccef91df636046bf89b69df73bc44e24ef99de6274a77bcef513b63bdc77c8d7d1af626ca77ccef113813bde77989ce9deb3bd477b8d7f1afa26d277bcef113853bd64e88ef391ce2732778c8e3137d3bbe004897300153bb6004897100153bae004896f00153ba6004896d00153b9e004896300153b96004895300153b8e0028919000d3b860028917000d3b7e0028915000d3b760028913000d3b6e000891100053b66000890f00053b5e000890d00053b56000890b00053b4e47488e512093b4647388e312053b3e47288e912013b3647188e711fd3b2e00588e100113b2600588df00113b1e00588dd00113b16466800a9d87232c0054ec19106002a75fc88100153af643f800a9d7721f40054eb990f6002a75bc7dd00153ad63ed800a9d671bbc0034eb18dda001a757c6eb000d3ab637480069d571b9c0034ea98dca001a753c6e3000d3a9637080069d471b7c0034ea18dba001a74fc6af00053a7635680029d371aac0014e998d52000a74bc6a500153a56351800a9d271a840054e918b6e001a747c5b5000d3a362d980069d1716c40034e898b5e001a743c5ad000d3a162d580069d0716a40034e818b4e001a73fc5a5000d39f62bb80029cf715d40014e7989c6001a73bc4e1000d39d626f80069ce713740034e7189b6001a737c4d9000d39b626b80069cd713540034e6989a6001a733c4d1000d399624a80029cc7124c0014e618922000a72fc48d000d397624580069cb712240034e59890e001a72bc485000d395624180069ca712040034e5188fe001a727c47d000d393623d80069c97113c0014e49889a000a723c44b0005391622480029c87111c0014e41888a000a71fc443000538f622080029c7710fc0014e39800e10f40024e37800e10ec0024e35800e10e40024e33800e10dc0024e31800e10d40024e2f800e10cc0024e2d800610c40004e2b800610bc0004e29800610b40004e27800610ac0004e25800610a40004e238006109c0004e21801210940054e1f8012108c0054e1d801210840054e1b8012107c0054e19801210740054e178012106c0054e15882e0022709c4150011384620080089c1f0ffc0044e0d87860022705c3c1001138261df80089c0f0ef40044e0585c20022701c2350009380611980049bff08c40024dfd845e00126fdc22d000937e611580049bef08340004df5841600026f9c209000137c610380009bdf08140004ded840600026f5c201000137a60ff80089bcf07f40044de5827e00126f1c13d0009378609d80049bbf04e40024ddd826e00126edc1350009376609980049baf043c0004dd5821a00026e9c10b0001374608480009b9f041c0004dcd811600126e5c0890009372604380049b8f02140024dc5810600126e1c0810009370603f80049b7f01f40024dbd80f600126ddc079000936e603080009b6f017c0004db580ba00026d9c05b000136c602c80009b5f01540024dad80a600126d5c051000936a602780049b4f01340024da5809600126d1c049000936860028023000d367e0028021000d3676002801f000d366e002801d000d3666002801b000d365e0028019000d365600080170005364e00080150005364600080130005363e000801100053636000800f0005362e000800d0005) (ReplayFast.packedGroup 6 0x448e61c8c4d189e30fc6208c3312c230aa890ced3223f3b7c768511d8d861db288dc45b0bc144662ca8604a22f23e47538ea11019445607b8ed0a227196c32c8fb4a2231d0c882510f91e2162c478889f0d0618ba886c4a50c65442e31788f0a213162c31751079a120d7468551058e923b4a881c8f91d623aa4408510189d2115422850ff8a663ec287ecef31fca19140d350fb91e2228431550f99a120d4468550f78c063a0472f8ed2a1eb23e440989a3102943ce4768e6d1cee14fa878d0eb0cca400a877c76311ed43b631388f09d0317fc7408602a1d719a43368fb4a1d30a541478ed0a1cf1a4c2cc85fea1cb2ddc5bc867111e1438e0d888f29e7323f41d58f38a1c323bc0a6839702dd437e2ed88ee9df33be42e088f4a1bb22ac47850db91da150473490d98a9a3b4a86bc25f1b5223e418e83151c02378476850d59bf23b42869c38b072a241a868c6d90efd433e29388eaa19b04a40d350cb868e0d2476850c9812e026476650c7860a0c0c7664e6991da1504734853ca18b3e0412c50c38eca23da860c3e305d60f6285fc80f11f142f63bf8ff50ee942ee2b5856d121142e641f883b107220f476985650ace242285bcd091082342a85ac7a10f4a3b4a859c98f0f6142c61c988fca15f23e41a48117063142b647e838312be0df2855c8f503ea050c7e44f939f260df2854c8f307ae0f3c0d350a796ee06ec5bc50a58df23b3a851c59b1d9d40ae6a58d4d2056228c47b50a18c0e25ec302509f91f60eac1c0509d8f361e54769509b91f61b3c81f909990862124484509796522cfa7e6c5bb1f9942563bf89890ef1424e06d88eca12323f417b83ab20f9423e3b688f6a11b1b644398ff0a11723f417b83ad20f942263bf898b0ef9421e27887b0a10b072c47a5083905e269c41950818b0215e283fc8fd06f625941bf507d86f623f283dcd371dd234e282cc7c120b141e64a681caa0ef23b40f780dc9feb39b47fa507591ea07b480450738dea1ec2838cd091a1641be42788511da541b636c88bb0ee941ae06e88eca0d33b4c35f876ca0cf1f3c7e350658d261a54795506391da24a406b4fe59fca131c476506198c231d274dce9b1d9d417e6668ee7199d415e6ab9056a0bb194c479505b8d9e3b4a82cc4ed0dea1ec2810d0211ac1415e8108d5ea0ab20ec41c8908a0a713b429150518b76413e2cd8fcea09b23bc2f385f10bc1412e349868f0d3640244795049906223ea822d0450a85411e47785e70be2176a81ec5090a1e40f4822c97b0a894106479904111e1410e45e85971055410632c86529d0f23bc2ed8e870bb140e681c88eea07f23ec41689b1106140f6284850f0a85409645d9024a02f405c479503b89ce125a81cce8f1d16175a81bc5871da540d6366877ca02b231480a503391763f1c7e98e731da540c63068606a05f18343088908a05b34241a58d0aa057352c1f58d4ca05321e41bd50278e6a25fc39950258db21dd2811c797121140866ad8eeb1ab9407e37c86b30d6140762cf882aa01f403c476501b91e622fc3245019875623ea80bc8bd202b167c32450138c22182c7fd8fd31da540464798fd1117e3f4c3278e831da5403e29e898d0a7d40363698ecea01713c4290500991ea06547f450079cea3a2476950058bfe267430050038e761cf44845001868a241a7ffce771da53ff647785d9133a175a7fdc8b1117224227fcc6d30e553fde18c895906353fd67598ed29fe72ddc0d98b789fe31cb44d5872a9fdf1b1444e880e9fdb073447a4fa99f5223da7f5c8fb1f6e3cea7f4c1c911e93f9e27884969fcb01dc26488f29fc7074c47a4fe185e23cea7efceeb0596100a7eec23b046e3b327edced31f6a1b343994fd980da12bc47b4fd791f20c5418e8de1068e3b427d0c23f1f413f56477845d0c1e17827e9c7751d4a1dea7e8c8f3117e19227e7ced90afe15e27e6c59b0bfd3f2e36b87749f93074c4a781cc9f8f1df44d4877a9f8b22ec3ba4fc3913222bc44b4fc18cca18743534fbf8cc63ed27dec67b0d0224227ddc72f134e1cca7dcc8a1114a0ada7dbc7ef0fe23b3a7dac73f0e723b4a7d9c8f50816066c0ad81c89f6314944754faf8f921f344844fad87ee23244794fa78f0a3e9a7d5c7bb0f6624227d4cf8f0ed23e9e3c48ed29f4b14a44754fa38c063e6c47d82f7075e0e127c5cf891f163e8611e8ecc9f3f01d40d34f9d8b361fc42bc4f9b8c1226643014f9981c2038c7684f978d8620f44084f9591e606c449f81ac9f270bc43f688f89f233bcc323807507f6069a7c7c8f70eca3aac3b44f8d87ca18a27c5c8eb1f120b4c766821304ad3e2647582d300d202fa7c3c5990b3623cc1fa88fa9f0b23ac169806d017d3e0e14e829b1d993e0614182891da13dfe6bc8d889e533ca45ed4f7d9e522f627bdcf2917ad3de67948bd49eef3ca45e94ef59dea2bb27bacef515d53dce77a8ae89ee33bd45734f6f9dea2b92778cef115bd3db67788adc9ed73bc456d4f699de22b627b3cef115ad3bde77b8ac09ecb3bdc55f4f639dee2af27b0cef715753d7e77b8ab89ebb3c5c5584f5b9dfe29627acceff14ad3d5e77f8a549eab3bfc5294f539e1628da782cf05144d3d467828a249e0f3c1c50c4efb9e0e285a788ca091e223bec4fd4f4f9e2227da7a6c8e909953d2e47284b09e93239c0974f4791c6)) (q (ReplayFast.packedGroup 6 0x30405f8255124643a274bc8ed0d16150474b86009bab23f446a88d711ea0dfc1c2815d1ba9497e76c8155024e044292ecedb0dfa1b54358525b91ea05347ae52599dae127424b525791ee1e7488e51198c1644628aec89f11f22294450915d0639495676c82e90226044288dc8ef0c1e446a85cced7011e01d40315153913e454a880ced52201420676c9080a17720e441d90bb2171407e76d901ea4a73b5c81d4fe185ca3f827f3ced71fcd40f681e88eca08306548204f339e6623ba928c8f3065a0ccc0d34f2583de3c92927cf110d393e7676c8f9ca2a3454447e524d8a063cb2925c8eb0a46260c7d2509391e218c44c2862ea0c7418c8494ff79fee23e2828c7f120a1492676f808ca48f0cdc47d52458ca223ca921c64d11e5490631688f0a47f18ac478523d8c6223c291dc64f11e548e677286a6a46f17844775235856e23da919cedb0d613ba67748884a463204447c522f905a23ea916c83511f548ae41788faa4533bac46752279dc61bc2912c82b11f5488e41988fa9ddb3bb42095221818623aa90fc52111d5487628f88eaa437148c47552199dbe139290bc76b11ed48563b388f69e9b3f947a64f499de63d22909cedb041d48463b488f6a41f3b74247520d9dce1f7a905c31511f1482676c8110a40f0ad447b5205857223da901c2bb11ed480615f88f6a3ff3b9c17151fd857a23da8fdcee10b7147e676b8062a3ef02f447551f5818e23aa8f9c0bf11d547c606088eaa3df031447551ed9daa00928f5c31d11f147a618988f8a3cf0c6447c51e5862e23e28f1c34111f5478619f88faa3bf0cf447d51dd82e623ba8edc16f11dd476676e8056a3af05c447751d5870623f28e9c37d11f947461c088fca39f0dfc47e51cd9db215e28e5c1ab11e547260d688f2a38f06a447951c5835e23ca8e1c38511f9470640988f8a37f205447c51bd8bba23ba8ddc5d711dd46e62ef88eea36f176447751b5902e23e28d9c62911e146c640688f8a35f035447651ad839e23d28d5c1d111e93f267e488f4a353150c47651a79dae125a8d2c54711d9468e29e88eca3431514476519d8a7e23b28cfc54111d93bbe7778418a2830d341a989069e131664479518191f2219c86e90be9ec73d8c8c08aa915562a8454f8f151e1246045548f15153e2a84555855311da2a2c5478a79228229747818a5e9e1323ac07488ed15122a3c53c91411e0b29742808a5ea30346047828a8b15123c247828a89233e46048ce914114f629847aa91271e363d4477d913d1e9e27cc48e89f4a33f3c14544918111d629d453c919d22813c265398a791e1245028ceca5d012a297a84ecc8d213a323a8cdc8f1095622842c68628a33305b447751978482090c766519591d619dc2558fb09f8b1b647e251939646184c5924fef9fde23e28c8c7d30dea1cca8c7c2ef1d99463677784090831462e06c88eca3133b5437b847508a13cd63058f34a30f3e6c740860f1da546163cf87a3121144f689e8a069e0b3c14549502ba05635428c1d02b1a9d46067828a949e373c6c5195127a24e290a8bfc8f1095245f6478865b0c5945ee61f828b188145e65bb865f16f145de47e839122c20b941c15175991a1e2c647517380ea1f3c47651718c32062c769916f9dc63b428b6cbb51e222eca8b5cb85170e2ddc5bc8b6b12a22d8a8b4cc3f0e8231028b3c64911e5459647580bf125a02f28b1c7bf0f7208e412b516190ea0ebc47d515f84be246c12d515d843a23da8adc8f3035e44b419f8dbf2195456647e82fb22af0eb48a8515591362264484515391f2228445288f7043a0c528a8c38312ba0dea8a7c7870f0624228a6c8f904360d1c18c514b895612bc8a4c8eb018e246c061514791f208741f18314a28b23cc2628fd0a2870ed40a283869e231a4447a81f303f223cc34b88ec9ebb23d40ed90849e1f23d40ed81cb1e2706740cd8ecc9dff131429e4f0d8b3e17fa785c2c90f1623da78bc8f905d60e3c18a4f59867623ea7adced508a13bde4788631132a18b2778c8f1113e3bd62c186289beb375c6fa8ecc9e0323cc2cb86590c9944fe89f8f011dea3bc47b28ad11dee3d6c7ac8f171e163c3477f8ab1153e2acc52e8f131e1e297c52e8aa1153e28bc51880a30a0e23aa787ca3714963c3c52f8a5d15422a7c51f8a41019614b44764f0f94b2291c52b8a6d15023c3c54b4f599eb2299c7ae8f1514f93d6e7ae8f151eb62a0454c8f1715653c068988afaa27f2c3c586913f15fa3c0457f513f9eca2b347b68f751e0f44c457c4f659eca3c1c7828a99227e3d6c5414f07955e3c145498a8915162ab45508939153d3c1689f8a7f14fa3c4c8a0cf5714c544fe7ab8f5914d13d5e7ab913f22823c14783913d1e21450678d8a34a27f449c522513d940611e4502513b97823b945e1513997f63b8c5fe513798121c04605513399861f446605135a26a44cc47c8d2310d2349289ac8ef1a460e8469251339a4642c4692502ba056353486e8d4aa05740ac47c4f539ad23bb46b54efd9ae23bbc6b94f5b9eb229b47ad91271e1a29227accf591dfa3c6c7a94efda24e291a78dca2f11e228c478d8fd911d544c6577913115de3bf447a85c115e144c64778af102a623f2897cbed0db62fba896c1a711e544ae478889f2253162c3145127947e3f945205125953e2a842b785691da5) (q (ReplayFast.packedGroup 6 0x13144629166a69b3b4c7588ea92361437645690dd11ed4c6647b84a926314d2e72e8e5924354d268d98e7122154d1e3a7874b12114c4e47c930526254d1647c839711de162c43491bea68745848e753419e7e087c47b5105a20a19ac3379340a20b199c33786710cd6441448453418e9a3b4a99fd161076a1caa99ecdc91b8a47ba99dc6bd24b94ce647c91bf260a395472d91baa66f0e5c0198256a66b165c9225333a2c2473a998cec31211477647791db12764772997d16107561caa996c6c32361494e0828103120d43fe47584a121fe494a995c8731e194ca62e285c31d9d4c9e2e391d2a64b1ad43649232a64721c43088602a107420c47d50f78e561cbc75190f6a643173c2e990bea63f11647ad531d84b2255c12e531b91ee128c454931991ee1b14970531791d6129c2a58fb0a62b3b4c7da86cf0e694c4e47c91b5237e1b04988c5891da54c3e8df8ead217d3d2e2c4923ea60723dc9818f4aa61b1f8c3f28ecea6171ae4919530991ee12a49208e7924214c1e35b925ca6031f8c980525f8322497a982c83d107e3b4a92cc4b524b14c0e0368f199e3223aa980c6bb24b94bfe8e989452385463e176918ea5fb084c90952fb842e484a97cc12724114bde18082ff1d994bd610e839d04ad4bce17a92f187c60f62977c7110e2e42fa86ed0dd07d623e2976c7e11f260e3c47c52eb805205648f652e98fd21fac76752e78fd21b4c91952e58f7e0b5447b52e38f7e1ee43de88eb072e00cc12c52e191ee1ee486152df871e23f41728f38a3eb23ac8fa892523e14b760359220a5b733a467f52d999d233ea78dccdd19723c6a96bcc9319494b5693d8c82a5a731a464152d198d231f2967cc4518b14b3689b8c2ea597306c6175139983630d289dd13b227149c65be8b92a4f32df45cc4f79a4de2d9a7bbcb5116cd3dce5a88b6c9ebf3d7c59f5131a2622c6a93bcb03163549f68988b14a5032c0c58a5283a4fe4a0c653527fa4fe4a0464a527fa4f649fc63f527ba4f649f4635527ba2da49ec62d516da25e45b4623512fa26e44bc6185137a26e49dc7b98f7717c944de89b8c1ca4ef49dc7bc9279175549de93a9277172949d6939927516fd49ce937927316d149be937927116a5404e306860f202549be7af926f16813d7e7b38f5f16553d9e8988f67162d3c8e76b8d911f063c8a898cf6f22622c12964cd8d1b163b540218fdd00493f0676b809700d2064c0314ee58cf63b947e05121852a1d1c3a8828f224145c630a818922e14b1e2e187e51db2166c2c18578a077127c76b84c120754b163ec84cea587236c25952c191b621b295fc8db0ea94af616f8298a5770b7c02352b985be00ea95bc3fd06d940ae1fe81209ea710441dd513588220daa7abc41102613db67b68f56a24f3db45479127226a2a9a7b7cf6d1ede3d4c548507ba0f640aa899d13320554a1e83d9286a56b44cc94352b39a0e345a958cd051a2d4abe6838d14a55b341468a52ab99c633d2954cce319e54a9e6588efaa54b322465052a39916327a950cc89193d4a7e6308c76a53b30ec628529b987a314294ccc3d18a54a5e7b08c269e532e7c794529597423ca2949cb7517114a465b98b88a51f2dd45c5528d968e2d727b2cb4916bd44fe89f8b369ec744fc59a4f57951e3dba7b6cf6d1eae29927b6ca6114f53dfe6b18f7e9eeb358c6b3528ba5162c7a783d28b163944fe945913f16413dc67b88b06a5174a2c7838f751eda3d8c7b28acea5173dc458552899ee22c227bfcd651efd40866ac9020a057352481552879a8e40aa8c1cd4523054a166a19182a0f7348483d51339a3e41ea89ecd1d22793d3e68d8f4e9df732fc77d4f51997a3d4282fccbb20be44cc663505fa0be334a941cc91250331ec93fcc6724fb315c93dcc4322db30b4897d13718313d865f58f609ed32fa47b44f6b97ce3daa89ccbe31ee544de7bb913722722f848978bf0a27344e45ff5137a26e3032794cbb11e513df65d78f7c9ef72eb47bd513b97523de27bbd2791eee44ec5d3916d176d44ee89d8bc4a4f32e4493bcb7b24eb2d94939cb4f24e32cf4937cb271ebf2c4c7b3d13116013dbe5529126a26344d48988f6f1ece2b1c5518f5ea26344c45795135951a3d4e5308a769eab27d47aa4efd93e63d527bfcf7f1dfa3d4c6b74efd9dfa35da7bfcf7f226a3d4c6b651359dfa35d283dd07b1a6a44d4695507ba0f634fa89ed13d1a6644d4694513da0f634f27a7cf4f1a6244d46934f4fa0f634ea77dcefb2266332a77dd05f19ad3d467a8913319913d4682f8cd49e373c6c8998cc49e37417c6684f619ec23c6c8978bf89e3744e46034f61a26e30527b4cf691ec244bc5fb4f61a27230127b4d13718253dae7b58f69225e2fd27b4d13918053dae89b8c109ee73dcc7b5912f17e53dae89c8c009ee744dc6074f299e523dcc8b68bbe9ee744ec5e64f7d9efa3dcc8b68bbc9ee744ec5e54f7b9ef63dcc8b68bba9ee744ec5e44f799ef23dcc8b68bb89ee744ec5e34f719ee23dcc7b18acb1ed53dc68988af6a24f449c7b88f691ec22b22893d13115e93d567aa91271e363d4477d8f4f227949b62c788f0a4d7118401a88eaa4d30bf447d82f10fce23e2933cd2d22c234ba932c7eb0b064732931ccb7196a498c65a82d5196d498e3df88f6a1ab3b6c12f8da921aa083a930c8eb0066) (ReplayFast.packedGroup 6 0x23ec76993050d9e4122a73c8ef03b605348cc54e590ea41f29f7c6d527dd538e90a899f2421538645e9437913a50daa6fc8ef246e53764c990dea9b730fc8908c40a8df1ef4a3754d988ee21cc39554d7851200bc12e4fd99fb223c2a6ac4bd0ef1534e47884a90cda43b2a68c8f5028e3d72a67c8f3117a167c92254cd9542154c54f54cba60a1f8484154c981f203dc86954c78fc24c148df54c5a5d2527c76754c391ea055ca60c1ed235552fe6888d13216e33e467e54bd913a4ff484794bb8d863b4aa5cc8ef08aa52de33f91b6a96b3424a448d0aa96723d40f78093235952c6a4e8f551ece464c84b54af872e0534a56d1d312d2473aa55d2e50f6152a647a81db029a3f8aa53c259294b0a141438906a94711942298f5aa94323f41cb814523a151ee47791bd0c1e51ec769513f8de61bdc767549b90820d6c47d549f91f2227435d90be9ec73d547b1949f16223c9ca4d913ea93f3c1c89f4f27a81e2bf277ec8fd19b249a466d4f5595863d545618ac51dfa3c9c4784efd823223ba7aac8f924da2b12933d26711f95276a4e8f5524d63bf2a4ec8ef1dfa00dc7aa549b9ee24a2aa4cc4fb097e469aa4bc8f5012607d49f154959b7a36ec9105493829a0eac1c3549189fa11c498f548fa3262bfaa46c3ab248d522e0f093c92365522642f885d1da5399e47888f30cb63c54733923aa90f13f42388f5aa90b2a840748a9ea88f511c91154838d7242faa40ce631c7a3b3aa3fc8ed28fb13ec27e8ecea8f751e488b90bd23614dc69b888f2a8f33aac750877ea8ef3abc751877e9ca3394472d919ca35346a472791a2a6ff3a9c9bf547591d6153472c90cea8e7260490d537991e612e49bc54718a9e15444844f3f91ee3cfca37c4ab218551b64c1908ea8d73abc7549214a8d351844c08f4aa8cf23b4769846d21b55196013803d23d9518e1d683869e9723c432c8f4aa8c323c432c85892215517e36c8836a8bb23bc433858b1ff9516e85888f8a8b323d4343867f1fda050c4774e89a3663a24920537591e219fc9ba5457844e484aa2ac2d50f8e23daa29c02b23d9514670182cd1da1513e72e8e592439513647684c5201d512e30585950c0151267418600a88f3a9c912544587b60f62a21c5570aaa24229e6ce6f2799510647a81db029a3fb2a1fc8fd029a50f61c891d2a87707d447654398c16164c79b54378fc2225aa1acef31e6d50ce8b0872ea8630fd41ec4fc180ea3f02a17c8ef0c1616147998979246d4ece03893b2a85739bca158f14a85b0e2448353ad91ea07b49d6542b9cd639d48ce54298c163b4a736c775274a1dfc7368ed2a84f183430154259fca44b2a11c8bf098a1dd2a10c8f10cd64f0a737ce6f1cce4672a0fccfd1a1950765bb866116f1449e1cd9126a83723c432d84a91e295066478867b0cae424a893c3e91dd93c56478923f132249027b6cf6d1e2a449a9e4c1db279223c2a0bcc1f18655056591861b1649504e2c28f3d8cfe3cf2a08cd0910be342a6d3d2211b4e47caa07cb23030e2c92a06d39123d5502e9068908a8133e9c84a8fc70da212ec769540789823b3aa02ced51d99500e47d8f5912b64782a00c78909761dea9ffcceb19f94ff647888f71ce212a487d53fb9eea3dfa9e8cf0d0b3e4f429fccb230c322c929fbcb4d16a94fd647985930c0e3a3482e53f391e6164c9228e8d0c0d42d664690b5191d39c673c8e7124214fc691d8e8322cd4fbe35b9232a7db1c9c438914f0efd4fae0c881931d994fa60f58feca49301cc92453e78e5e269439853e588da1cba9f1c8f503b6050c7f653e192fe3f6a9efc8f10cb24f0a9eecc6518d94f6e591861516494e5647d8cf9205a4ab46808d1127294e461a29390a7b31dfc7368774a7af2ddc3358b78a7ab077c0ec8906a7a715ec8e653d19ca2181a9dbc657276d4f3e23b88eca79b43cc90853cb8c1618243008ef920514cd6479865926694f262c588eea78f076c47781e1221223c29e2cfd9095647ca9e1c8f103c2076c885858511dd4f065508a9f01f6040476853bfa39a3b3a9dece8b22154eee7698fa70d9a1e029dccef911dd4ede32e8908a76b321464d53b380ca47e29d8cbdd26822f7a9d7c8f503ea4eb60ab8fe8a7570eac8e153a98452484a9d3ce551c9a46729d2c6cd0efe3abc39a53a3a7363e9c3bd53a183de40229cfcfb51da64e763668734a737262c25e936ea73346dc72b91b8a72f3c2c7685395a56a44f481092851eea415c7bf53938b1646ea9c8c343120d4e3e7298e5d23394e363669026a08306544799367131641029c5c65b1da54e260f788eca70f16ec2de8ecea70b2d545b552ffa5fe23f29c1c4a3234d4e0647e83ad26a94dfe759877ca6fb11dc846537b91da13143bd8fd31ffe46a29bcc65b24754dde254876ea6eb16148d953738d9a3b4a9b8c65b097a48ea9b6c8ed0faa4db29b7cfa71da61b343bf536d91da131423b91a2a6d7127c8d3536991ea3fa44a091aca6cf23cc2c9865924894d967488e8524894d8e8d28989233d41a647b8fa91f4e12a4834536191fa05349afc8fd072242b29aec8ed0a9612ec8d45041832a41044795353a6a623f29adc4c1234d4d6647587c508be4d5a803c54d200d4d5e47584ab0cfe487a9aac8fd02ae41f29a9c157076a41f29a8c8f503b207a48d650418b2641029a7c8f30b3e)))) (q (q (ReplayFast.packedGroup 6 0x1f8c99d5345871e4d12975c23f25d53e5e7cb88f89e47362c791545785fe515a880c471220154063a390e90ea254028c4c459231155de6848d0b21f255daa9dc3672a755616ac288f4a9c7538c47b51d1a3a223f2893c2d1224d37e647d8df91c020ce296fd2df11f949de94492769fcf12842618fe6a5bb4b744755615881e23f2b09c40f11f95776aee88f2ac233c440f79166ac1f3bcc2cf90e303de23cab06c2f905f63b32b05c09d23f1582645f88bb1f2a23eab03c8a1112d58168639212ac0715fc8d95601917650daaffc8f1095619fc89555fd9176225aafdc7b121663fb427c809b11d557e647e8fa12bef0e3c8e955f5995a3d42af9c4770bfd579eaf388f8abe30e7c77652fba5f63b32af7d26b08aa47baaf6c47521ed57ae45f877aabd3117c9358256abcf4c142c49230abcb160c8e655e391e607b409390e2abc323ec41e86d12455577e3078604abbb07bc7ca540d91f23bb4a0655db9e224da29e9c59127a557660ca9430abaf47bc49791f6abab0bcc17a8ecca5e74bc497982f31d99574e25195909e07027404f8eccaa3f547c78188eaaba3498c95455cf982e307aae6d0b711f556dead995b7120d572e7b38f5f212e503c58855bdab7a45d447b518b91da462c490906aab93325cae3d4fd1952417aae2c8551a15570e4758fb112ea433aa14c60f285157061d688faab7f3a3c76955bd991a0b3464755bb9b3e36745508a9f278203ac47594cd11d952fea5f913cab7340b483888faab6f30fc1498c40ab6b1aec91955b398820a4461f55b1987e258462052d7a5ae3bf2ad7c707182d429637d90a4ab5b1f4c23b872ea73b1f2c9ce55ab881a236447a55a991da1f4c8d155a781d215a447555a5a476265c92150dda1ba23c2ad1c4f1093e5642ad0c14702963b32acfd39101f203fc8654dff9bfe3b42acec8f316c245e4acdcb6b170152de477845f296d54164758a752a0956663e988eca8df2284a375597a8de23daacad0a71fe6241a924cf9924915596a5295649bf7491c6fd91e0ab2723c432c8f149f5b35547d68d52a7e323cc8d493f126f5405680a88f29fa323cc2618fd0ab23130c8d354578536084c11b9456ab1f23e444f94c6ab1b23ac04980d123e9562e0ae8d8b047e00a4abd55898052095a8a0c0e501ce45047cc542d871a50b28b5cb8722d62d845b5558791e2228425490ecab0b46ac4978fe8ab0723ec3f09581a60a488a822d04511d955d6475867f2ae955fe04f91ecaafb084c130557b9d9a43248f6557988ea16f422a8f5aaaef0d5c48351898b7a4622abac8eb0f82117c90d5573a5ca1f04a8151018b7a4402ab8cb7729d62de2ab7c8ef03b6476aab6c25b12aa0962862c38f218949b6936858d11dd55ae04780911d9954ee1a5836511f63b44427953aaad30b3c4835567a9f633baab2c38b21a6543416791ff85b647fa901c9552405558e2538ed2aac323ec1d69246aabf23ec1d691e0aabb0d6442088faaab714142818eceaab351dc81355579fca1dd2aaac7cb0ee9554e8b083ab11f622ec91655519fb24812aa7c113022a48c2aa6cee71211550eaa188f8aa9723ec91689992455552601f9062aa8f23e444e87e12a853c6633b84ab243d3f667ec8f18aa8323bc1cb9540aa8b522476e8ed0aa8748c44c991b4aa8300cc8cc553f805e431611c90c4aa7b22848d9553b9dba3b4aa9cce830c0954de47c821d21ad54d636b9232aa671f2c846553191e6471449491caaa5f0b4c99b552da6821aec91a530b8df24c2aa95c8eb005e0b4c8f7551785a6545aa94c8731e7543463e590d0a90723e476792e92905549e7678fb70dae549637c9232aa473c44922552191e2045408991b3113e23e2936c11924da23e2a8fc0950a0223b2a8ecc2b1892312c8b48c172595546e27d935a9b8747cc6e191f0a84f1a2ca13551996462c940c4818b1da143662a590d89f73227c7dc821d11f1545e10e838f04ad54568cc8ddd23b5544e476919f130e4682a88c21904bd543e23b919eaa1b03940738906aa17380c768550991de0e3c47c858b10d246daa83c02b02964662a82cf6d1ede5214544518191f21ae48c0550384aa257412e55019dc23b4a78dc8f711423cfa953c8710e7a4f9aa36c8f728da48529cac8d511e9499e9339394a267499c8995263a4c64a9a77ecefd24c63c6a7a7d2671e9d417e931905ea5133d54944513ba76244ea89bcf552762527489b8c349ed74ec47b552759eaa527493a8b989ed34ec47b45297a7624a5a783cf551e0d3dc67aa8f70a26352747aa9130a5173d54945527ba93a4ec47aa927b18f944be7aa93b1293a44ba966d49d1eaa4ec49664f799eaa52747bc52739eaa5274939516da93a3d549d8916d18b149f6a4e8f5524f953fea4e8f5524ea2e4a7afcf55293a3d7a7b3cf55293a3d9a7b7cf55293a3dba7b6cf55293a3db2937cf55293a49bc5b6528d9ec64a327b2cf631ec94b567aa93b1293a4b5295ad267256941ee933907aa50f499c943513da4ce44f2955cefd25554aa677e92a89ea3498c7a84efba4c632cc77d54fd9dfa337aa7dcefd19c153e60949208a9ef0b9447d54f59df223bc0a688fca9e723dc76786b7218553c60ad815d1d9947468e88947238553be8b58b4b16a953b64768e3308d6436aa6ec8ef2236116c30794dca9d719bc3358ed2a9d3) (q (ReplayFast.packedGroup 6 0x42a446a969991ea4214b1c961f269250a2b4bc8f92d2e16ec93288f0ad2f58843e5955b28fa3b3c47a88ed08ea16f471e9617235a52cc78888f30c124f2c45f96958c1e4e8ab49d3870c095a462cd8feaad1f37148e5568d8d86550a88ec8fd07a20f5c92d88f5059e3b9c6fb8df323a64c9c8e18deb05365a1c47b961f037a23c4450911d11ee23c4450961f0f960f24306860b0c1e18447d3968d11ee3e9cb0f87cb279258b4a5e936f0f763feab46cf1723d649b4194934928524dbc36688bf2d1a1df288ecf1f2792522caff94df1e423f6401a8e0523dd3c7e6fb8df31bd65a1c47e83c911f23c5c936923723723c7c4bc9646ad1b3f94854540d87a237dc6f991c311fa0e8c1d493ab22c259a48e993272c423b6c6f88deb05365a1c3e583cf07ae23dca06889d11aa23d492d968d11ea23dc44e96210f965584b358ef30b3616444798f59223a23cc47a9531296638449ea511d91da11dca139689235a3c44b1c93230c1e5a0c7d38e6f21ee50a43d4911cad1b51f4476968b2c3e4f24a45962d11e2128ca408ecf28ba48dc23a86ff22be50a43a393e6ad1746b4a598f1111e622fca1c93a3205711bc3078602ad1323cc0de93d5278e06ec8e2540d87a237dc6f991c311fa0e8c1d491612cd2474c9938edb1bd60f241eb940d079237ac6fb91eb11f20d141e88df3238623f41d183a922c259a48e993272c420f5c76d82d927225a241e88df71be6470c1e48deb23d623f4b3b8f17075259a48e993272c423b6c14d968711ee556c27f88ed228223c40b288a10cea15fc815568991ea4d449ea88f3235a07acb4488eca81b23548f588f9068a588447a93d5235a50340f581e911da23ccb44c47721ce51f2815cd951b1e46cc7a3914b2056070c0b18160ad0f23f41e888ef072e474c0a688d511e9558eab188f6ad0b3b8c7695545aaba5512b41c8f71f4e1f3c44e8fa9242a1eec3d986c31ff65004769568187320e3c1cb94bb11dd59fea4594b311d959f6477860f08a6537a6ecc8f303de47246ec912cacf7024c47656798f064832b3bc8f91e2e0e3c6f0cde123d559d699390acace744647888f0d1f3623cc30781ef281223b2b2ed61f1e2246aaab1d5631f513f5647b915f0f721bec3d890b32c42390c445925b11de446447890691faa162c9368f169fab38cc47793fd1faa461cb0f965ca8db23dc3c2946ca7e323cc47687cf0d264fc2b38d1c51b7e42a2b37c8fd072e0534856548da91a23eab36c60b237959ae7128e290b7616042cc93beaccf23b4479807303de41dc6e491c8aac31fac840566987a237cc6fb8edb2cd20f446fb8df325fe23f41e783d71be20e3c47c87cb2ac21f847e288d511ea4e040f6935521fa458479d5669acd223cc1e8966707a24bfc47e87e1071e23e2b33d66711aa23d2b34c8fb2702235447a5667917e23f49c0935522c21f2c36c8fc51e7648b4261859d0b2e42f476786ff08d24cfaab0c8fb02565582b32c7cb20e5598e936867b0c1a3c7ab30c0732315597e77991c4a83f41ec62e902118da4fec6409057192e460cae38f4f19d6507ab2ecf112359596e2c286590c1647eaab4c2d92ad147362ce91ccacb34e249b452438cba490a945cba52c3e2e8a955d2ab2516595c58c528ba5162cc2b2bcb23164a252c58856559a1254ec685565391e2227c8d953bfa5d24efab28c8f90b161b14b27d1b1217f26bc85f5327a9ea4c9c47a564d8ab2157c7695627ac4e41f2b25d1610756488a9f8c8ed11e622fc26293f09bfb380c6fe91fcac93088c9095647871e085412b56458db6089c395564390e21d3439653ab85ee4eaab20c8f9246226848df563f830a060c48352f79b22363447d92f707ea04a47ac563d91e2228478a560391e2228433f9602ac773c4caea9208a81f2bfc93b88ef165a2cbca078b11250158e678881ef279e180a83cc8f520f23fb2b1bc8f70f7e48429d0d3a111e945fe8bf96359d123b4ab19c8f3117a4cd49c59244a0471e3c811563191de182c2c391b8a8db1b0ca3654bb91f2227498294c72a8e161ca5d544d91da1f54a26528f91ea421449991aaa5274a4c9478b7716f22dbc5b1895116c158be47c889f217d58b6478889f269158ae0ca94b29f9b21cc7e64f6b9ed6103c47e4f6b91aa4212a7dc8ed15123c147b653319cba394c8d0532d91f2184430685cf0c163eac769885726593aee47c8583113e225c85f92311d764cc2a53d0d3294d52f6a5e88f6a2b7456c47d5263a4c653ea77dcefb29f54aa677d92a89ef73dec7b54f079e0e2cc2955d28b166553eea7d92aa9ec353ec678505fa0be324c65552839dfa4ec4a4e8f5525053da67b493b11ec230a2b14cf69184953f67b48c22a0bf417ca7e4f51995e3d4278fd26b1e3d589e8b088fcac4b547c27788ecac4723241fd88f2ac43547c28088ecac3f587c478868703ce23aab0fc8ef0d0623c2a3fd55b11ea026c7f681f528fd4d3647888f911de162c43493492372442c72f8e8d2699579e71895e6a493367c924561d91d6038cab591eea997532c47d54c7a98e23e2a62d4c511f14c2698488f0ac37128ca8d501f8fde1b4480f5509872e5422a48c5bd292158660ed81e1279246e2a76ce3129d953de47e887910e653dc8e153ef8de64fbaa57d4af11f9585e0ed81e1279246daa34d46911e1516633b9458a677) (ReplayFast.packedGroup 6 0x4a5c5b8916b17363df4a7e88fd071e470c8af826f185630dc94c906125425744476847715120f24b3b91eb1c024f046c995f9264e53dc52f8d191f5a586c95e867f0d0229d49398b83172e3dec60f8c332246317c6388c85193657d4ab390a925162d2c47891931622414487388fb19f22d8c8168d0129fe4ab4688913b227a5474a0f50a99d9e42a49b952bd9b2a23c4b3888ed053623dcb0d8df307a223d46fb969311f250fc6f583c911fa59dc78b926d1e8e048c95e88a12d3e406c1c7915f23d638048e1826f1c12364cafc93271db65a1c3e590932692598c3d88891112a1bfc7678fcf1d0644849b78edd0c1e0a5c1678f1ea1531bfc854874f2b5959c614d88f71b2a0f441eb96690f963b6c6fb8df31bd65a1c47e969311f20e3c6c995f9264e53dcb38961f11ea23c445083c91e2e49b46f881df03b2024c8e1969f2036457c70491eb287e4d24b3187b10dfe3b3c82888fb07524474800566387a237dc6f988fd11f20e3c6c98d952bf24c9c6f583c91e2e0a6cb4387cb11ee4b943dd87b304ae3c7cb31860b0c1e18447fd936e9be323c425191b2ad270a6c47b969f203637cc6f583d707a22274b49915f1be259fc4784df191ea0a6c47b83d107ae59a43e58edb1bee37ccb4388fd2d26470c8b091d3264e37c4049968b11e24f24b0f889d1c1209bc7ce88f5053623dc1e883d72cd21f2c76d8df71be65a1c47e9693238645848e993271be2024cb4588f1029a420482888fb11fa0f446fb8df32d26470c1d48ef311ea0a6c47b83d72cd21f2cb43916123a64c9c049968b113a0f3c2cc911d2d1142069e4961f113a1f2c76788912cfa4f1c9a48e8326dd3e769328ecf112211d437f93490c0a4e94a14567191ea024cb45567f91ea574c251961b2cfe23ca80dc7b92cc937c647e83d11bee37cc8e191612cd2474c993829b11ee2274b4f8edb1be25a1c3e583cf07ae23b423b94272036218443290a926e6439c47996710f963e72b38c7eb2ce242043078ef30b3617947ac8e6929125a34769501bacd223b423b88fd07a237dc6f991c322c2474c0a693272d3e3b6c6f8829b2d0e1f2c80d947b0b0e182c8de8605006a164476791890dfe52acb23547b8f9623dc7ce9372a03759a4476847711fa0f446fb8df3238645848e9814d264e0a6c47b969f1db637c4b4387cb079e0f5c80d85870c161814742889521e9406e9b990e711e6406c2c088ed113a2244ab0940128f64dbc87e8e5520894fc6a00936eace311dc3e586030c0a58e434c90fd229e22443bd50a988ee509c3e5860b1d02181478886930d323bcc854914f1fca22443bd4f9d88ee439c4798581079e0f5c44895611f3a50049b78ef311f63b743078f592c7259c4865569391ea5a7c76d8df71be637c414d96692d0e23f41e783d707a223dc1cc838f072e5a4c04993f12cd223d476d8df71be637c414d83d107ae0f3c47e96872d3e0e641c783972d26024c476847711ee22743e584c11f8a468c8228f110d321a2cac2836f23c65a0cb40858b11e15a0644a91bea7e34e1c476838f0732227447a87cb079e0f5c1e893f111da227447a83cf07ae0f447129681098a12ec4798fcd21fa4994478568191da11dc7e291a31e2256141b792471de6499447853f1a6e622547188e350b0e4fc4b4091bf2036217cac2836f23c54dce3e58ecf11221bfca0094a326dd5a0e42a885f10b65a0c4688f2ead0713043e588f71f4e5a0c3be849d26e53bc63669428ad2723dc44e88f52d26406cac291ad29ea23c4b0f93c92c32585c9cc8f331de2128ca454ef191ee3e9c44e8ef10f961bfc3d888d326924cb2778cecf25d23bc4990875d29795a4e3e588f3117e5a4c78896731de6167c2cc8593248e4e8c8b0846f0c1e180c47885bd2ba63b3ab39c8f3117e3f44b3984750b7a4f2cb4a8608ace73b3c97485bb21015a4e45f889d11ea56148d694f511e2587c9e4939926923ccc9b7501b913a1f2c78881ef11da11dc8d18e6909824e1c7e686ff2946224444a936f2796161c74290f49f9b4e1c0f788ed08ee3c4476792e90b023f3498794291e6e58e47799161248d5a7e76d8df71be637c414d96692d0e23f41eb83d111ee5884b4f8399071e23e444e901b0f9622ec43986d91f8a23543bf8fe51cca23d43c4878528525a04237969311763bcc2cd859f21523b3c2de9672a037406c1c788f9073258841e783d707a23f9473296971de6491c8b0836f2d36556c76788f5210a16f4b4e501ba0360f5c1cb838f11f222741cc9621079e0f44779924722c20dbca0685bb0fd616042cc930f11e62354b4c9584a81b5884aad88f5210a587c9e48ffd2902522a80dd6970a06398c27d88f5291623b48d694b31e22406ab4fc7cb2cd223f41e483d707a20a6c6f58df31bee3b6c8e991c3264e4584b4f88d5281a0b3c7108e1d11fa0f446fb8df323860ea48b0966923a64c9cb108edb1be237ac14d96870f960f3c1e483d711ee44748d6968b1e2223b423b947d09da509c740860326463f3480290e71de639f47ac8fd70c1e23b47108e1d11ee2274b418fd91cde4524a1494892b3e5a327ebc8f92b3e45248f8802f1fae5254b47569f91f63f14732969f0db245843e584750dfe3f54137872aad3f5a44767569d9c7a585ab4dcef3071e23e444e83992c420f5c1e885bb0fd616042cc930f11e6))) (q (ReplayFast.packedGroup 6 0x213448450e788ee439ab9fc4f308ae487ab9ec73112fa1cd2b9dcc6f19015ce630a91daae6f18648ed5735909e3b4ab99c7471da55cc63e587b0a7d323d40eb93e8a3db00ac8f6826d04b5499e32d8659276e1d1476953fba042415c9fd527f81524cda942d28520ad3d563de93b0a93b0f6c1ef8906a76313b477ec7cf0f61541636990269e8711e47a156c996765b22782cf052a09572e59d8f052b954a0e62a8f0516764a0a945cc551e0a2cec9458efd276252747aa927f194952c659d8f0529615c0eb819266a59f3154967513796763c149459136a4eb3c1459d9274a53f315494f506198aa4182898cf05226149ee62a8f0516764a2c93d52cd9e0a2cec9664f799e0a2cec7bc52739e0a2cec939527d9e0a49f2a7fcf05167653fa7afcf0516763d7a7b6cf051ed9425e59d9096a4df2cec782926ea51b2cec9464f6396763d8c5a38b5ea5ab315459d8f0525164b52810d7032041415eb819056ae5f315462e572d96762d12b95cb3b16855b6662a8c5eae535ca4b6c825eae531f14231921eae3b12ac33b971d1caa487ab8ec677232a5c749255727a89e1cb26fbc7d508e61caa77bcef71bed5c96a278fa71da63aa490b4fbf8db248b2878d0f11f7e400ab91ce891f51418e1369062adb35154b6c572191f6165441f96a0ae3f11bcb21538b8cb24e2a964c02b25915c76b70971ba8aa095ab8cc113241137de920909321ba37da745c8fb1d2243b47458e7f2d415c5e93691b2ae2b23ec2ca8e9120923a2c8764e919d063a448244e0fa416383c8f3516dac3e41e2897cb3b18aa3c1489792cf2e0a45b2b89d55d1dbe5222b88d34122bd5c3e2c1962eae1b11dc73490f6a4f349e47bd570b91de00cc47781132e130e748cc550f91da1f4ca874dff9bca3b426e5cdcb1b5a37fab83c39d04a95c16ad88c2aae075c0c47d8d53118e3552b81cd532c4635528b5cb7122d55c067d889771f494ef674893bcadff197c0dc88f2a5f3044c97c56fd91ee1ef490856fb91fa0e5c97f54ef91e62d8c5b794eeaceb49a4b3a56f99b563b42b7bcd0d1902387667e8c971c395bd601882892ad95bce2f285eb288d5bc63d3908eaddf559c68056ed8dfa1bfc76756cb9c6e38cc982884f11f20e3cb6556ebadc2095ab74cfab211d56261699588a36b23e441e91b4adab0b4cb6a56e791f2087478b56e5a5965b8e938913aa18b3b4401790c4adb723e410e96daadc349ac01b88eea24f077489356df8f62390490f56dd91ea07bc7819368adb70f8c8f556d9806e487ab6bc21d04bd5b560178260aaf313cc37f9578ada7463ca7891d2ada34b4496b56cf91f220f4aa156cd9d463ac4aa556cb87c6087417591eaad933c148c988ef2a3256ecae556c796ee06d45bc56c583722d2c5bc8b552b355b0e0f7814d03b6024c20581d4ad833a94759954aad7f23ec368954b1d664252b5ecaa1153e158c2b08908ad770e648e7551fa4663b3a7b3cf0511da2a24a668f669edf3c147b795049e0b297452f8f052a3e23b2b5ccb5716d63c7ab5bcea11d5a552ab5ac4770faa1cdab59c7d30e6d5ac6a7e8c36ad5f543483156ad91fa102cb534f6f9ede3db4a668a8aad5723f4175840b26c1524637d9490ad5323f41c782eb23a15a9e0a696a5872e473ab51d121204d5a8682489a924454d3e4798693269d368e9a0821d28dd36966d28da304b53f3647580e31f993f5661f90e918815a3e7bd8b81172d525661f950118813f5e1eb83d121093876ae38cea9c4323e41739146a81b1ef4a06546fa8de23dab1ad17d2c695a66089920aa40311e402187309b8f48d46e39200a81b12ac3b7569d8c2a180292ac12924a93dee9458f7aa5074a2c941513ba51644ea7bed28b1ef94a5694592949e534a2c794512fa51644ba966d28b259945b6945916cad3723e41f182e723d55a5e47b88a121855a561c788fca8670eaca19560391e212acb01567391ea07b47f454bd8fa643da990c3e11dd94cb647a840b27e53f36475802d23e941663e99058ad03228444b5683876a41faa3dc8ef0066539a9fbcb8522d645e49fb55239fda41e4a91568d9dba432aaaed55d29363b42934d26911f9577e23795dead1353ac478508187320e3c87a4f9d91fa0e5c0a691d2a7e723d4a61892f27594fd647993f513164fcaaf6c6ff2bd95a2e479868d1d9e166482e567f9646187c59250018d9a1e1484453d7a7ae23c288ecc3f0ea2310278fcb8316963ddab31c399071e46c2aa2d49b2a8956fe9cc95bf23714db69b6869311d93c2678896391e123cda9b9c6ff08ea1caaa0fc8fb244a26bc91750a98f721bd485952bd88de1d443964fad99ee0cac67c4f658f9e59a2b4fc6930b3e1952b2acd091a162144b2a567191fa4eac4a19090acd351f476786fb0f615a4e91b897923715a1e47a8093296646b44798f110b3e181a6fbd20b24db49b44784df3853637cc6fb8edb2d0e5a4c46a9668ad2723c447b88eb0f7a2284255867f24225a4c27884f31d9e15fc31456938f1223ac33f84ab11421ef43e593571122116c9b785850c5137ae3078f36acd34a2c1eb8b392cd23b6c6fb8df31bd6365414d8c792d0e464c58883d111ea5a4c47c943f15fa3dc458c8b2d168659c4a7d9281212e2d5c5a58f7311e2328c67388f722ea3154631969f2036305c5c78f07168a3d945ad92931e52) (q (ReplayFast.packedGroup 6 0x485a78fd55b2ba55b163c4877cafbf2d8c47997df2d8a3c7aab1ce351c5e558a8b8d1711645387670e8d0ca53f3424aa28d0a9ed32c8cbab8b24ab1711ac301566b9c5a59aa6c7cd8f1b1a562a94ad2951ed13ca67948f68a52f4a5494b4f759e524a5a810d0211ee95b66b6c929eb05f5b64639572dadb231c2783cf072e594aae955972c9efb2e747be572b965e5caab1fc3df2c7d5f6ebed88eaa6eb3e3c9ba5725ae4a23daab2c3952ac94fb643b872927d93e8e1cc8fa2ada75b4c47e578baf1623da925d24b11d548ce3f19232af2f5e5c477573fae7e23aa8bfd62122fd5b0e0ca96c2ad4f5a9c47e53aba75623f2b15d62b11e960b6934840f23a9579e71a95e6ac7307b4b1c52499b3a492289dd2690fe54be617a92f8abcb1f94af256a1ad4223ea9e9c5bb27a53d169368f449e8f49b47a352c982964b22bdcc14b2f716046c08913ab0570d7c1b08f98a3d347a447c4f0d88ea3c32aa4c8ed01c655229e0c46b233d5fee5508a9f2ff64f02ba0d7411a153bd677a88f0a707130c9c1582991f65a8491688c721f953fea7f913aae535ca4475582786c20d7c768579baf363422c12c8471a1536fe8968dbf2389602e25b9382ae675cccc055729ae52096ac11cb8124f1601ec0396b89ef731e46404fc79fca3f1ac05cfa7260a602c769575391da38ccba95275a4ea3dea78ccf1911d56086982922cb03f3b6cc0ec4f109e63b3ac0dc5971f4d436e7228ecea43312ec90c51a591da43648d290dab0331cfc2378736aef32ddc5bc90e52ef1425e84b8f72b02f1f2c9b957899c6a5e22c0ac8a92819604e47a81ef032a4da2c08cb4b29fd603e47687cf20ce41143c290d8a7f7326c64b95f52b8e559c6758d0119fa3444686913d1e9e4feabcec8012f3960362609044b0171b443619226b01323cc46284c50d26167c8b3540fa81e5caab97cc4b2e5d52769c8949cae1723bc0ed81472e15601ebff8b80a9f753ec7b7949714e55276a4e91e4ad8b425c77196c52a31601655080f1153d5f0e5508a9f2f864f02c01d3cd0f5639a28f2c8f923d624ec8f252c9813e4b22bd0ca9f01e65e82c00d5232c3e4902bffd17916c549c6938913aa23f3424685907106ce0d9488f57fd915223e2bfdcee32c995fe647a95851f920264789563b813a027c78181132c755fde47a90ab251e066c78157f58d124152bf9cb77220a2de2bf8cb7716f25d8e0da9762a1eb23ec41e86cf24594be60a092f8a6234c4487a54e99c7238cc71b94e8afbf2d8c5c08f1f2fbe55c2bf7cb7716f255c40dc81b522dd5fb65bb8b79037206d47c057eb9b6647cabf4cf611a015f9eb70921eafcb30fc3a58c40ad931d1c147913b2f5249c682b9270a3d3479c4b391e8af9b29cc57f97cd212e3b8cb6457e3987e310488e9732afc31b54a6c57dfa7f2425abeec46d2a2551c64229470afb713c4b1ad6352ed35da490f553b90a254eab84c8ef03b65c22a8ec8f521923d72ad8d72f2b625472b84c8ef00665c22bacceb12eb15f6607e959eafaf2e6c7be57d58f564f32be9cd092aba342abe8c6c30edd5f3e596972aaf835f0412b57cd94e623ac57f88ef212e572c9ed9124af97051c92a5511850654428b8d17116495f262519498af8f3124b9757c5806655babe1cee12c995f061318254af7f3cbc98257bd84de09d48af57bba502425abdcc23b23d95e6ebcd8d0aaf6f425c5ab5057a12e3dda8c1d18320ad5b96b7292ceaf6b4b2ca4a92ceaf67308461957b18db61cb2bd7cf772dc55eb6624972f18d95eae2358600a0934c1482457a996462c94a8c8edf2ead541ea8388eeaf4f2e5c7bd57a5a12e2d5c5b557a394e623ac4768a89299a3de2bd0c0f5120d5e7e12f891f04b95e76401908eaf370d941b38ed0af333424b898d0aaf2f182c2c391bca1e31d1c9ce563f91de0f6ca4e963f03c6476aaf2c59d2bc94bae020809125d54be60cb92f8a1d743ac878579591f6165c428922eaf27161484952cda59a45ec9675791a5964b3abc7cea51d42423abc6ce4d0c095e2e47884a91ce23c52bc4ce2f1f4e12ec83357878f12538abc2d02f246d44a647888a922515e0e5bb96ff16f14c264cb86029cb7396c90e537591e219fc9ba93091da55e06742922cade75bcca14577f987e4d1c620524b88b61534925577d814e095a9f8c7d527e1461e79a8ed308d6461ab8bd1eb23ce4374b8b577b8d9e1d1c39650ef9d5243babbcc66712115dde477860b0b0a48daa6ac78929a95dd647d859510a25a82bb9c8f111525dc62c591b2aedf23bc307845b21bd5db64279226a2ff13d427693a111d95d7e4cd975eae0323c42559701243e39548bf576196225d82bb5c7d30f615da672a8fb09deb22a477a4ef7ac3e3bdabb3c7bd243d5d96888920caec349f4bb05763adfe3b429fdd07b23064feabb0d097291e572abafce331c6e420abaec8f91c6238d42c494c6a36b23e436191b4a4671aec36a9232aeb751b4ab157599d4e5cf2babc6150c323b4aa9cce8d2a715d5635d92e6aea74364a76846b234b26248d2508391f64c1491690830d9e165c769575196ee2e02ba7c59721055d3676f8ed2ae37228447854499d1a5122b80d24b2dc25c04b8d8fb0ae971a1433e8908ae931f14a795747ae8e23d2a22c3ef28895d1e0eb81e923555d1696692ceae87393c90e5741908e) (ReplayFast.packedGroup 6 0x3c347bf90b325ca09547a196a322424e2c9cd86d327ce493423a968a9e1b23e4477811723ce378c8eb4dcf9eda3dbc5458a752adf1ef4bb5570991de00cc1c882eb11ea05347ce97092ade1c046e74f0f91ea23bc787970b21915e1eb10809326d949fe47790a911ea05343dc93a311f20bac1c891612b5649fc47a814d0f721bd43e597871e1a23ac8bf87b0af0f1f2c37a88f9072223c445087b911e61ec4b109787301623ac25595a309e65c7476786b70da62254a92578791f20bac47888a107564584bc3973707c612a432d920b24da48fa93fc8fb23a642b4380937d0f9623b493f98132c421ec293fc8fb0db223cc462859f112a4892b8ec8f10cb215f491f580b91ea496ca208f112081556e30c8600afb750fc0ce97da9eff23cc346984aaf0f5e1c7da8f7eaf435e84550537d8faa4df278fc6d90faa5362bffd2792ffe49d2900c4771cd1541e9b89736af0f12a4bc34f7fa7ce1ee47bf57539c625d4a98acfb5262a11b47dd5851992e3d42983d629186d4e8e9d188fd260e6144ad588ef2152541a85cc19921713c3647a814d03b65b0cacc9078aa0f23d40a681db20f2588480d539f8dea1ee43e5939f309723cc2c9865930954e8e479970111fa4584c275701b0a223f44779701029a42a447a5701b0a242a4c2888fd07561bd447988f111524c1c3dc86c522c256ac47788f52e0223bc47a81db11e222a4362928f0126510478893a2ae0323b434987d30f6258849d1925aafb7066c7d05233849e09348b253a38dea1ee43e59041273f5cdc9bbc78926ed5cde7da9737273d4ace8ba8aff1ee24aac5ac8b6f170a5f5ca7e8c37189a60bc63c8c8519363d8c9489295253a5b6495195f51df633e458888ef2b963ddcb7192cb259e31bc6408c972b8e3d8468092b320f622fc96b93a327f249eab9bc46f27cd3dfe2379068a6174c349858ecea60f4c1c8549850a60f23f4c2895ab260e23bc47587b90e0223c447a823f047a3c4c7bf9664a60f23bc47e88f511d661443dc91612b563e74a579269060623ec98388f1115212acb9b9664ab335884acc576b89da5daa704d6211e065666acc87b09ee73dccc03547ba8c23d2cb0f8fd922c9614646a98509e8711bc3a893e69b4b36947a157578d7654d2c28d85111fa23bc1cb95ab11ea0534bab803328f655bc7048dceaeaf23c447584ab115223bc47e88f5029a61441cb91612b561ef4bab9269060625a4182837311f648ccb9b97db032a3c4c479802b2ebe51a412d97012c3e541ca8a926d224248fc9c58f0d2afe1b649004f0d91da1f4c86c97dcafb723ec91988eb0f7a12ac45491612fb623b43e987b0aeaf23bc47a8f9d11d61ef447788f5047a08fc7898f7f2e61382647788f5029a0c0c4b4830506e60bac7044dcf91ea076c019814d072e45847ce966f047e08f47878f132a3a5fe4b1080931b9e3c440bc88ed0fa611dca8795ad0f6252acad48e690e56397428982551fca3a8c76995012eae03ec30091f70b2a164c6e288fb11e60fd48e557db91f623d40a68f032dba4a3c9d7936911e6587c788975f243e46ccbed85831d9e38fc786573791f623bc47a814d072e588427684f322fe13c447688f31d9e5d7c2c1859d236648fcb0f938b210a3fb4855846f1e263c44300802b2e6d3dfe3de84ab115223d40a6962109e613c4842961f236616242c18ecf0d764c043b788fb0f963e9c369846f265d3efe47d88bb1f7d40868108f7eb09f23ec2cf9834b0a3614447e984f11e21c0447783971e3e23ac8af97bd12d249a48b088fb0db226b4aad92bd30153c7e78f985111fa613c4b4837524d223c4454870111de0e5c8b084ab0cee13d43de971d00664cdca97915f24fe02c405d95971f1e55048ed95150d7649b4748896911f60dd4380839722c20ed48f690631f02431c3478edf258e3b5cbab8ecf2652391a748c9ad0c6639c4748571d8f7a614427a88f10cee12ac47e984f12d249a438088ef072e4584b8e972909ea602a748c8fb0db23a44b9991210e5a393c726852a9c8f391c301580b91f64b1cb9096ed30165cca78fd85111fa613c4b488f122c23c7c479575f91f65d7ca744f1f91f63c7cc1a8e7b2bc9614647a88fd309e25a41ba82eb060a0c0c93488f111521c0447791612b56382447584ab30a20654b6e917f11da23ac3de88fb2e421f3c9ae8f112356587c7d88533301d4d769ae97531f4e5f447694e0991ea23bc1cb91610066457c0ed90c928f63c3cab78e092ff254547a297b902f63d4ac28c8fd22c2613c4b498509ea7385408f8f530771614647d88f30b3e60d2c27d5ab11de1c047ce88d511e961362ca922e9e3f1bf478f96ecaea300ac86356c9982e5f1cb978c3f18825b2496556a191da23ecb9087cf2d425d4c9ae9304afbf5f7cba8584ba0ba262c9b35849ab3a5e9ac23caa12c9a2a7aa6ac9a529a938167028906b08b3db49405843989a5cb2c20cc7925a160de03a91f8a0f733b467e8d13227a41ec81098371efd530647a8143298160fea3e936ca4a72a849298a9eb07b5f1cb97911d259660eeab896e2a89b23b423b869328995ebe4788b4b22f25ebac1cc617241d418e1349062b06f460c7a78d0d1a1e40b467292d8aab74b1caad50a98f9642a2c1ac8fb118a1b64a0f51d9807e4762a4ed49d11f1556e980955ab067321c64d5831930a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3a7f7c8670b163fbab28c8f910ce5942bcad19f1cd25efa859c8f910ce16043f58feeaabf23ec095955e9f3f07ec7cf54c9a99203fcaae4f0d8db6508a787c28504b142fe85f9662a5f348a44845831a0d23e9cc1850019a3244f2b1fd6ed2e615716ae28d089e7f22a479f5365a74e39448de55eda9463b3a9cfc4c10ee95efe41c883b2f7d5a960a296a4ab37566cbd35143872e450a9fed27723265f3a7c5c6db0ee9598647680e12cc14db643491c2b04b609468457af85d6470a7b9cb4b16aa3dcc47853ef8fde4fba967cb811ef9609e5508a9f01e2609abf2c65b2219609eadd98272f41447623c906aa86f131491d5701a2c22354b805161a2c223f2b80d701286e0eb447e55d3a4da539aa1bc8fd274650dabe6cc4d2db150deb8088fd076a23cc47d88bd11de23d447888a1286e225cb0988f924d250fc38097cd0db21fc43f788f50286076ca4b947f11da574c88e57cd91d61ef47f397cca23b37dc7db5703adc645e4478550791e23de4a835801a2d2305aa83d1792dc55f16be288eea2471b1438e571b85d64d7a922c2eb2bf1488e8b3922324895ae60499440a88f23d40ce809d26d13e4e92d819b033a49fa911ce6b24453cee3a192669eab38bc85a527f91fa3e847ce559d96aa5672a0ec4c50ef55b265b088f318665f1cb64941d29b55a6e1a5969aae0323ccb8088fd24fe458446a88f51eaa23e4b0988ef11ea053447d859f118a3cec477839111ea053447d88c50e023e4cb4088f09e773cec475970b11e25a04934935f2bf23b5c3e586d926e63faa79dcfe70f7a23ec79d97cd9f6e13ccb984f55ac0223eab80c8d515fe3dc45888b192e0229cc7b792812e563d5493f88fc9eab23f443c83ab12d21f2c68c8c2b11de23d40a68d4111e62d8457f8f7125562d6c5b793f71ec64a4c5c797d7252a23ac7f388bf0f7a328c8ba88d711a2234c6e78f552e625f3444e88bf288e225abe6ca8b2c4213cc47c97cd07225ae4857971b2f4e225cb148fb7186e4a6489188f5029a23cc47884ab2a0e265cc00865b0cb25cda891cc17183e448c47896d909565c0c620911d2fca536c933859330015c0e67388f9183e30ccbe3982f25465744b8195672bea326c6438c6f259e5ebc9654dcf8e0252bab80c8d511ae23f4b808ce711f223bc47a81db171e21e4651917515fe3dc45888b1916c223cc9558f6324fe0eac4b4814d07223504615971b215e22fc3e597871a3250fc92d94410e023c4444b8dcf25025cac5ad8b6f25264fdcbeb929526da3e2c477814d03b6142c286954124da46ca7c5cf8b11de510478888f3117e541c4784f8b982e550411f823d2e1653f47c58ecd186e23c45a58c631dae4a64c258b5520c2536cace8c4d2f4e5cb460f92a318665744be38c6d190e326cafa95672e061b649b98fb6a6db1c04b9887bd26d9541ec259506ae0321e447988ef2e0223f445f889d075625a444b839711de23f446b88f311ea5e1ca208f11029a496c3e5889d03b6474c380944726da1eac9fe88f311de23d4bc394411e221b149cf88f0a7fb550411f823d24da37447c58ecd27fa3b5c9748e492bd94db638088ef26da5cc43df80332a8245946e88db31f41511e3de8fe72e6213cc9745223a446511c9b28ed2af5f2d84bd788f29f1700cc47a81db072e496c6e88f8aa79f4f3cad455998126566282ec4b920b94fee6368c85255a32049fd50f1a1e23b4a970c6b725c15fde3bd89a50ef14e8e9d188f92b5623bc175839124fe051497f87012fee58fcad588ef24fe051480093a311f20eb417597f725f257e41c892ff0e020ed411e823f11f645840198f0f1e1a1b643e58735267e42cc23c92e504aa0a3c87480711e3e23b40fd9794ac7f3dfc4755795aad63e6483557f791de49fc9d188f92b560e4417592ff0e0208f411f814511e25fdc47993a311f249fc1d690012b5623bc1c882eb25fe08f411f870111f60ed41d983a7028a45840198f0f1e1a1b643e588c50e6a42cc972825522420a44bca963f23c95fde47584ab0f7a5dac47697f711d61ef427a9730afef23d4bfb8f132c3e4ebcb128e092c76487c08981772dc2475a800d5ab11de4e8c47c839105d649fc97f8701028a40044758f7f11de4e8c47c82eb072223c480088eb095656ac93f83ad25fe1c0447d83b522c223cc85486d920363d543e5962111da1cd485591131ded4006ad588ef274623e41c882eb24fe4bfc80090a92e11400693f83b5075a23ec36c95ab11de4e8c47c839105d64bfc380916111e623148549497200223b478887d5098a5cf48b387810e7e606ab84c8f503da40060a288f52b0a06740cd8fa0a4ff23bc93f814d272949fe93f88ef274623e417583912b56474c38090011efe23ac46a97089eff1ef48bf9730a00323bc9d188f905d60e44ad591d30e0223c48b088f3200223ac3de95a32e6213cc7bf93a324fe56ac47788f907220bac8e98ca3182e2bfc7b88b4b16222c6438090ad1b9e4a04b958b5511e256746158b610f96400447587bd21662e3c47991792f4e307c61996c92e62588411e823f11ea3c4c9b48e151e22513494781dd2c3e4fa47aa8a8b095629cc68c83a3114252748d98e1f2b6649b4bd091e70656612c9594f7f91f6167c7f55001ab564e8c47c82eb24fe23bc1c890ad23a61f2c47990010e0223c48b080332e12) (ReplayFast.packedGroup 6 0x21cc46a966911ea07bc47e96b901263b540c988bb28f623e48c794e90dfe1b643e5961f037e635cb0f88ef08b2235447a88fd1daa4fac37f86d90f96090439a872b1c8a390cb32870d1d0e61d47da58d7a0fe61a4c6b88ef08b223f47438e491c8a4682c6bd8d730ea3ed2c6bc7370e6a11e42398df6af0341e477c815708ea1cdc88c98751f6963563e084f32cc937de13f91aeacd3235437f86d90f9622ec7138e231c4a23b4a3e966908e6235cb8e887311da11cc47a86d91bee1cdc384870d1f6a635447e86d91176633c8e0936105ca5e047f058d5a31223bac69d5c730823262a3dd47b11e1634647a93eb27e5470647c883f106e39fc8e058cfa4d21f849b088f8ae3b5c74476503f8b2e410c81f88892779468636c872b11764cbc8c4859511de54a4a0f926926be23e2b8ed71d097639dc8d058cdb0fa23e2a6ac4bd0f1222fca6a95eab1975c048ea58c991fa0eb417b91d4b18f23f417d907cb18b127c76758c3adc23e92ae5c49b096a469aa31c14528c55d867b79760a96352c4ae588eeb1830ea49c85623ac46231c47d58bfac6e4d0412b58bd9c6e38d4a42984711d962ee47684ed0f9e4112c03ce7926095bae11c96eaa71311e423b9389235d53a67f294e8a8f7227c3f098529e83587c33b90849e0f3c1c59192ab1ee22bfc57e8949164942c647c90b110d549ae477926b1e815ba6b7488f6a63f429498f57ffaffe23c2c18d83111ed51a6a34947aa4eb3d7c93a5885b10a23d27afcf5f300d379647d88f3024a54c46f29402a39b38948e6535d9ebe4d72746ce8d11dd619ec33940eb0e761cc47c585bb0b623ba821d04311f554d63f19534ad4b5a9447e51438472450aab1ce372ac562e6180819729f15696ad288f2a1730a7485c54a1a94223f29cbd39719194ff69fe940e9b37366c6cb95189b3b36846ce9518b16f3bcc0be8604b16b00d48f958b391ea4fac9d658b1a0063eeac57c87322ee23eac4fc031313d5be624c96f8b15b23f483e894323854c4e47c87e1113e4c4ac55c38f1b5162a61c791d09ea33d4464b8c9922ea31949684ee985163ba2c53c8fd071e5b4ac33d28911fa4ff4c338afd16322c441da96a4a1a70b1486958a591d619e4bb458a391e2162c33f9652b14351e4769589f85124c72c4ecee121395eee40e8774aec35d84bdd589ba8523cdac4cd4f120f9625e45d877eb12b1c04c345893b11e50a286dc2ed2bf15a56380969525fd477eb0f86792359478e47d91e3127e477a73dce7b21b537166e28dbb238d4e5e64795bd272d6246c4095beb11f1b347f8872d0e8e097ac46c8ed21b23b4c25d91a0b1175b8412c57d991e2227ca34517da2fa23c2acfd59f2fb203dc865588991de23c42c5961f221e4e649c552dd81c24b72b24c2112c91621e3c7920ca2fb12948be588583de4fac7f45883872e55b28d1d1a301d21522be2c8ef072e5f12c40c8f90b16227c987587f91fa456417c8eccb0fb227c44b587b91ea3c4c78193aeb0f323f41c782eb25fd5816b028ecca17301a485c5877a79258b2c3ac7cb11761b649ec58738b16227c8df58718c7e442ab6bc38f2dad3a967528eaf0e5961be8e191d130db236447a586b8e025daab84d70911e1516e434945ab0d323f41cc91d2a9e723c447b88a111d64d64255960309e613c4a795867af9e464ca075865829a171c47a5327a64e474ac31c303060a0f54a8e57bb962223bc57e91932f7561861d183a92a19617e6478c8d0cf61a04c2ec7910f322422c2dc67f2eed3d967138e231c4a3d92a9ac6b92a6961668b096a8b0af5244c2ad0511d9d614e0ca88969ea721ccb5a57b9917a225a945c7e111f149ee93d92d725163d168ba8c64afa323ec439941eb01f23ac01780e323e14d76c0397a6abcb1f2c8444f1791f2085478b54e98f964092aabd55720d53fe63e58ff8ae673264ae3556b91d6084c10c956b1da23e64a95567791f20874b3b50d38596434ab94c7cf1f9554f6a9e88f09c8f5da47ff53298b1658ba92ecfb724ba3b3a6e6cdc51b9952861da82392941435e47c83912d335a6447c4dc79b8e435a831cf1124095ba68a796e8a3db4d249de8ed2a49323c44548df125d15bfeb7f92489d230aa415991f69c3323f42058f9ca40723ac1698dc29b9b23dc6e692031c314fde5aa94ef16e24fda902cef30b3e44b2c27c8fb10e6613a6e0cdbb1b824812bb8c8f10cfe5dc2837c8eb09561ef47d84e199b9a37149024e1791f6385c70c8de31da20da476f906ea63f3b3ca3e931eab2f087416058079ede4a2458c97cf16ae49bcc0388f0b02723b498297bf08da467abffd2732ffd54965b194feae835d04684571d8faa12ec3c0580ba4d20bac44b568b91da2a2ca42927ca49b23f417283ad23a95be625b91a6aa2b23c42519772a83b1f3ca0e5519aa32464c4774ddb9bca376c8e351dda3ba5454b7c539b91e2227c91f5245a48a23f29b4c8f503de4fac9b452f9a2aa4be2a49c39729254ace22e94deaca3594447c4de19bc2482a8e6cfb7239952767e9938aab874364ae14e15a0c24a82c0dc4a12b854dfe55098470a5e14b49bf5709894644a2babc7e32ead3bde7358778a2272a842b08a9ea157183c8de50a98732470ab28c8a92ca1475e1128ed09d1b23c42c291b91d1a424ab1dc4ab225140de47c9305237e46d481b51e5a972)) (q (ReplayFast.packedGroup 6 0x25c8648fa104264cdac75c70104725362c74d8e911f9639ec7388fcb1d308e4b5658e7876a08e4b5254bb84725a9abcad79511d9496692c94baa78323b498297bf27816396b7c8ed2a98f1f04b325279a4f223ba729ce530e69415626287cf1fa539fe769938b097a1952a65c8f911f620fc71a8e3111761f84a658fbf1cfe23f482a94c6a7bb45d49ee58e39d9e4294a9a58e1991a0b146475219894e48628e0c2832381637e17c8f02b1bb2d2cbff5363a6c623b2c2ed85d191d636eb6397fab1b35b1c8b79570a34323ecc2685952fa247aa93ad16123a9486e1c783b5070d515612f945524355df6169977ca437096cb70915f243549e622f91b6a433152c3c492189ee752c45a58f771ede4ff47b988f124f249d4bc195711dc65462afbd5f711f945068a0834f06aa5432711ce231c4a635eb7687cb0e5561de73f9876a77362b49dc907cadeb0e5c11c96f4b0ef3a0c885519f9cd2467c72e8ed29d2756acc64523bae0a5f1a792d8d52dc5392661997c71c923102b41c2392d056356bc198d4a383086412e53719eda3dbc54492eb14e53ae63958eb90e65427e93487e1213d40fe47d83a30686478a743c6fd1ff146260a8823f28a562be47e814d315d4f8e67b833519f14236476847721e552a676994291ca61812bfac1b521255ebe47e838f2f5d42fea2d90beacd323bc22f945cb1ab45e4ab888f31dba5b1c7684f538c1e119c302513f8faa1b649ec87751f6a130489f8f52b09b2144c26534f832a4d3abc0c479008654ca945c4bd0f121e0284dc8fd232e41f2b94c4c5118a5ca2706c38f11f944566d68e01222a38326decdbd1b92471aba6d4152e9a5462702cf1307b160aec15950cab3b06544788b4b2b3938367068e049ddb077c7764eb19d9e1b4ca8f51e791f2044c17491e6b027427476e9396a47323c445084ab248142ee788868d1fd941561cc916123a957967d386cd2bc94fd69c588f0a02b23cc80a84bd118a167c9fa93d11da64c143688836a5c759ac767532b80ea582aa3fc06700de47e2b8ec867265149361c8924c9c8b63248ea916124494f9639f93e4b11723ac91091ef006a585a721cf110d26471271fcfe5098a472a71ec7cb0dfe38f43d88e3d1c7e1bfc36c87cb25ca235c47e8e430fc223e41c7847510e61cac11c96753115390e37f86d90f96390c722971d0dfe38fc46a88d71c86391447e88f528fe4cac75a92e50db222ec76a8239051616f447783972cde5a9ca57979f04b2554cb668ded006623ac47892e311fa235447a815f11ae234446986d91176613cbe8905511e617bc2f193eb29d24a3cb0790bb2c3e441491c52e3a5c623e2b8ec8730e5551ee6ce94daa6571b643e588730e6d51fe47e88d511ea390c0af8e4511ae1bfc36c87cb28fe4caca3d88ef28fe23b447e88d51c86391446b88d111a638f471f86ff2e3a4b8c78f571d91761f2c36c971d11da23f447a815f11f23c7c11c91cf295e554cbe885ef30254cae39b8fbb04724cca971d2e504720a2cb6b92e311ed51ee7218e271c464e1aa3fce4311fa389c7118397270e23ba721c8fd25ca38f471f86ff0db21f2c23a88731eb61cac39b96e104720a2cc45931d2a060e641cb934111de4ca447852bfa57e1d4ac45c72b0e6e3d6c145988aa6534ca447c4e49af8e60f43a38c3e9c7b1f2c47e8e251c4e51f447684f311d638f47248e430a0a38fc37f86d91176234c46888d728fe23cca74947b265608e4439872aa6573894713947d11da141447a81ef09e623ac72196210dfe3b5443993730e6e0a2c8c58df711ea457c8e88ded27d646b405680ab04b151ee47888f5071e542447c961f28f652ca6fbc2811bed51fe7128e2728fa23b428288f509e623ac7248e430dfe1b643e588bb10e61cdc395823928fe4cac2cf86891e221814b5c8ec111de3a5488c942922223ac484d883725be4a2aa3fce251c4e141447a84f311d638f47248e4302ae4cfca3f91cf11e2587ca844fb980d236e41698fb89c7f21cc71f87cb11fa5e0447998d511d659a446a88f50dfe1b6445d88d311a2235cbfa814d02ae23bc23a87372656446439e94a8afeb5fd447c88f311ea024c36c88bb211a5fd447c88f311ea024c36c88bb03ea4f8c7f688ef11e2587c22c91891d0e0e64386924d2cca390c395903f215a3ed47f085f926e1462623a8736a11b11d4846859f0e6e4cac8c48fe11e2238f4856935f1fda0e64b0f8e8711e152a63448fb51d2b12f481187809d0f1cf447990df1d0e3ed425e93710f023a5481157f591e623d445d87e12fea055c36c94a90fc223cc47a80930db222ec39e91c1097a1e0473c90231e4a48ec7f68e9330ed470639f91c0a95311d439b57f58db211d42cf87372656517c39d97f4a3833ed49828597106d38fe3e588fd2f0259a446a88f531aa23ac37f86d91176392471f8e4502be599439b88d311a2235c39e87090e1a470436c872b11e6462447a51c191f2470447988f5012612f43c08e7920463c9491d8e952d723fb474993c9237547063f091c11f6946268c4859f11de3f849b0578191fa235447a840f31aa23ac46a966911ea024cbc081ef295223bc22c88f110e61bfc36c87cb2b0a46b477c961f08ea5ddc39b98751f695e0646a88f531aa23ac47e840f11aa23d447e966903de1bfc36c87cb01265ae447788732f02) (q (ReplayFast.packedGroup 6 0x23c2a92c7f12a49649e2dd9926ae375c6c47e54bba97623f2c33c4fb2b955306a6088f4ad075a0c47e52dda5ba23aaaf2ce392bc95c76b8e88f8b09b613447d5529aa5223eab5cd6b911e9575eaeb88ea9fe345847f85473a8e623aa94dc2d125354e7e3e7939eb24b38c4c9251b78e321c5c8db52e191ee52449708ecea4df23b4545948524dd54d637c9534a703055c93492ed27016566bdc88faa7034e0447d59718fc25ee2cb4d39532d22a247b6997125124aaccac8b4b16b263cc94a97d711aa2e3acb8c8fd081e65c2c8bd293322d65c647e996915123db4cb8996911da619c3e99967182e1bd423b88fd281e2a247b68099012e2354caf870f0e221c5cc988fbb22c223ecb06915132de053499488eeb2e32354cb8595f8dea5662c33c8fd32d22a247b69289255608e4c33995f16b623545c78f292fae2d2c9fb540fb2d22a247b6940f11aa2e3c80c928929424ff2a07c8d532d22a247b6928925562e3ca07996911da1f4ccb38c170dea11dc47e9269292246443e9847720a21fbc439947d29f5464647d919132d223b43e9847715123db4cb38c170dea23f446b996f2b3265c28c8c8f90b16227c3f487eb10ce4ba4a3e95cb20e6235c3878719232250cc88b915128523be40a691bca81f503ccaf8b5b1e525f5c5a593f6a94349a495594a13232657c5ad8f292fae2d2c9fb501991fa08e4477840f203153eec989072b2e34ff4c8dc1db323565becb38c17326262bc9fe5371847e08f49f553fd971e4a249558afd27fa657c5ad8f292fae2d2c9fb5969b2d2659c60b937111fa65bc46a997129f6024c0ab81f5292e3fb457e961f27fa59a478254fbb23265bc46a94fb171e23f40498f7115fa076c0a6995d20f23ca4beb995b31e565c6a7d8b8f32be2d6c79497d716964fdacb7c40f11f965b6beb8f28a6e3235c5a5928d11f265a447e88d5171e53ec5ac92931e525f5cc7993f703de5ae457e8f7127fa64649f9815726e206440c9996ba31e57e2c8bd9171e5165a657f8f71255623545c7996911aa07bc47788fd081e5ae2cb4d9591e525f5cc798b4b16b1659ecb388d511ae53eacb3cf6316962d649498f7511aa2e3acb2cf6d2511518e17b9462b1e723cc5b0917931e5658e070806b01916366bc18d9b2cfe6362b4fc4c5118a5a7acb0c21b22bd657e7b18b5b252565767b1929332b72d2c5ac595996c223cc7b19291252645e45a68b58b2af1b64c4b595591e212aca9e5703a4e65c0aca9caa10ac62a7aca8c8f111de23e4c409888ad275a4c477594f85ca653c7f055df90e6577aca7ce851f7d54962cd9528ae873934ba14f9ba9be39347cd55578b2a39b67298e6ca05721cc8158f351da53cae79587d72aad5c0eb819524a2df56ecc02916f2249653647c9275329950b6a1691d4b29b20dc912994b869647aa722c6d51c8965267359304b28f03ec07090ceacc323b404981ef2cc1651638087b0ad4b23f41d696a4b1b700d401991b6a7af13143e78774a9ff5b8ca7f93d731b54c4e47c889f0fc24c4c76989a12bcd394e729872ab2871bd4b9b5167a2ce23caca0d26922a164fe5918b251b361864bcc55b1ab625f1aac0d58111f564f6b1197f6a0ef23b40498f9920ed64eeb1084f51fd1626647e840b31314b2ead582f707b15cbebe3972f2e0a4b2aaf8c2d903ca57c2c9cc2dd076e3bbac9bc8fd02ba4242c9ac32b22b964ce0ca9394b15b3b4c2c5889f25d24c3a8a2c8f30d2616648a24eff91da1f3c77f58c991fa0514c6450738fa641ca80cc8fd24d2633c80c98aca9f74aac7838f7125122c44a7d8afcb2631c0c387872ea0074d1c801956ca6bf463c9af50cfb01a23b278cc8eb09ea3c6292ad3eb24aa3b32a39d473219d64be81589972bbd64b6b0f8675235964ae2079020b2532a8454f95bb2b4e5252c93c5991f9d4e4e1cc838f072e23e4477867f2725649671c9688b24749a41729230b0e361c444b518d83de0eac16e83f923194426478867f221160de9f59836ace323f411c9670b24320e48a750cd91e60fd486650c391ee430c9d1591f88ee1a4cc86591d88d6483aa1bc8bf286d430e9a090c2b237053483c59199622464cc855917a7ee5f5ac8acb4b27ed644e7478e850c09392ea2d8f389c83390472591bcb1cf23f4c73896b29413fc623c82811fe15a4647d969124b94e5e1d183a9120d42be47c82e5215d5d86bb08f76ad775aec47e570fae1e23e2a8fc6d72a3d6276c4e93969c471b644399372b0bb61746464e3b9c76388aaaac6d92aa94a6e0ee8405073e4c8294cd29925365c1461b59118fa61b54b76872aa13723f41da909aa5033dbc940590f842654bac86c4c50faa1522befd7df2f4d567647a8b8f2b3a5e9ac85cb192f9d6426beb8f7d2b3a2e32c0dc8eb0f7a13c4c0d5213847a484ac83d1612771562611f9588b20b3b4c7da87512dad53060ca94c09ceb39ac73a9044b2070b9caec5767aece23aa829c8eb21b2414ac80c1e903e2241ab27d64f11f163fe545905914e963f6aaf91e31eb23bccc7e51dda3e2370c8ee58fda2c257cac7dc7cb0da61dd291dd139247563e636586b52a3d63de3de9730b1eb183c90751678d2613148b358f396de2e12c1ec85310b22422b2dc5932cb548ee91d983c9dff23b43498efeb1e349a48e958efa18e4d4aba6d67f2e9963b6a4a97c6a66f) (ReplayFast.packedGroup 6 0x5f1cc17526b87ce47aa95cd2b924d551ee60f947aadcb536cb72594b91ee0b4c034994ab3334c1cccc59a9991a0b2c64759a7ad1e6364cbe4e8f96c63a3c479547b982e51eaccdcc1f3335566e5b188f3182e5ac4acd972d282a65f460f547ba8f63924a0a9056a8f7305c6198e492f8e51ec82b5043af6e410acd2d7b7212d668e16495189e9f44e4b975977adc20972c10c8fb27b26082ca4d94932ed393e7278f4eb3434d04c0a95e71f4d3d7e60f8e4918d938367068f5eb33f145ca84599daa12095accdd8372e593a3e5a593851d1d5a1e5a590569d1f65f4706d8d92d1d49e693c88eea2af23f417b9156a4f3162c93c543d91fa0baca1e56fba4d25bea7a7ce4d1f49460e8c18d191e9d652e47b821d07c648d295fce311c6a38e4989582391aa2e3a7b9ca8b1eda2d2c5aa8b6b11e223b47b99823300a5fbab33c8fb06920b9c09283f51eb1625e0ca8dd89f8b23b403980e120d56636379998c9d5b52c4b718c172f2251ec897504985d60bdc82488f8a19b5e44b6397831fa95b96c6a96e4ad37571c6754e998d6e549acccd17b3085410e5b5997c9c8b0fc41f68906aa931f5caa44e0982ba235447a552d8db6409aa61c21d04c14ace47788672c6250a49598ed29f3f3e7c4794d8d91fa36446c6814926bd38b6c798b4d27ed532e60f9254a43b4444813521b85d6486aad3c8eb2b4e129490e5075833a53c2c94d28120ae5b8c6159791325244baaabd6e331b26042a41c8672905653661091389d273a4c47c994d11aa23d40ab95570dfa1b54ad5888b112241d48a89161075a532ccbc5075ab5623d40ab90751c5a389caaa81952986587c0f68e2b24ba1fbc36a83cd07a60bdca9690fd1fb248ac40391b2aa5b1bf476d83c7060a54b49728e089d270e3cad582eb329a235447a815724ea1bf43f786d511223a4c722922d1d0a65e2aabd55711e622f437e87ef0daa21cc8219978aaaf6534ad582f7075a235447a815722a16536ca688d511e965367158873329a23b423b9910b29b22ecca688f303de0654aab83f533323a6443987ef0daa53a490288372d366534aab88f307ea07bc0ca999929d23b6c8668f031d3248143e586d510e6409c3f788371d5a1c2c7158fc4ad3723dcb4d88f9107e65e27e2cf1f10e61cac8138e531cda3f14c4b93d908f23b842ca8f4d0f06599c8748837099a3afc95f594db3323a649a0955705ee21cc3f786d52b5622f42cf88371d5a6534ca587ef117a167c43986d5106e3a6441f9978b29723e4ca58e0d06965a6c86e91e911ee49b4478859f10e622f441b88d511a623443e590271ca63cec8f690fb2c3e12ac254928f11d63b4cc328e8f2d0d3a567888fe2b29723e4706994ab29b56ac3f7955705ee666445e859f07963b6c0ce94f1329a23dc478819510e61b5441b969b11f2234c468859f0fde21cc36a88bd106e20e47568e991ff21f2c23793052c661a2474a569ba6823834404969ab29b4d0436a86bb11f23834ca659999c4e38ac716925cb32f42e4a7855578daa1fbc37e8873117654a43e59556a03b22f480e4ff58b2a3fd2ccac3e31c09664e6368c6f2f2231943dc8c16b3234b943d855c1a4d21f848a895c111f945c6a5890572b7645c27f1c8f51fc6251c8d6598f91ee01a4903598d8d724b9ac32cef930ca23bacc5cd0910b6342acc4d7cd2e0a5b62cc3cf6f32322bfacb3cb1132cd6616ba69056ae5b610cb969705ae0a30cabf3c38f2dae55b497297e6b2c30a0ccb05983a2c24742cc0c8eb1da650a422d944f0ade483acbfd61f0cea4212b2bcf110d1e3fa2c54c2e5075608e4c54564f91f2162c45388652c9d5cae936858b11f20f8cb73527991de219c93c579f84365e7ab9ac8fb245e6134b9a4f6f9ede5f3cb959657250165f65a588f12d1e5e9c8bc8b6320ad601ea1498b6b2ef588ccbb98070eed6526ca49976b2f753ac33386710e862422cbcc7cb1cd965deb1183f5245965d61f783f329495b3e47c86c12d9d571eae39813192d65ce4768a89299a49f2cadd7cf1e4e3db2caed0571e4e52c2782c2f9044e52326eec8fb0756478abe2d7c51bba55029e4d61f279243b2b62c4bb2d89445e47b88a92429499e93393b6a32358849b453fd832e4332a50c8ef0c1e5e34a6f5185a30a50a280cce1b29dd48a691487970f263b4a794c7d50ee959a633f9668b2df4a0482b4f3b9e764e2a933c74d24cd64c63e58780b2871f2cca1595f91e212ac4549770a81f1c0411c87cb1ca55fae43986d90e6d542eb6d8de12a15566e60b98432e5a536c6198d9d2d8e307cbdb959aae935d2447b4db79b6e5faa7b6cf6d2f9e5cacb2b9844b2cf659458c972b32322bfcc225917a4ee5edc8c98afea51b4a34c8b596d9eee386c94994ef32d944c6cb29130ae5b313cb96582f989e60bab6ccc4f2db14a66626982eac5358a494c5837ac5230e2a7ed4fd25314956a7e8c389efb2e0c7be57a797065e9a783cf0716b153267838b5a9ec73c1c7b152aba5562d6270dd2ab16b53dde9558f62a96352c47bb5277a9622d5a7b7cf6f24ed4a267b792889edb3db493b58dd873245848e158f9b1f23b3a7afcf5f31b942fe85f88f89c3f387c70d94c8a7034e0447e594fa4d2653aad0d5a124a9362e6c59836a6bf4d7c47e59119c5a644290dc23924353ac6b768eb0afff3d7cbff563bac76)))) (q (q (ReplayFast.packedGroup 6 0x31b2c46c8ed1da6623425d96252bb6403ad28c8730b3e4012d1ed7e93479693e4058eb0a89721cca2558c782b6631aa5fcedd31195a762ca969cb41b33acd069a3f256a4084a5f9284b49b5494b765805b00a5c0ad25cc1725a969263f09820a2e329cc475905727b652c48b88e372249691e82b948f29615a6eae4969b2fd23394ae69a0ea55f33b4d06569b99d66834d1f969b255d69166369a30a27b416460b5a2fabea3becae497e9345e4ac481692b519ca64acb4d913cb3d313b434999e8b48739747d2569b9a2242dcb4d5a41991a323c16282cb272d68f696b9a3d11f55d166159745225d5c36b8688ecb47f559c95890b719f14b8eabc92e2b47b33e483d5a3b8b9a52f2ae6d02d2b995ed647d887320395cceae497332b7a5ed49685a39a54a3194d189a1118da4ed4be399cb313968de2cf887308ee1a4c8025a35917e21cc36c859f1f6e20da84cc5732131556e237955ab467130cad25a3198f24a9464092933421661e9449986b45f57d477d8f612fd24ad4688913d325539ce32d8e731e2968b645f9680b4575324a7758ffa50263fcc225a299f0a4e6acc4d30733113b969518c6d1dc95b5614496d4b44f4a14c955a2589823cb2938d77f0cca5f8acc2d8d5330954666468c8f2b7a0b243ca951924e159ce47a81912ce5377e6ef8ff6b3ef22fccfb4e7bafd23becd075425ac465092938d8d524e138ee289950ea9cb5f8cbc8507ba56241eac3fc3df1dd93cb627d8f2ca5172314945532dae9a642a804d79125a53c9e7938f6eb447688c80488d511fa4cb4c0457bb90365eea8ddd3a9273d402646a88f52012102c47e500991aa23d480488fa9c3b5e64c4e8e1ca65b23d40ca932ca74f0a4412a539d9e764e72728ce51274e46ea869cc8d21a6323a7e4c6d328f957b6a3e95eca7af1b6c9eb500991fa63be0ab9156ab9f452c78a50358f0a40d2945c6d90f964a2abc9c6592f254a6694c95cf2e096626be699892b9f45a4ae75a2391fa235447a840b344623b404993af033a07d47d9919725d663bad11c8d511da23f447a809308164ebc0ab81f51f660674d11924511f167ae72c99eab447688c47e88d511ea23b404981f51f66102c9d7819d02ae40244798fc9337a23143e586d925d63e84c3f8f13218e61a476d94e5283e1674b768ecf1c761cac73d941e9c7738ecb0b5a2391aa23d447e81570816455c47d5a218c265862d0fcc1728f54796ad191e4b43b3f64bb85a1b85860b1c483569b99f223ec6888d131a12342ca088cfd06b65a6acbdd97b0e8a53aad0cc6410c861dd2acbc3e32b2d54de47c83e32a6d41b61c7915c9dcb60ccd0854439d96510c7724f279e4e642a898cc81339e5eb27b6cf6d1e4e44c2a03c7d5280e41b2d07d2b1341d4abe95a92aeb42f4a14810535d99d64d7294ecc2b253a6004a7e54238da6508ad0ad2a134274ed4d08d5d12bea4ab4b779a0fa56a3444957d021227b44f4942505f992e417a96cd2d91a1d3d867b092aeb41b3d846815567aace4aba9aed5671a054a4e6438c9ca54b32149525291990a32727b1cf6325213dde7bb9292a39b3d8c94952b59a824ad2943cd41250d4a166a09284a09349a4824551faa3e3b3ac77c94f31dd42fe1c790beb407680c47959ff8dfa67fa926c1452499644646a88f4a0bb41744794e8f9d1e23c2c4bd89711e54dae278936aa03b407447d4d8b813a362a715ce2b3221677e20399de9e0b3c1447d54ada95a23f29fed3fd11e562a6c5488fcaa4b549447d5941b0ca6502af2ce332bc938a671491cca66761949995999b332674a93bcf6f24ed3e2e7c591e0acff59fc9ae57cf8eb65fda898d1312f9d682e83092a2b1db63b463654c3873a530ab72c35910ba526cb725a09b39e5f1ad03c771241968163ea87329d1b4e649a48e8d1da5680e03a8db91f293e2eb118f8b23c561fe1d692eb30fe4542d00d623291967fe3e586d30e6d5536ae2998b2a9a55da921c8f3116e490acfec583247d67ee01a8256b3f33954a6f59f789861dd2cfad5b71dd65dfacf9d9cb2f2167c61c78ce49d5b505475659ef9cba3ceacf6c75b18c967ae72f91bab3d311b42a6990c9e3323ac3de8f18b12362449a259e79d4e409a877c72d1d4a43bacf2c45b23d9678e10e95889ee7675c7b959e18e5a26b4398518980824622cefc38d07d20b5c77659c3ab8a662c79799c2a62b1bd498a59dd982e505a6d4cda92ec56616cc296e2b3b73424685941106b65fea988d7f32dc546d647c88a9236a4c1498859d9b00a5a16ceb97eeacff5054b3f9684ae0b4a64b82982eb3af2a842b78a9eb3ab5714cc58908b3a730ac98399c8a4c31c3c93059d1adc255b2ad8cc21186656c2ba2d8012e89367e60b9790b24b2de4c928b769b4336846cf8fd4b39f38bc71897e2b39b38dc71c97e2b397365c6cc8fd4b393610cc00999ab38f08f49b65685ad0a5462ce2d7c926023b3ac77c8fd033a63bace1cd091a165714a5a885b2885417632d905cb3834c94769540f8db2503a6cecd9d2ff553fe53a928111d6415ca7f59bf87de0f62cdec8c509865552cddd641261e47b2cdcc8bb2d0166de84b997cb36b5cbc636595b9632656a86fc86321bd410e5b19042b3670bacafb510da7164432cd8c8f911521aecaa159afaec64712c14d305305166b6c3b93491da544368868ed2b357) (q (ReplayFast.packedGroup 6 0x23ac47d88f5297223cc47e991730da08e4a5788f12cd2305c477867f0b16227c5a583ab31522d8c5c798df22365ddc5398afd1ede2d545b588ef11fa5a3cbd3957132de4e040ab96bb31015dde60f9777269252d2bbbc8fd047261b447a88fb295e52e4479991711ee23c447588ef0b1619fcc6f977719462e3c539928915fa3dbccb690192fae59a460b94fd18ca4184c548ce51a3233e492a9a5b342231e49da58df91ea23f40f788ef30da0eacc638ef92772637c0c982f935415dde47588ef0cfe162c88d9669313a427414496312eee516cce85917b0da23d447d88fd047252bc47788eb2bfe328c47588ed299a29ccc3688f511f623f411c94af15fa3dbc5448f67322e2e3ca5c928920325f5ccb688ef3152339468c8b6319f231948c98d9b227a58a483088f12cd2305c60f983729362e3ca5c8a73251261b447a88fb11fa08e4a578afd1ede4064beb88eb11da53345448f67322e366c4789669182e307cc1b8b63169652c4477867f0b163194cb6962920c244f465198a919ca0eac68c8cf92702055cb5d98811ffa3d3c22d983aa9372c44c088f4ea7b74f6cc468f68b4c7696c63c9a63293634246859411297d52e647a88fb297262a447c54b991f623d4c3688fd04720eaca5794b911e13d3ed2d8c7918ca3d3c89c8c6d27ba526c7bd8c8128223664c099a2ea97323bc47e88bf30da23ac2c5987d203e49a4a5c501f917e568cd4754b9b28242a4a5c58bfb17e4852b82cc1f2d622e3c7249705254623d49da901f345e5b94b9d50f19a12342ca089a81297f2174a5f5101a07644027a1cf4321e15eaec97965b1da55a16b4296e2b1eb11acc7a57a388aa4d5a8c2c60d0c224612d2acc3334aa3922b72cd091a165044b724f6d9eda661ad2ad7c734aa5e8a82ed05d2f563b4a9e5c58b11d63cf433f8477114212ac3de84ed28de55e48378f8f0d76436474193cb21fe4e1c9df5aa5adda55baa49c23929255486a57823f029a07bc9b493eb23560274781961f2c1a04a4a909208b54708e420794ae9bbf23d4a579369047e0274ad0536991ea52bc11f93689bb723cc0928ddb1bbe471a8c4c09f23116a8647e8dd529e23b341cc80432afe4fe6b708ffca0a723ac6848d0b282252d442e90529b372d8c5b588f320865a3c4788d9b27f25fba89ed13d3335367ebf18d9eb31330accc45a9f91fa0eb40ab82e522a16a7647594af0f7a61aa829c45b20a56a6e475867f08be1f04805507b9df641ea8b7ca8b22de5c0a7f5ce3d1fd56a6647e8391029a47548b09942b52f580cc0e5a95ad8e5a3ad49cea133c146661c8831123316836afa8efb34196a4647c814d072242ec0b48ff6b51f227c9748896b41b6834ae69a0eb493692447d5a8db4be5ee2d45c6d9303151c6ad297e2abfb1f84afe54eda9da52d2a58ca7311d623b454494cd29614e3e9c78ed2a1bf23bc22f8c8d191e42743c887990c1e11bc39f920f0ad6437a80fd2a534fa6844d44d17527695a6ec4e93b4b3b340ec7db99b8a59f29cc7b78b5516d623ac9678f7d33b252c27b9ca8b16c629cc9408b4b20ae23cc4758f732ffd526e6328c7934c6342468594112fa6526c76f969ab1bf23d4c638fe931be41f2ba6cda1339a5d32c7ac54d051663d2d3ada752f214026ce59008b41f57d477d97e930da683aabac8eb0f8219fc22f900b11a252447db88bb11d655d4d44901f0dae51c4aa5576d9f6e5db2bb3c4ab2ecd601654588ed1b366012bd4d84333363684ce697a920856a2647587c10cfe117c8059856b4e72d8c5398f6f11d62a247b3927734e56a1e93b8b6ab4fb5ac46328c1f333669f273dd7e32d365f1cb638c6d2dc63decbc895f531a639eab4dd7e330265f1c63693b5190257d477d969ab50b19fc2c58628b5071624a24910aacb323d4b1284ed2cb150ee276943b327565c644f9970b427696cd0957ddafba23b2d40cd092fa60c846df5a7fab923d14c695a7d9866698a91fc981247d69ee7558ea1212962367178e373119569647984bd0cb65692880d1011d9d69e61ee83ed259569de36c859511765f42d3acda12f5169ce5b597deb4e342dc47c5a6f9ef657d2914d36b1d9d66fe1ee99bea75b589427593acacd359a4477500b91d6127c80551fba3f648a2d36d6e128e55736ae68ce4b1a74b4cc694f7b9ef64a4ad2dcc7925495d3e47d883f2e9d68e68b09720a06f49a481b572d91ea3c0c9d05471a1b2212ca3854258efa509484a5255a4aa5cb2a38d47121b1508e3ea9422a86f50dc47957dd8a9a5f72d04c8bf2839698ed319a09347161b6b09986ca20f342468591072f360d8c0769a5ab4d7183cc8e5a69a5563ddad33c38f0472086c141825ea1332a8454f91250ae24262bb6d76d1d9d5b3614496550a965152b5bd6c12d6e5b32d2fc4f334bd3ade75b8908b4cb12ec8225a63ae0a4f769529a1134624f749da51af84ee09cc8d75a61aa4a501ad2fc4f11f6d5db636b901caa4f1c4ca9350dfa05e437c48457ab8c325eaab66c8fb0da25b34bb65a5dadc66532d2dc0ef120d65be588996eb4a729ccd2988eab4b32c4453988ef15fe4a04a475a57b2263b4acb9ca7332e623aa8b8c38f29ed523e82b948f22e169566d099cd2f51694e4768a89299a5d82807c4f531ed672661597d72d626724c21968f324a536acb7c8ef15fa464ccb755dbab62) (ReplayFast.packedGroup 6 0x39ead18c8f919ce40b4d4f8b112502410cce99a3118da56c45a5996f343e5b8c82c99252d8e45ba73dcc791cf658c49e99a4eb4fb127c3145a4599ca23ac47d986d31be52e47af966911de162c44f8c65171e29cc9448afd1ede407ccb690192fae4a7483088f511e607bc5b195791a3223f4651867f185633e45a5962d221244ac5aa849f16d66a3c974962333ca69147af88ef11d652e447d986d31be55e49749669182e31945c78a7325122bf47b7901f32da4064beb929d20c223d447981ef1a32328c33f8cf9013a027cb4494dd296a31e4d3e5a45b0923be40ab94dd162265bca5a92812f4e687cacd9a44b09323f447a8fe926e252b2b44c8fd2c1a23cc3e58ef90b764e1c99391512dda63e476d86d31f4245849f58e5302525a248e2501f9ebe23bc47d986d11d652e48c98c651a32234c4688ca314e64a2457e8f6f1c363ddc33f8b8f11ea33e480f88f919ce40b4d4f8b1125025edc8b597d7252a4a748309849342a2d2c84b99b733a6696cd088c7934fa4ed460b942f21bd6856c248c6514e64a247af8afd1ede386c47788fb30da637c47594b9232623d480f88f9353e2c4494097b722d63ddc5c797d7252a4a7483088fd05ca0e3c8168ce71a32328c67c8ef9264e08fc11e98852c4a531c60b8b4b212e31e4d3e584998ca29cc9448f5f15fa3dbc70d88ef11f661b447594b9232623d480f88f9353e2c4494097b722d63ddc5c797d7252a4a74830902d19ce45e468c8ca3185633e45b0984933a668c463695b12dc62d2ccb754138cb2504ad3ed7d718ca30acd3e968f324a5b1cc0999c93429679647788f90b1623ac33f8399268a4c3ccf2501faaf2407a7afd8df297261b447a88fb11d623f4a57814d072e1c0411e88d111a61f2c7af924d1b4645dc1728ddf23aa23cc89384ab345a63dcb80963d0cfe580ccaa981d0b923a7cc979368a24f23ec47a88eb1ebe368c47e83972972637cc3694af0e022344469814d22ee0b948ea823d1bbe23cc45f95a5224e22fc3e5889f203e5f64c3e84f308ea4dcc3ff87b128661b343db8ed30e9a4edc91f5127a15e339c5c78a7325122d2c95598f32fae4934cc3928d253a2d54c24998922f20e8c1d48b11205a328c68c8c2b19f223dc632912733a668c463695b12dc64fa45b088f314e623acb128f03298e479c60b9827183e5d846198a8b2f8e459c2c994daa7d34fa4b64912711e622fcad28b6114e623ac82c99431516612cd2c9761304e6a42b64cc17183e30ccb6497c7250256cca6d8aff27226a44c2553699e76409a91fd23f22153d7ea5c88fb11ea1f2c46988d114e64a24c6f986d169669a495588fd295e08f411f870119460e5c0a68d1918562e3c67c88eb11f2339444f8f5f26d24facb12809d1e064a3cba398f7298e1ec4b06915929f2587c0ee88f7182e1edc8ea8b11330e49b40b4816734823dd49fb8b5515fe2c8cbeb9281336e4a74cc49705221645843e5901f0c7618d49db84750c023b04a19570596c6415c63c97049ebf339447c94b911f623d43e58a73251261b45a59a69255652bc3808ca311fa0e5c0a68d1918562e3c47588f316c263cc45f901f2fb25f5cad2987d09e655e423a97e3252a4a74ae0982d31ee531c57f932f1622661c6328c1725021b345aa90612d623da4c24984320ae3d7ac6fd86d11ea23ec47698df11de6a747b350cd9856604486697449ecf23c45399289151223ac47694cd1eda386cc6f8aff24ee45ac7bb8b8f2fae4a54a5c929d18ca41847b388ef0faa30acc3688f519f223ec651905911a2234c6e788fd1a32305c0a696b1289a11dcd3997a916c6307cd2d9a63205a49348bb8b112b5a1cacd2a86cd169631b4bf9948f1ef65b8cd079a7531a5698ea5c8c2b11da23ac82c8c17289a637c57f88ef299a2e3cd398c1f186661b45398a891eda4a2470d927722d65f5cb588f6718ca5ea423b8d1909da328c7bb9295253a41843ea8cf911f23394d315a75b4ea44ba7afcf5f24a9637e47688eb11e240ecc6f96033549637e5398a8911d623b4a668f6d2512386c5c78b4b251a52e49fb97d7253a23c4615986d19f223ec63290611a32637c588944d32e62d8c74799d3348e23e4673902d19464164d188c1728f631b2d23ca73151223ac47694cd1eda4a2470d8b8f16964a34a5c93f72fae4a74632906131be513458899731d1e674cd2d8b63348e11dc8c98d1911fa23c433f903b2eee1f54615986d11ea33e447d8ca320b223444699579182e307c7248c6d1ef64954d068ce531a60e3c17299f30e0261ac3db903d315e21c457e9779225d40f639598a3351e1dcc81e59f391d623b4a668a8914e652bc9938afd29ba5c0c89799f32fdd49567bd9a5b19f2495447d58df9a3223f45398a8911d623b4a668f6d2512386c5c78b4b251a52e49fb97d7253a31948308b5511e25ddc3ea8c2b30da23d467c88fb03da04acd4f8157075a11dc47c8ce522b257048a898df16c62dac651905909da305c87888fd30da454417c88f111f2227c2c588eb0cfe064c7d08dd5295e5aec9a2988133c943c68789a12b3cb67947fe5a1398f269f4b4799252d8e6724c099a129d5b3ab4ba25255b4626834b7298d2aeef23aca2688f2b1bf22fcc3e54b991ea23eca5c98a911f1645e47b84ab1e665dbc7d454b9b0da23d447d88eb11fa08e4a5788ef2bfe))) (q (ReplayFast.packedGroup 6 0x49bc4768a8b290a49dabe5c1912f95364e6c98d8a9c434a5494e5505afae4a3494e559bb1be23ec475959b2a0a388447983f511fa0bdc914945704720eacc998de51e724b7cb3893b911f223bcc5c81ef31320a7404e947f25964cac8ef8f8111e20ab4153927932ee5422c5cc8d511e948a6c6f959b11fa23ec17b8e2111e60fd4a8288eb2452637cacd88fd11f60bdc71088f307ea5414475993311e2227c9ca88d5317223bcb95867f2af21f2c44a889134fa46cc9a48fd92a6223cc0f78ef9270e4e8476d98fb013e0274a795531aa62616c38091d32bee6792c2dcfd911d623bcabc867f2e564e54c99911b2a6245448bf91610f624e9428a985b1da548a647c88f107c60874c999395218207bc14e8df329e2491476c90d727fa22444778fe52af263ec914553183de05740ad8f83265653c47d08edb25fa4efc36d90fd0ee962e646a8e2111e623acc6f88fd11e24e540f7889f326623ec17b83f52a0a3e740a68dcf288e596411e9151251e3b649fe812931724584b0f8fe52a6249b43e5994511a2234c44887b72a424dac88598fb274a145428786670ce23b3ca759105121211d4c1c4e21aa0a23ec710900d31be566ca828e2131f223f447d949311de0eac11c82f711d64db4478867f2e56568c44f8ffd25be4ee4bf2845b08aa3cccc56500da5be23e2978d8fb25c563e646a88f49c435414acd98df11f623ac47e82f711e24e547109579117e1f2cad198f911f20e3cb6d834b2cb64bc414e8df329e24544afb95f922c21c0476c900d1cd94bc6acd98df11f623f417b98f911f20e3cb6d821d272a5414978819d03363e8492297af1c120c9cb0252f19c4223c4c7c88f911f6566cc6f88fd05ee0e3cb6d834b2cb623acad187cb117e55e4b95867f272a5414978832522a20534c32911b112a222c886992728f23ac2c7cd8df2b3623f447588f12b461f2c71095792e5619fc44f966b25d24b8cbf296ed11a2234cc7c86d3204e5f6644f97d922123b4c8abd1110e9a4eda710d8df2b3623f49ca88fb05ee54144778f9d072e053411f823d23aa3884c6f959b11fa23ec475915711e24e5447795051b9e23545c78a732512661c70d8b4b251a4fdcbeb929d25360bdc0a6839723aa3e7411f823d1e264a3c0eb9a411116587c8be8b550f9622fc8b08ca316222bfc9408d19185633e4bec97372fc6305cb5897cd2f423e0c63c93a532f23b649508f691da64494369981d212e67a4c7b87b132fa2a2c6328c1f2e0649ccc21923b2f22664c9da98d325a257d4bf492d720f55e86c6f88fb2b3623f4475915711e24e5447795051b9e222c46a814d05ee3e7411f823d1e264a3cb0f917d2fb25f8c5c78a732512661c70d8b4b251a4fdcbeb929d18561f2c1cb91d522c25cdc60b96b12f9a4a6c0eb9a4116aa234c46888bf07520e8c6518b1115fe4a0468c8cf934f25e844838ee718f24e949508f691da6425c23799e932fa4f9c5458c1f0e9a5c0c939923b276e5e4494c923918de4ed463295f531a64b4477d9a3c9c4323e471096db02260c947c19994a2af637c47e950511f6455c0ab88d511e95416ad598de9bbf64fc82b96e4ad375a6cafa54f39d9a3f949fe57a3af4623aa72dd95f11dd566eacd88f711f623ac72d88d511ea23c425594f311f24b7ca6a8ddf0cfe580ca0987bd0f96568cabc97251d9e5bb4a824ddfb1be23d447d88fd05ee23ac477814d1bbe45446d19700a9e723ac47b88f1095623ecc6f88fd05ee657c45488ef029a45443de90c29cb723f4c6f840b11b223d2a49c2f72925395e72b8e5aa88f23d447e840b288e49faacdd59b11e1645e33f87bd322d566e47588fb11ee23cc46a98df11ea065447e840b2b3623bc6519175343e31e4a795a1f8cfe23dc2559128ab3723d46e7965931ed53ce47588f70f7a235447a98df11fa102c68c8b4b171e2d8c4798c6319f223ec539928911f2339c81692df353e30ac588998734562d54cb697d716d64a7483092a12ba2377c4778afd32de4a04bd394f316c62d545b5959b343e4fea6efc8f511fa102c17b8ddf047a38627afc8ef095644a2a5cc6bb222d3ab66158eacb1bf2354c6f574dae9a6042c6fc8f131be52e4615986d171e23d467c88fb14e64a244758f5f11de2bf47b78ca31a32407c8ba87bd289e2d8c80c996d2fae4a74d1888f919ce40b4d4f8b1123264a0482199891696691463194f333a6687c7725a4591d6580cc3688f911fa0b941c78da311e619fcd2288eb0cfe1f2c25587bd2dbe0acc15282a92c4a13c480599452bd1589647a81ef11fa23ac76796ed1db663dc6c5962529e26122d22d19b241568c6255867f2251513e4758f5f11de19fca5c87cb203e12ac3de96df11a6234447595a30f7a12ac3e5867f2c0658f476796ed0da6409ca278f3aadbf23ac27996dea03f23aca5c8d19194629cc7af8afd1ede23bcc6f8c2b30da2e3c47a8cf911f64a246329193203e23cc5b1901932da5f5c94e9061346229cc7af901f16c623ec47a88eb297261b4d229a9f169665bc61598df2cd2305c477919315fa3dbc5c78b112502410c60f8c3318ca4a24cb690192fae4a7483099d334b623f41c7902d0b16227c47981ef2af23464651867f19f258b4884912b093e6a3c97496232b624ba447e838f205a23cc0f78d1911de30ac04e809f2d1239eaad8d8491df2) (q (ReplayFast.packedGroup 6 0x573496c57dd91fa0e5c0a29342aea33b5cba85a6d8a9a69b2bafc8eb11da13b447888f9115223f41cb96fb26865d7ac3dc8fd060a0c0c47a840b231261eabafc8f92ebe23c447588ed0fa65f749c598df095667f437f84732a261cbc2a8854b21b246d484185891d7a230c45a974b21d951562cf9454b0ab23acabc9854a47b129491e531791e223dc2559374a9bb23ac70c932729b96726b77982eb52b674cd4a99c8aecf23ac33f9767055257a27d2c8eb08b63e92c2ac8fd31be3a4cc2a524b91d613b4925867f0f7a4c5cc6f9357206e59bab7bd6f723055ff6bfe90c2ab9b573467351cda39a3c9e79394c8b1db6594a6455bda76a4a446468c8f2b7a32043d298eca1c75e4487195c89f4b15347d2597da82e6696cd2997c9caf5724ba290e39c1a3202b9ed3b51ef645d4b9e4f51af8e3dec6408f509eab318c7aa4dcda17a20da6e0cdc11b9a438a8d3c4f5093e469aba1d7431cae1812a5cd4b911ed3f76718974333015c9eba19726b4876364b714e4f9c9e1cb472c9a42b1434f64c504fe991ea067404e8fe8abab57547ee8f8325f5388e3e58e22a8e713ccbd154558cb64e2c3679734b00330ac8b592a13002505a7e3cc2b2f663b22ce2d9dd335567f6c6f88eb095622a4cfe99c4a20f595488387891f8e462ac7ac54d31ea515299cc8f90b1623ac33f98df237e4ce4982845b28e55dd6bba96b71da56016b8198052d095026c6f88bb2496502290cd0fd0ef96a266329a892be95b36c6f88eb2d9a5e6aba6cb6333565d347644eada19a63647565311af5a576c62099cd26213ec6be38c80b347418470a999b191a323cade99a32085485e5bb8b7931aa606e719997aa27f22eca92913eb4cb23b42a59a64b36b6534cda55c391d613b4ae152a3a2ea4a8a9abc8eb0f7a59642ea93569c8f23ac3de84f11c8e606a7aacf551c6a5cca8d2c715182d576e61595daaf3f1ef4475589fb13e5fb4bcf97f09eab318c47b95c91eaa5cce6159732a1df1b3c8775063b1be23ac23b952920c6469279ad11912f63cd27d4c8eb11ee12acc6f8fa71f52485c7d888bb34f53ec647584ab21b23b4c7d886232431637ec6f95ab11aa23c447e991111f6637c17b944d11e623d40ca83f52b3623b4475910111d66324477867f31be644447e972b11f60bdc44f959b11da40ec3e784ed2af24ba4a6683ab04724b7c73a9890a99b30ac47e991111f6637ca2688f311ea566c47688eb319223bc5b18b8f14e62a24c778b11299a2bf4d439669182e464cc08994d25123db470d94ef2fae532cb97996d2c5219fcb95889f0f9e13b46518cf9169658ec73a90cd18ca610447687cf11d613b46848d0b2822414c42e94670f6e1f0c34c94ecb0835094c6992771ef631e4afa8efb2fd23d84c1798412266323464795bd32563c2c3ca94952306635493d988ca20323e486083e3043a62a46f9829d29e257e423b91512bee3b6486b91610e0223bc7fc9100a5374ba4c48588da54a3432c64d44d14e623acacd88ed299a2a247b69289171e65b470d94ef2fae23f4c8888fb31be0bdc47988f520b2305ca7e84770f9e328c0ca8b6319f20e5ca49814d1f3a6324ba3988d25366a746e78c2b22a261ac5889a4118ca50cc99788952d62234446987b732e61b3436997a92fe653b49ed9a0b2086505c5a597612dc666d47bd95f51df64ab4c2092cd2f222bfcbf193d322016106c6997e9305e44ccc9591831a1a4a94c2092d6a0df44cc941d3ff325634348c1589191de23e48e193b926da6242cadcb8f302223d461590cd284a3decafa96ef19024ac482f98d32b7a4ffc94f90011a1a656a792cda1339a3c92b1dc8f10cfe58ea82fcb8f11ea4b4482f93ff200244ccc9591831a1a4b64a08929f2fc65e0c9414e7591e2129473a90ecb2236444478595ba266460cc955911b222656c477959b11da23ac47b98df114212ac3de8f8f09da19fc83790d90b0a23f4c3595ab11f60bdc89b8f3d11ee23f489b98df11f60bdcacd88ed11d61ef4cad88ef30d656ac9e54f3d91f20e3c9938f3331ba11dca9c8f3cada34ffc80091333256460c68692d92dca5b42cadc8fb31be56acacd88ed11ee6a749ca5443b29a66d4640588d9c6a6232925c8eb0cfe492aa76c8ed0f9e13b4ce199d531761a2c25d94ec9d9366acc00972e9c1b5f1cc009424ae7b3194bd65759aeb2440c9188ea12e7944de475959b11da637c3de986b2b5623ec17b83ad26a959fe9c58ed30b261952bb3d76711d549de63c96d89eef4a247b68e1b1eee49dc94b97d729fa38548308c8d191e56f4ccd879b2cfd5136acd944d11d55ffebff9703184244dad43da871c193b1e7638ec9288563d622d98f49e4f4a247939986b2cb659ccb2995aa003344c80052879a224a1ac17cd1120014a966768cfca5b733ac96d5837984260da95acd19256944ce68c9132af9b5f3495256d9adb24a92830d06125494a86be692a0a2d75b6495052a3adb24a8a93bd27722d55edebdb916aae5f5cbcc175425ae5e31babe3d7c718dd54f67ec80692a7a23dac5ad8b511d54b369669744b5334d84d4c5a83b50623c2844d089284969ded3b88faaedb5db447d5199a33223ba7f5cfeb11f562fea7198beb4cf699c86254938816524ab2cc4f52cb168e61d59a389ce739cc47858c7b18e23f2bc9d79311e16576cae9760a4df) (ReplayFast.packedGroup 6 0x4b24a4991cf23a645849d1926906060c14863972126820a841588f031e2650346c991f91e823e9c4798fe52ed223142cf9611327561ae47e88ef072e23c447c88a933b223ac3de84ab31be1b643e59343239e474ca5693a324d20c0c18293411e065034af38fa72e4e587c33b907930d551d6b0f8677251d61aec2788f2b3b323c447699d911d623f43de88ed30d613b43e788f131be51d4c74815730ca4d3cc2c8f3528114d3ed369474b1d323ac47694750f7a61accd99a6ca8eb23ac47e87bd11da61ac27688f10956637c4778397029a66cc47c9475292663a48569161274649a49a0934f2e4260543c28fa721b25d4cbb491952cb966cecd988fca8eb23ac47884ab0f7a23b447e88ef029a0e5cc6f986b268651d447c88a9239e474c9d19269334151d6c6f86d911d613b4236947533c15d7eae892b4a6bf4d7c47e568591ee5a1447888a131be22ecbaf88eb0956584cbcf87bd2dfa3e3cbd19680b37323f4c6f92ed33715e7e47e88ef029a0e5c47b88a131be22ec47588d50f7a1f2c78d900f11f24644b80982d2d014646c6f88bb11fa602c7ce823f047a4644ca2500fb1be5ff645095fcad0b5d7c47588f111ee12ac47e98df08165a140ab97fd11e62314807823924365e7c2cf88f91152657c477914329265becc3d95e10cee19ccb1a500faffa23ccb4288fd02ae102c47588f111ee12acc6f86d9201e19fccaf88f9071e0bac93a87bd0f964a2cb4a87352f265c92807d7fd11fa5a140ab840b2ebe23dc47888eb11de46243de87cb201e5c0479f88f930f20854ca28f132875403e47e839702ae102c47596ad23aa1c04807987aaffb0654baf968503ea23f40ab840b11ee23ac47897fd0f7a64ec3e5994530f2433447c57fd832a23f4b42840b11d623c447b84ab11de1ef4b2c87cb328a61e4bfe96a6ad0b23f420588eb11ee5a14477971b04725d0cb8d88f12d0a5d7c47b8f19114245faba1c8f332be23e41c7985905d64c9c47b88eb11e219fc25587bd31be167cba1979331be231447b8fa721a145fe47b88eb0f7a23c4b4288ef09564dd278cc1ef11d61ef4477867f11fa102c2558e311c5e38cc22d8fdd2ed2570c78c962122fe3ecc8c594f502ba01d488d8ecd0afe607ab8dc8f111ee228447588f111ee12acb4288ef0cfe1ef4c6f88730db21f2cb939374ad0b23f420588eb11e223dc255814d0f7a5a14a5d971b11f222a4caf90c2ad0b23dc47587bd11fa0534205975f11e212acc6f86d910e61f2cb4287cb31be21cc47b88eb0f7a23f40a6840b09560654b2c8f7f328a373ca1e8e192d4e23e49348303060a22a4b90975b2dba6294861568591e6167c945968511ee23c447e88eb1e7e613ccaf82f727464542b42c8f9287a1c0411f823d281e651439a8f132c4264ec7a08f112e4a38e4b19575f91e223b4baf88fd2d0a055c47688f711e223ac20587bd09da61ac84583b5243623e4454956331ce4d4cb5d88ef24d24ce2bafc8f733b3637c4758e3d33b1422e47588f711fa23b43de986b08165a140ab9879211623e4baf88eb11fa102c47b88ed0f7a61acb42987911f251b4a8988eeaebf23ccbaf8e5aa8db23ac47b88f1115251b447e840b2d0a5f74b7d88fd2d0a0e5c205946331be1b6447687d511d623c447b84ab032a4eb4a608e4f1d1623dc47590d925f55306b0f867729815a1647588f111ee12acc6f96852c0222ec45087bd2dfa3e3c7d297a32d013e9647b88a111fa103cc6f88bb11de633c44b560191fa580447c838f2d0a08e4c6f88f111da23ac47b84ab0816616417587bd09da59bc99388ef1e6a19fc7d28fa8a5f7630c97d560191e223acb0090cd11dd580647b98df2c025a1447e840f297623dc47888a931be23b4c0488eb09560654b5587bd2496430a97dcfa7317d5a16478968525f623dca8988eead0b23e4b4288fd31be23b478f840f10e61c044758f9d1fc2166c81d96ecad0b23bc47b88ed31be23ac4788f1f2076580cb7652fbb1be23b478f870111fa103ca5788f111d640eca9296ec9c8f5b8ca2150cd91ee12acc515a71a4d24742ce4d2a9250f5bbcab39286b4db23ac47884ab314623e2c4fc8eb09da23f411c97ed313e5fbcc4192e534d94fe661593073001516eb7695eca56b4ab495a56b391d623bc47898df08ee21cc3e984ed11fa08e433f858b318a1bf436a933b33225acc145825f04ba516c9fc568382ae5a0ad0bd35d342d4ad695a95f5339264aad21c8f134866012d13d557190151ce47587bd28e56616aed97ad1b426734cc25287b05e4a1cd135a17a042685c67b902d34e13ab660b8eacaaaf2d8c4799557219a3832bd1c8eb0f7a23c4c6f9a5f2f4623c445088eb095619fcc6f8fb71d12391ac9ac8fd31be0b94c9a91d4a06f4edc34494ceab9b0bbc17695ccb00b2a2c5a588f114e660144755a95afae6a52841d5f51902420a9abd5c920415d2e9f59250a10757248dacefb2041631647898df11d64144abc98c53145685e7b09a16a6bf0534964966f26be0bb404e9884aa2723ac47884ab314567f647a82ef05da3c0cc5955cda7d65b72942cc632bb6320494995f524c63d54810d7e925624ad48109285305e4004ae693feab7b30acb58941733a65b64ae892ad256a4084942982f2dde56f4afa59c9b3924a127aacc632bb632047aa5a17a56a60bcd0b52d99a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59dc47e968511e65a84a18838f05d642b40ae815b032a3e0c8608239275623ac77b88f111de5cac33f93272236637ccc188bb0fc243d2b3bd6772dce47ac7a38123023e3d5c89a8f491b823e04bba88eb11de19fcc6f84a51b8e1f04a5b9a9b2e7e549a6e3c8fd047223ac477867f043a0e3cc6f8dc72ada5f9c97296e1257213b4b10981d2b4e00fcc9a5775aeea54ec44683692366380caa859358dae3caabf3c8fd047223ac76f84a51f025f9aa18c8fd2d0a23c477b88ef11d619fcb5082eb31be0f8c45d821d071e1b6443994310e0208f4c2a99791dae127c8d094f1326a3a22a18d6852d423bdc47888fd11de5cac3e598df10e61b64475867f032a0bac1f188bb043a0e3c99395f7223605740ad8f83286261d48d0877f1da62254b605447ad0a23c447e8ef711de5cac475867f2d420bacc6f88bb071e23b4a23823933064c9c88d8f3509da1f3cd328ed30da25b2c9d588952a95511e4768ef711de637c45d88f10db24e7cc2a4ef7ad425aac77b81ef11fa5a14b5082eb043a0f8ca2398df10e623f477b8e2311d60654b2c81ef029a5a84478943d047a503c9b55447a1ae2354a234ef7ad425aac47688fd2d420bacc6f8f1f0e0250fab50d6a111fa3bdc17b984f11f15a86b4296a111e623f477b8303060a537447788f925920574a788f831b263f6447888eb0cfe44aa964c8f32d4223f477b8303060a2354b9656a1a9ba23b4b5088f911e223acb3496b2a0df60bc83754dd91e6065447e8ef7060a0c0cb5098df11f25a1447888eb029a52ecb2c94dd1e065cb4a3a92c9258e431c7c18ed700ea364c7ec8df70f825cfcc714df7ad0a23cc0f788fd047223ac13f826f0502620c06f8df70aa6630aa6ed6a111e6065447e94bb1dee49a447c9a3911d65964c6f88ed0f9e6994a6e96a111da1f3c47e8ef724d223e4a5d9a3911d623cc0ca965905ee38cc2a690451fca0f3483154dda60a3b4c3689552a92720fcb2d4ef79dee1f2cc6f86d9292622ec47e96a1047223e44788873349223ac33f88fd08b6537430793929def5a84b3788eea927637c45d88fd2d4208e447c9493075623bc9b698df11f21f8447888fd292623bcc3988252d0a5cac475867f113e3ff422d958f094a43b473c8ef6ad435a84c6288f8ad435a8447988f911fa4c3417b984ea61b23bc47e814d31be0e5c93a88eb11e25a8447995a3118a1f2c36c88f91c46613c2cf930d1b9e20dc72995a526094ff661599a7282e6612b50d6a1318a23e2b50d8df10e623f4c6f96a1281e4ff4475819511de59640a683030f961b6447c88f131d6388c47681ef26d55a8647788f111f206549fe926911fa0bdc0a6839726865a84b5688eb2cb20c1418196852e42613cc109623234e06040bf912d1fca5d443e598df0db211bc82499e1258e5cb49985751aea246247cf51a791fa4ff417b88f9309e0534c6f8397268649a4b908e2311e20654b5088eb2cb20c1418187cb0db25a14b1191a731be22cc4608e230f961b644758e5308de393cb2186fd33c2127c3a4934b1d9e1f0c963859b12125cb474b51a7aea207bcb6e8f03258e469c76798d72dda4c2c99d8479204e6644a29825f218e448403a9896b04323f417b926931be1f2c36c88f1244a166c82498209f3f3e7c86350498f96637c36c88eb1ca6393c24f96eca34f23f4c6f88eb234e43f425b9048aea31f2cc6f86d911fa23ac4769a6508ee4df48248ed32ef6166cc41975131ad5a86475965931be587c33b928f235623b47888e2308ee4f3cb508e2b0982428a87ac7cb31be1b6447888eb21ea48b441f99491da6129444f90eca7fb4ff447c98c591fa637c74998c4a7fb23bc47e98df072e053493a8e19281e08f447581952cb21f2c36c88f911e263ac71188ed03de4daec6f86d911fa23ac46a87e11d265cb4a748ed91d9e568cb7c936b27fa60a2cecd6132d0a23c4c6f88eb0f7a6764cd99a6d232223bca399603201e1c043e5908724ba1d64cab500f91e266cc45098df1176403c9348896a01f23ac47884ab0f7a6764c6f99b334da4644477867f2c0651cc80788f311fa66e40ae97271fba62a41c788a11176660c90f9a5f303a1b5c3d6954b2e2a42f290fc8f1336623f4d36838f238667648c888ef28e6403c479972733720574475867f2d0a08743de84ab243e4d64bf395e904ca0a7c15592fd1b26629a7eec1ef11d638c47178e331fba5da4ae19621303a462c76d8075314d403ec6f88bb11d65a04ad18fb6ae4f23c447599d9336669b48c888ef0cfe12ac3de87cb11fa637c43986d92e4e22ec807926905ca653c85e954aa01f6764cd998df11fa23c4d36900f0f9623ac8c888ef2c0651ccb42821d071e5d9c278925d0eb2655abb3c7cb11d6580c478867f11421ef4255921f2ece57a4905999124da37c4b7651919142637c47587bd11fa0534cdc87010f962354c7b9191351a23cad36c8f911e2403ccd9c8eb11fa66cc0a6968511e223bc33f9a6d05d60e3ccaf919b228d66ce47e9a6d05d65a141c788eb11e212accd98701047e08f4bab8f13228e63dc93696211e8222848d95a6d91f223ac47e9a6d029a23bc47884ab0cfe44a2d36c8f92eae69b4c35575791d623c425588fd31be1c0411f823d2eae3c4cc7b9621303a3d0477a586b91fa23bc1cb88f111f222a4cec88eb0f7a12acb4298df30d6) (ReplayFast.packedGroup 6 0x608cd215071b1be3424685907106ce5f9acebc8f131be4d7c477905111d619fc8278e29315222ecceb9a9b08be429481c88f126be23bcceb9a9b31be5a8482890a511d6117c3e088d511e65e9c47681ef0cfe413c71498a911fa0e3c11c88bb1c6238bc71997eb09e65884c0e951f1db61b5c3898ffd2ede3be49999885244a225c02190470c4a66047955039afd613ccc0e87ad2a3e1b5c389954b207242f2bf5c8eb298e675e82798df1c5262a445d98050db21f2c4398fbf2a523a1485e5805ad0a6764632904f22f62d2c5b18a73330e4e1494492ab27ee4d7ccb78f7d15fa2c4447791932f4e3dcc47996a111aa2e3cc0298373086305ccda8f7b34d24a54b14994d24ee23444698a8b11e2637c82888eb0cfe38a4c548cf711fa08e471999d708b6328cafa8efb2042634c89787cb08de5fb4bf996d72fd64b9480596ecaf4f29cc9448b4b2556661c9fb9a6916c64e149af996f1efa4a54b5088f111de23545c797a72c5223ac276903b31be414433f904f1c5262a467b9685043a23f41c7823922f6676463288d311a255d460b98f53336532c6518d9711d613b4c6f88ef11e2234caba96b29b2f339c6cb96b7329a5b8c5bb8b790db25bb4439997b2d69365e47e838f0472637c88f8d972d996146c2899c8a6bf2d2c5b18a73330e4e1494492ab27ee413c71488f311d623545c7935f251a5f5c4769a532f4e58a482c98cf19ce413c47996a131be23c471488d526be23b45c788fd315233dccec8c652d0a305cb7a999b2996627cb71994d336a49dc7bd92a91fc223ac47684ed2d4223c481d88d111a6413c71498df315233dc47e917b33b23194ba9868b19465adcba087b7349a4ec27f0d89d223e4a1cc288c791901633e82796a131be23c4c6788bb113e225a8dad5f531a646d2b5bd2772d6d38a647896a131be23e444f95fca09f413c47e8e29071e5a8447898df11d6167c4398fe12b4638f47f58fb7346a5ee41a5915ca09f23f4714838f31be1b6445d88f111d623cc82798650f9653a4ba5815725fe1c0411f823d27d6235446988d1275e51d4cfe8f0324ea497caf1940f0e561cd4936997b1dee222488552ff91fa5d2c0ab986511e607bc8278e29071e23c447592ff268641fc17682ef1fc23c0c46a9459310a0104abf96e10f96637c36c88fd2a4a17ec99f98d70f4e402a77bc5fb24495d2ec3288f31c5223f4ba5823f1946235477b92692b9a426277bc8eb11fa5d2c38088d111a608f4479823f27d6637c36c87cb204e21cca07904f1dee6194a748e3d2d0a38a410e838f117623c4b8c9a5f1f6e222476b849f2df253c4a3a971724825cd4cbd960eae3323f4ba588d5047a23cc11f93eb194661948278e292a524264779814d2e325b72ba5d04f2a4a637c43987cb30ca23cc71486d92d0a23f44758ca32e9649a417682ef329e426478188d5029a5a9cae69453005611e47f8988331ae5dec95e84f131c95d2e65188f3209e3bdc6738a7325122d2c955998727ee5a84a9298df10e62c44ba58a8b1c7a619467b8b632d0a38a410e88fd071e1b6461588bb33b23194d3488f111d650fc4778afd0cfe464c9678f731c42674c983909934be3edc82494c7093e305cb7c9717282e41c4c2692772fc65adeae897ad34de4a1a84ccc2b16c65d2c54588f1169623ccc328a7325124aaccc393f715fa4b3c58888ef23263dcc98399d918ca674cd348e2132de413c77b8ce719ee38a4c6f86d92d4222ec47e88eb2a52552c46a88d311a216545c79099300a576cbd9975f1ef649dc68495f525525adc1b2902131aa4b34c69574ba09e23c4475903b2e95619682788f111d623b481d974bb1be5494b768f1ea09f23ccb428e29043a23f41c788f131be23ac1728e23209e23b40f794e92e9623bc33f98650fc23edc76b849f2e2e0cac8a8923d34e161966158b6311e25a8471488fd05ca6a7c1c7904f15162d2c47988ed14e64a24955998727ee07bcc6f94e92e962bf49678b1111de464c7b9930733b23194ce99a691c424144475867f32de1f2c71188730db222ec46a88d311a22e3cd2195db2f663dec93b986511e6637c45d832b24a24574c295865a2a2470cc32815d02b61c0411e940f1f42409c3958ca327d63b5cafa95dd2a3e3beccbd870b16f2305cc9498d3342e339c404858b101648bc41b523d847a53c2917c5e723715d2e47e82e511e60e3cc6f814d287e475411f823d2e95413e3e598df1c4623f41c786d911d663ac81d8f1f287e4c9c7db96ed209e23ba714cef711f15d7e61595db2f663dec93b975ea34323cc0f794e922593bdeb5098df11e2227cafe56a1ad0a23c447e98df11d65a841c782eb11763bdc8d08239330659bc9d593272b4623ac47888fd11de5cac33f911b31be167c714976d08aa48dc91786d1271648f4a14522f91fa637c912922f111a5b2c8f651a19dee23ac47895a32d425a148d0985511dd4686c6f8e2310e61b6447e82eb07c622ec10e838f029a50fc8ea8701281e468447e82eb071e637c1959a3530ea4c14b6d51a1a34265e277bc8fd2d420bacc6f968507c622ec10e838f1dee055c90d92752d2a63bcc6f86d9234265e277bd68511e223f44798ef711de5cac475867f032a5a8417598df07c622ec10e838f33b2511c0f794310472660c993911b275642b48e1815d02b60e947c199bf20a2)) (q (ReplayFast.packedGroup 6 0x64feae893b52bea675c810993f2b92415c7235a6fadc669baa91c8f30b264d9ca9186932cf53a66cb38b8f1d313d4e3078f5308ce4c2294bce391c6a38c4349967eb4df6534cda927734dd5e5e43392e9270e1164bcb5303a7a63b3a961d2c3260538b62c5986d032a64b4b16526fb0ce615ac06d7bf30193dd6c08994ca0ab22fc82a51cd971e47347ba94fd1c2a4a044768a8b24de5214cd38b4b33365c0c9da99b52105386e2609386a157117485550698f7241a2bf2c67f2fc93a66b47959d24b66572714c69328714fbe3dc93ef1c5141be64096ef2b9241bad37da6f33ad5cbe3e586f50db221cc9f79051117638f4c0c8ecf1f4e3994c984f25b3563c94b974f65a0a21ee47b2961b1d32615a970c8a10952619c97053619142506a818c68920615aaeb55995926c13d8e479917916c23d8c7b8990b1c3638b494b97d729fa45acae892ad308a415cb71972f276a57d4b77982f226664ac8c18d0d27fe572464094252f2244bcbf1941314e9548e32c93df2a45634647988bd0dea525c3e586d910e6130cc9898191e023e9aa16c1ef18ca23dc67388f911f633e481696b727423ecc0ae969eb3535f2ca8e58e185ca6384cd49a41285946ee47687cf230e12ec8338fcb0f1e39dc3cb902f208a181c2cd947ca32f056ca7891971db6085c8dd98569fd76384cd49900a27f23ec45d88730db244fc9cf85951fd54f5e0f781a5034623b49eb948ca353076c0a693611b1a41e417690c8ad3f0f8c7c199029b9b167c45f87cb1c7a21cc36c99bd2bbe3edc6e657299e2207bc47697292d3e13143e7947d23525272c7fcb1111de2bf48c998ff20ad5706b77906ea7e7167ccde94972a516576cb38b1111de2bf48c998452f4963669fe8c80b53f6a7c47c98d911e607b4cae88f7114223f40ab88d5081e4fccae0819303223e84c689a9f265a23e2c68c8fb075a52b4c6896a52d764d1404c88ef265262044038fed0d76587cb8493871d196a7e47e840f353e23ecc6c88f332ba23dc46a9a2321b64bac76a91af11d96a7e47e840f353d56269da9685abea675e47e95d1250d614647e929130a16366c6c9a2311fa055cceb58d9ac2623e4d11995d11ee2284d4f88fb2f724756cde9496b2b349a41729958a92f38f47db4efd8126588477e88eca1371d84632595d91aa23f4cae909b292e23ec0f68157081e510404c98d0a137426c8ea82d331b223bc2c5968511da1f3cd11889f2b12525c47d995d025607b447e83ad02ae235420793f322a257048ac98d103260be444b90c9047e00a46ea962320f25194b5d93452c3e443c994930f2c5a47b49a095bf2a0637e4bb191c71fca17cc72858d191fa0eb48a882f931a1426e8ea98d911de162cb4288ed0f9e227ccae81ed11fa525c47d815710ce103c84d95c12e3a4bbc23b86f50e161c54afd93e70bea585aae3d02119020d6cae3509b91de23f40ab88d5081e4fcc0c88193213649a417c90c922da413a8eac8fd292e23ec172968511da1f3cd1198d932ba04ac1d6815711aa103c9f991d526aa06440c9830b2abe478c7c596231bde1304a029a8eb1b3525c47d88f911fa103cd4f5589b446562447e815733ad562647c88fd292e23ec2079a9eb2bb23f40ab9a2311e6675c47e949711f623e42079a9ea92f525c99688f8b21f06449f58fa1321d525ea4b995d11fa235410e838f2b12103c86dc8fd02ae4fccc6881910326436aafdc40f2bf55056544984514ea23b4a7f941531b23674b715497a92e4cb447c5497a92e5a149be88eca35f22ecb40961b1f6d525e47e88d532ba103c47e83b502ae4fcc83f81910326465acaed68511da23cc26288bd2aa9367654488ed20ae3674cae532db446394a7b7cc2b260e23f495a8c6522ea1ee49508c172ba2505c94399ab2f4f5cf4afa52b598564c1c47e99d32ebe4184a8c92b4a5d723f4975809303ea055cac281932f4d6596cb28f6f151655bc53a4da195fa3dc447799d330865a3c6d099cd265a4e12b42c8fd11aa5a14477840f292d5a16b429a23235e22ec04981f511fa055c46a840f2b0a59cc0c992eb1f425e9c9c098ccaf4f5e9c47e4e53913e57f2bd3d18f2f4d46beb4288bb20a223cc2cf91af10e61f2c36c99bd2dda635c72993a50bfa58ca8d7d685344623cccb888f911fa0ed4c04809303ea055c207907f0f9640947f291aeaf4f59ccafc58b391f20874a6d95b707ce3782b4dcf0527d5673e45f987cb33323f4b589999282e4184b5b95d13396673cb4d9286ad0b23f447d83ad0126055c46a92eb2d0a62cc2079150b1670be420798b2a56b57449da92b4ad0b23f4d1188fb02ae23ccceb88f9081e6a7acebc8bf30da5704c3e549d917e18f4a4e568386920d2cb2d9812a7c323cc45f95a50dea1f2c44f946128ba650c22e93e0a5c7227c97156a1adc65d7a971d771093e4b8a7eac2d3187e3f541239962a09f23e42c5945d10ce1174cdd4e29a8fa41cac6fc8fd081e637c71488eb11e2568c8278e3d1f6d413e71498df0b3e413cb5088f132e223e4c5495289c53413c47e8e292d06637c47599d734be531cb42904f11fa5e9cc6f96a133ae328c3f08ce71c5223acd2f8a7325122d2c955998727ee69a45b1938526be65bc7be929515fa2c4447791931ee658a447988f10cfe62a467b917b33b2319460b999b2996601483896b7329a) (q (ReplayFast.packedGroup 6 0x682c91c8ce72ba22d2c8c988f722ea30ac4508c63283668b474d8a752e06576cc1995f52cf633e4d0b9497103257249c1965b25a65cbc6cf523996c63f9c53a96fd91ee228425596fd0f161ef478d867f28de024cc8d88f9071e0b9491c919b2e465c5c8a68edd26ea0d247689763016a02cc05b8dbb00ca577483c819129ea53c47d099170e26591a7f3cce7194657448c988f722ea318cb8195db306657d4b3d8cf9342e572496997451d5a406ec92972f20354bae5c788ed11fa63440f791e90126102c9d0962b1f6653d49759a9f11fa23dc450840b11da07bc0498195325a162c6f8941319f21f2c7f38b631946318c5888a8b31da659c5a593f72fae464cb618afd308a6694ce99175290a687c53a97032bb660ccafa950534163bec98b8b63324a5d149698c7929c94c5ec188ead25a6572495792d718f24b42975c8fd081623b40f78093032a64b417b8b4b11ee228447c8ce7071e4bac47b9175353e2a2ccb38b1131da2d2c9fb950518c65f5c8c988ed11fa5b0c57e9845334a674cd058ca319ce574447c838f081607bc0498195325a53d417b94851142506c9ef9317117e1f2c2cf90511d2638f4aef972d1d9d4c5e67c935d2e0629d43de84ab2dfa3c6c05a9239262e1e2cb7f52eba5d633e4c908a750f7a12acb7e8f1b016a1e2c9ba592191ee45d4d4f8a8b32ce2c44c7693f72a0a318cbeb919311da23f4b618afd308a6694ce99a0b19465744a42970326b95396ae492d12e934b5c9575413a0a23a4c71e8ece9fcf2284d4f88bf28364f7c887863b0c7a18d46f593baa6eb23dc25588f9114248e4b7f9374a5d723f48288e9329d238f49288ecf25d65ebab7fd7172dfe5a329aed02d11fa576cc1995f52ace5bbcc1791333256460c68693ff2b9231e464058318b1623dc43387b90d8a42acc1858d1b2d22e3cd4f8b11151663b4c7997d7253a23cc47b961322f22d848ba91e932ce23b4a428c6319462d2c9c2968f33a6682cc6888f722ea65a45c79a9f16222a2cc7698f32fae4a7463188f322f2659c5b08b4b270a5a3cce99a0b11fa584c8c991e911da024ca428ca31f262bf4c2290572dc6576cc1995f51df64d74479917916962d848c98b11308a415cb7188bf2b4a30ac47b88a12e8a29d4b01957909563f9ca0997491b3d4d7696995c926ba162cb35941929ca22fc439859f11a63a4c3f08e3d0db23b3c468945f09866484c9854e599f24abc96b8c7925a14d7647c8ce7205a559c9ae58d1b45a3a6c53a97612dc6576cc6898331ca657d477d8cf92042572463c8c809d3723dca3796032af23f9c74d58d199ce574447b88f3345a22fcb0995a522ea30ac63195db306657d4b3d8cf9342e634440c95c9182e596ca7292d2a55f23f495792a525624004899992b25b2460a9aed02d11fa23dc8ba8c6325a657249ae982f226664ac8c18d0d25b64b5c63c92d09b6733e4b3d525bae1623f417288ef029a00cc0ed809324b652bc8a8927f2e0236cc6d1824922c93a2647e840b1f2547a6476809311ee23f4c1a91e9171e6a7c5888a8b31da659c47688fd11ee024cc1a8b4b27ee5f5ca8288fb29d245d467b948518c6328c8c98e8930da2344469991b15fa6114cd299d3341641dc588984511f61b6471e95250f9621cc47b88a12e0629d4a3784ab2dfa3aac3c18f1716c6415cb7195712e3e5de283bce5319ce574447c8c2b2bb660ccafa99d72042342468595c910a20d9c1b292d329b641dcbc884792a66305a8f4c8ef30da646a78bcfe72ed93a2647d94e903de1b6471e88bb2a4a21cc450840b27423a4c0ca94f51d9e64b476b84a32e1237c4a788e8911f249b410a8f17071e47a41e292052bbe3e9cb9a84b7326160d647d86d91c7a22ecd4f952510e623f4479859f306a5db4bda961311f23f44261993124d20e3c7888f011f4e5104a0788ef264e64ba7c9c8fd029a618c7c9501590e61f8480a51078086363aaa4d79b2a92441acbcd79b09521e2401798be9f373b4ca148f9ab0ff0b641cd840530fd47666409a7eab17183cac556e98ff25ba27ccd6c72fe23e648ec58f796c623cc58888ef15fa6574c2299a6b03b6074c7b57d5afaa4802834d06911ed5f4607191d8ae5b130c9dd59978816665cb96597584720654169840b012642e40f794b326a24e84c9681df32ea53d4a78821304be097401a9508b4ef23ec43986d90f9606542059a772fa2166ccbc87752dda398426088ed2966227ca4551d9805e0a248ec599f8cfe667cbb855bf971e5b8c5a59056b4cf099c6ee596184720e3ccb088f72fda5b1cbc198d522be699c3c2934125ca22848475917b22e23dad42c8f711526a7c57e8f713232464c5889043250229d42559a84a8cb66d4c1951af96c646ba8acc83b101220e4b7451af96964e12975ced71f41436e53a996eb44723b423b87d30e0263acad686cf233d44c60a6840b1f26025c922566d91de1614b3651238e2a51727edc8671fb53e4e2058f929fb73f6c7da845d22455f6e175840b2fb6496a948cc633336505c63188f7276a4a4489890b4a59b5c0c96697912b66565281bc8f30f9240dc7d756a5ab3e4522996cc65333142ae85588eea2d7219ca4885bd08b223b4b0b962aa61357d4b3dc8f919ce40b4ceb4e47ac466a3a74ac8f326ce4f7c74a520191da1f4c90058cb91fa23bc1c891993195) (ReplayFast.packedGroup 6 0x1c042cc94232bd968e6d4f8e2911ee1f4c7cb538f91fa0b941c79387264e4e3c76d823f27d55356d4f91e9346e23ec34988f72f921f4c23b9145114206549c794d5353e1a4c7149a390b323cdc3079916b47323dcbe496ed353e38a4c8b94232bd9645e47b95e51da54e3e47e82e529ea16ec9c391512b0a5bb48b0932f286607bc80286c9283619142c9938e9f2f131445f93baab6b5bb4ac595ed0e4e1fa4ada54b9a16a52d4ac4508d8fa611dc7379201211a52e4a3e59c1adda11dc2c588f71142219ca489319263e42ac97499c0a28b6a7c8f488f30fa623dcbe4914528464e1a8a2ce29228a131445f95a52dda4eeca1195eca4b723f40a69a5111f60b948a898af1b9e4cbc39790051d46164c8cf51e991ee23f4476809323d2496cc3688fd23d23e5c47d83ab19f2645cd1c88ed29c260d447b9175220e08e40498c631946646c78d9831182e473453a867f1ebd473647688fd16966a7c8c98a8b32ce2e3c588809332362bf4c7693f72fae31e48e6525b91de3a2492d531b8b1623dc450931b290560c647b931b30623fbc3f497969e3723f4a7a93b905f262127cbda39306a5ff447b5917b47260d447b91e931525ff447d5a39971e6a7c5888a8b31da659c47688fd29c22d2c9fb97d703de47a4b3098350b16464c47b91750472024ca4288a118c665a4651840b1f264e840ca962b15fa53d4c969845334a58a4d1c8ce5322e68e46729969171e6a7c5888a8b31da659c47688fd29c22d2c9fb97d72326024c2058f9315fa6114cd2962903de0654c9693a129ea58acc1a858b11ee45d48f4823922f652144508c6319461f8485b88bb2ca23e5c60b999b3416574478d88a1353e4d849ef910f0c6a3e6a78dcb6318f24ed4afa8f1b2ace29d49498cf707564eac17b989121021e24ac388251cd61de2c8bc8fb19f24eac1cc99172c324e647998a750c2641a4b8197d1182e60dcca699b52fa6666c95198332ba257d495696ef305e44ccc9591831c3a31e46404f1b91ee22843de8f1b322e02e405d839904ad68e6cb48b8f353e2c4454598ed32ce23b447e94e116964fdcbeb91930126102c7c98afd308a6694b1481ef032a64b49d094f5306a162c47b917523d208e48bd94851142318c65198a92d5223ec67b88730fc222ecd1c8c793062385460b999b276a57d477d975b11f61f849b0859f29425602badcb632eb629d480d8c812b924abc96b92d132c244babadc8f70f7a446cbad54e1b06a162cd4f919311ee45d447e91e9047245ec5888a8b31da23b4a4288a118c62e3ccb488f316c263cc8bc88bf2fae584ca7088f3353e23dc45088fd2c262e3c5888a8b31da63ccbeb917916c260d48c9917523d208e48bd88ed01265214631996919463e4c74c8afd2c5261f447988bf11ee228447e961304721f842cf88d111a642a41c7980b2d526164993964b20624562854c8f30b3e524c47b88a10fc222fcad296130b163e5ca148ed3309e23f411c83ab21224eac17b90a929ea42048de881f2f1961f647d8cf9315242449d58ce529ea0e64c8b8a752a0e60dcc219a0b2ba231e49da95f516962bf4479917916c2464c47b917518c65ffcbd68c812b924abc96b92d1225e305c98d998d30625e5c7f754e1a9c261f4d5188fb24d22bf4cae88d111a662a41d593b926da5a3c67299172c5229d4a8398373086682c47b94e119f245d46318ca316965064bff97ad306657d4ceb8d0b33165714b745835b53e464c47b917511fa47a411c917b16222a2cc76996711da52144508c63171e65a447c8ce731520e3c97588fb19ee2bf4c2297b72fae60d4b308b4b334a58a4be0997928de47a447c98a92a9151be5b18c791c2a328cae88b11308a464ccb399a531da5edcbeb905111ee45d463199d7255a57d494993b514ea666ca378c170d6e1bd4c0e597991ee65e4b2a5549a7e623eabe0d969171e6a7c8c98a8b32ce2c44c7688f711da47a447c92eb15fa6114bdb97d711fa60d45a599a52c5207bcb3098a919ee23ec1c78ce722ea08e48bd8093290a22846318ca308160bacc3f96a92c564c9c1d897c111f247a4c5493f311f55f065b18c791c2a5744be0954911d95f06956929314ea51bc3de8f1b322e02e405d87132f814a4e58898452326659ccd298ed2f6e5f5c47b917518c623f46519703203660dc640984325265724afa95c0a0372c448c99703308a659ccd288f718c65eb4cda97ff2036305ac1ac8f711da47a447c98a9012660d292dd2eb11f26a8c479961532356a8e47e9971354623ea975c093114223f4c36991b2d5623ca8f4c8ed012623dc47e91e925d623bc0ed8033072e3a24a73925b31a261b4c8d525b91fa4bac47788ed012623dc8f488f924b661b4c8d525bac26496ac68c8ef029a0e5c47999cf2c263dac3f587e931e260b46e78dd11f425c04c0e82491b6d48e6c199a0b2d094baec3688f725d648e4bfe8cf922ea6a7c5459967162263b45c788ed11fa63445a593f72a0a318cbeb9193343e29d4b4599a533a6682c04994851946646c57e97032bb660ccafa8efb204268b447b917529c233e481095c918f23202d16d5c916c64b4c57e919316225d147569925263666349c39830a47361b49758b8f353e2c4454598ed32ce23b447e98d116964fdcbeb9505232623dc8ba91e9012652146318ca332362bf4c2299a533a6)))) (q (q (ReplayFast.packedGroup 6 0x68acbeb919311fa053457e92812086674c82d88fb228a65a494e82e519f20e3c5b187d319463b4c76e95ed18f245d436997551c2a4ed48138ce72bea3bec72c935d246e56fc936914d2fe161fe0ca958502b623ec1fa987f05ca1cbc39586db1d4640fca1498b71eb236fc8969247068a432c1d4802f2b3e43bca7890c91b624d44ab491eea1df37cc10a9212a0b71f4c23b905110e64464b768e2b0e5657b482d4e83a9c223f41c791e90fa66a7c23b88f711423a0c76b9867094643bc47d82e52b9e056c7d094f70c0650a4752946b35264852741d4e111fa0e3c8f49a9f08ee23dc4508e831c6e12a4bc7870129ee180c46888d30f4e4612bc7da9f23d24514741978f19f223ec47b8e351c5e42d471b957129aa68e45b187d308ee464c4508c6311fa2e3ccb48ca3162255bc53a998734565f5c94e99a91db236840a68afd235e4a04b4795bf33a6576cd0598332bea3becb3d90212632305cb0e4da191fa0b94afb95f9047e08f404b9885285566a6cb48b8f34726a7c58888f723d255bc53a998734565f5c94e91451d065e3c67c8e351c5e42d471b957129aa2d8c8c98c6311fa328c9708c173352053457e91af25025a3cd4a95bf341631e494259a998562e3cd1c9a9f1622661cd1597d71d0647a447b92e1182e5ac4cb4929d11fa4514bc788fb05ca38d471790b51c6e55c4c5e94d516c6318cafb823f047a4facac299a9169607bc57e91af1b422a24846968f34163f9a877c873205643dc3d390eea30b4614908578faf1223da741d4d5353e47a423b94e1264623f41c79a390fa630ac8a2919311ee22846318b8f32d2328c5888e8311f633e417295cf029a05740ad8afd1ee26464d1597d7253a5e3c8b094f70e0208f47d0956f27d6432453a92812086674cce08e250afe3bb471c8e3320d242d4afa9a0b2cf649943619a8f1de617a44689623248e478436d8349061e409cb518eaf0e86423c9728f210cf63fea776c8fd11f60b9467c838f11ee318c6519a9f2852182477985911cfa3b4cb03962318f264048f091751c2a4ed416c8eed2bea0c34b3d59c198c62e3cd1c9a9f162223f48f484770fa6538474188fb05ca573c0a68afd1ee26464d1597d7232623dc1c788a129aa5e3ca7b87012ade29d4940904333a665a494e91af228a23dc8f48cf911f65384d1c8b6308ee318c5c78ca318f245d470a93b52bea3becb3d90212eaa572498f8c81182e2d2c9fe59cd95fa6a7c58888f72ade29d49408c2b232622846318ca31c7238ccce690b5341641a4afa8efb2cf64084ce086c32b92305ca0b97ad25a65e447d3908f0f661eecbbc96872dc541a647b8e391c6642d4ce68c6330665eb483499dcaf1f1f4c23b860321ee50a475287a72de25e3c754872c9d07414443994d9adda43daa6ad1e911ee586c47e88f723d24514a7094d508ee1f4c45094d920a23a0c25497631dbe3bcc7e7889328013b7e76f83f505d61f4c47b878929c64854b1b934131fa1b6cb624e83b2d22e3cd1c9a9f162223f41758ed922622bf47b8991934565f5c94e91af228a0fd48f4847729c20e3c3e98c2b11ee22846318ca31d061c0437a94f7182e57ccac58e81352a42d476997e334163a949c78a8931ee505cbd698332bea54f436196f0aa7b414467c902d11fa328c67395d1255a5bbcc1791333256460c68693ff2b9231e46404e8391fa6a7c8f484770fa6538417595cf32d22e3cd1c8b111db244c457e8f71323268acbeb929d0afe41448a283f530fe06541c78b63232623dc4508c632ade52f453a916129ee4a0411e8fa120864324ce98e83320242d47699a0b2a7a43240ca81ef00ea5774c969092aa7b54f49328ef3248e478436d830d204e640c7578db5211207c40de96a4aa7b23dcab78cf9353e318c6518b1119ce5744a9e935ca9b323f447b91e9228a5384a6a902d353e11dcd1c8b630fa6464c4508c63171e65a46518b112dda55bc53a998734565f5c94e94d919f2389c71a8e2f1c6e12a497090b52ae2305cbb1814d15fa46bc94095bf2d1e6a54aed9a0b306657d477d92ad2c3a5fa4c1791333256460c68693ff19ce4234a45962a9c4f6a7c8f487d329c223f447b914529aa5bb4a6c9a392ade0fd4c3f82eb032a11dc1c788a1297a4584a7b9151047a056ca7890c91d06640444893f0b1fb63f492390cb06ee62aa9c7c19503de43f481a55cfa2a257dc8b0870121ed587663c8f54aec70654ac281ef2855640676e860f0c123bcc8f0915b06860d1486581bd3202019407c9148aa7b2d2ca0a50939dc655bc3e990932a7a5d8c017961d206a14dca554e8387ea61fc1758195353e182c3048ef31d0647849e18fe303e2567cae754d990e6536441495f2a9ab504c47d54e1a3d223dcb0d85bb29ea23f48f487d308ee4e1cb7697e111f60b948a891611ff168e68f487d3353e11dc8a288f711425f24d1c966b2dda645ca709a9f23d2451423b88f72f9268e4b3596ed29aa22843e98693346e23ec9c78e271c52579476954e1a9c223dc8f497c928464e1aa70ce2929c2389c7cb54e1b53e5f24b3596ed1c52162c3e988a1112a679c76994232bd9679e361910333ce550ac8bd41b11ed389e349860f2bda18247138647351d68e647b88a128366a7c47e88f723d223e4450914508ee1f4cbe48693346e23ec9c7838f3472562c30794f70c12) (q (ReplayFast.packedGroup 6 0x5ac4c21927d2086505c8ba88b125465eb479795d130664674afa87731c7e4a1c8138f31222267527b0da9f23d22c446518b8f347261fc47b956f14ea661ccb49a2b2fae4a74bf0905b19f247ec8a281ef151223f47b0814d31ee60c27b0d1e9353e61fc47b905b23f611dc78894bd22c245144a688fb11f2162c3e988a111fa454493482f905f6679c864942932fe1824cd697552bd960c667288f918c623dc63c9755306257b460b94b52b7947ee47c88f72eaa4e1abf0d1e911ee37fcc3f88f723d245140ca9a39171e5f848fd9a9f20b623ec1fa88fd05ee33e447b88a10fa623e42c5889533ce50a46158b112ade29d4cc39a2b2fae3fbc60b96b132d24a746728b6308ee464c6318ca31e2207bcb1c86091512458477991511bf60534be18afd31ee6044ce99417254657447b093d32fc631e4bc891751eaa4a4496895f52e913d866728ca318c66a7c58888f72ade29d4cc39a2b2fae07bc54488fd20b623ec17b88a10fa623e42c5889533ce50a4b1c916122a20534c7b99d332d24a746158fef182e5ac4a0b92a32ba22d8c57e919308ee3c443048ef307ea37ecbe198111ef233e467288f91856318c47b88fd18f245d4baa8f55276a57b4afa94b52dde3d84b6851fb9e5256126ffc7d311225002794da9f11fa228423b87d3032a23e444a8fef0b16679ca14905b11f60bdc1fa954522c23ca493293d31de63b4c6df91c523c237ec76e8dfe9e5323e4baa9a9f114211dc3e98195112a3fbc2c599e72852416c47d82f707ea55144388f290d321a2c2fb947d2bda234444887b11da61ecc7d58669307a47ea794da9f20b623ec1fa82f711421f4c47c858b112a679ca14819508ee52f430491611de643f492386db11223ca2aa2c8f90e5e1cacc5b86db1eb236fc92395452a020dbc1bb97112a855f8647c9755270d416e3e9905b2fc24e1ac3fd1e911ee586c47b88a130fe38c4c3f8e371c5e55c447b8e35216a3a0c7889a3916c647a4d4f8c2b228a464c63188fd171e65a46518b112ade29d4cc39a2b2fae4a74b3394e120a223ec67c82e51df6053457e91af250256fcb4795db2f66674c9839833254657d493190212b9231e464054e1acce65a45c79a39353e2c4447b91e92ade29d4cc39a2b2fae4a74c3f8e371c5e55c471a90b509523a0c78894e111fa2d8c8a291931142318c65192e1182e587447e838f03260644cfd8f151f4257e473c918f005262fab0ed585029a2bf48d792812b7e5a3cd4a95db341660ccafa92631e3e33e4b0e90209c631e9cbc55667b0fe3a0c78891e90fa6451447b88a111fa0654175958502b6599c2bf8e30accf23dc8f4987f2ade29d43e992e1182e5e24b3386db2d89599e67c8ca318c62e3cd1c9a9f1622661cd1597d71c6e38bcab888fd1d063c448a281952b0a05348d7968f33a665a494e8c2b260e23dc8c98b6315fa4a0471a95bf2f664a8c85a95db306657d4931966729b65e4496995c9255e4b5c63c92d09c63428487790358db65b12850d0c9325a4d22c3fce831e22538447e838f347247a43e99a9f08ee30ac8a288f71142318c5c7996919462c4482d88fb19f20b9477d814d02b62bf4c3f8f710e021bd4b76991929ee305cd1591af352a5f5c94e90a102b6053447d82e5071e1f4c0ca83f5206a38c2850d0a10dea6a7c47e96ed0e02057482d88fb05ca0e3c3e9847711ee22840e381bf27d6580c10a915f257a3a943a399e11d425bc2850d0a11c7238cc75290b5341641a447b86c32de141a6b3d95f520d263dccd38a8925025bf453a50a1b53e53dc3e994291c624284b118e7d2c0d61fe47e91451d063c44d4f91e929c2416c47d82e51df6053457e815b02ba33e41c79a3916c630ac8c988f718c62e3ccb48ca3162255bc53a998734565f5c94e987f235e4a0482199d3260e4c7c43894f70bd617dc11e93eb219264b45a599cd0afe4994b498c17282e4ff48ba92a330664c22ce6cb6311ee55bc53a9a9f16963c44c968b11330e68acbeb919315fa4a048218c6333a665a494e905b19f223ec34c8ca3339a31e48ba8e15276a57d4931967b20424accc6c95c8a63f6a7c47b91e91d06538482d987f0d161f4c23b872f0e563a8ca1490a1263e164473e8ed32222581c3a688d11ff54c7ed4f88fd11ee47a48a294e11d063c4447d82e51df611dc3e9872f0e563a8c6318b8f34722c44ab78a75330e68acbeb9193029a2bf4940904333a665a494e8cf916c6328c5a5996f18f245d47fc8e15263e57b460b95712dc64a1295ec8fb0fa611dca1490a1316e164473e8ed32c0e3b7495e96230db63d648658dbd1b8a452281ace331c7240d49b790fd11263f3a718c57f353e53dc47d847728524284c5b85911b7e3b4c76e90cb1eb21b6c95e872d22be396410a9237219264b2c6ccc1731b167ee0ad815d071e1f4c23b819327d63e8476d821528fa3b3c98f94ab33f6521a77dc8fd2bee4dc69b89584b0ff23dc8f4956f353e538482d8e831e2223f41c79a390fa611dc8a281952b0a056cc3f887129ee17ac2fb823d219264b477d88951f9d3bee8f488f71df638cc71c87d311224dba77dd145032a23f4788815b047a43247f19a9f23d2416c47d83f511ee3bec0ca868b0d323c443e988a11c624f0ca75866923923eac7f29945112263eca3e4efb98c62e3cd4f8b1111ee47a4ab78a75330e) (ReplayFast.packedGroup 6 0xe64a1491bd006a36fc1cc88a1322654e4b3193410eae540c77492f89b7f3b4cb0d95eca7db23dc47e987f0b160e648dc867b27d94fc671c8e3327e13a9e47e968111f63a340ae9a9f29ea2e3c8c988f723d255bc53a998716223c9cc3f8239295e2bf494097b72fae0eacc6398a919ca33e49f7858b24ba45144508c6332d2328c79c926905f258347f790c927d6305ca7e8ea72cd649949e9960716c6410c7799623333636fc8c9998716223c9c94097b72fae23dc7f78c172086318cccd8ef319ca33e423b8f1103de5f549918dd50e4617a4bfa8e33216a682c63c94b8afeb234c4688ed311624bb26dfd92d21423e448e28dbf16965fd45448c79253e5054bfd91751eee510a753d14511fa61fc11c968111f60eacc638f3905f24324746815d27d6583476b93ef315223dc9348fef353e53d467c858b24ba47a43e988a1171e3a9c43b8871336261c4a7a88f711423c440f797d5037a56d474286c3264a215c759908f222e51f47d59697229561c6c968b4b30e24184a6995871ce219947d5506191ee55bc53a88fd047252bcd4f8b6332de318cc548f3924d23fbc60b9193330e2c447938afd25025edcbeb99a5333622843e98ed7336265a4a7e8ce51946418471c8e3331023acc85a94b510ca5e74d0587b333ae5de4afa96e328c94186c548f3924d23fbc60b9a9f232655bc53a998716223c9c47e8239295e2bf494097b72fae6694ccd8b631dae65a4a7e8ce519464182753cb8f353e464c47b91e92ade29d4cc38b111e4e23f4c3f82392d0223eca578afd25025edcbeb996927de62a49348fef182e53f4746815d2c1a3b5c8a282f927d60eacc6390c929ea339467c858b24ba1f4c23b88a118c6328c7539639325a2d2cc3899a516c6666c8305443a8866142976d6230fa611dc797919d2a1e3f943d591cb1e6224243b8920c9bab162c3e9847711ee22847539638ad2f1584a874e85a8523b4c7428f36b363550ccd8934128fa3b3ca5596eb290d418663c91752eaa4184af69571327d58e6bea94292c713a9e36191032a863a9c39b4e8d91fa61fc11c83ab318e52bcc5493ef0b16451447b88a12d76454493482f9261e527c86490792c3e37c49c38e8cad034fbc92e97fd11ed41fe47e838f047257dc83f83072f794fbe47e987f047247a447b88f9071e62a447d905127de5a04b768ed709461e9cb4b93412f7a375417691c2ad0323dc8f4987f11f262a447d905127de23f492e9681071e1f4c11c87ef25da59d4d38947d04de5ef4a558215263a53c401a8ed7290e3edab40c8bb2d01497647e91e930fe23dc8a2925d347208e447d9091075623e417b94af07ea162c0ca9a9f08ee228444a8dff11f2162c45088fb11fa0bdc72587d3112a4c3c1d58239277252bc1fa90350e4e5b14c48867b0d0222449f64dff9bfe6244a46867b0d0222449f6548d91f2162c47d8e4b261e23f41d582392772631ca579429312262dcc968f05219140d67888477200a58e47799429206a5232d1cc8f723d261fc92e88f920a24c0471e961b1d9d497647e8239071e62a417596a911f642b413e826f20a24fbc0ae90ef22be5b4c9a08ed71c7a4972c3fd86d11ee47a4b0d987ea8973eeca25919eb0ff61fc47c8ce5347230ac8a29a9f232623dc4508c63171e65a46518b112fc21bd437e86ff2dda305c974930320a223ec6e78afd1ee26464d1591af2fae6a5494e96b125465f84b7686fd270e61fc47c858b0dfe4efc77991e90fa611dc8a288f7114206547c38f090952522cb1593cd1c8619bc78a4f0991fa23dc8f49a9f08ee61fcbf0870111f21bfc97496ed20a223ec17b8f090dfa4e1c2c593bf1f0e45140ca9969171e68e45888dcf15fa3dc4c8c9a2b2fae4a7463186f5182e46bcd4a8cf91de64c0c6728c2b1142328cbf194291da63b74d4288fb05ee1c0447c8f1103d207c4c4a96391f4606f40e29161237e3c748de91e106ae0d4401a955d2ad2370ad42cdbf253e31e48ba9a8520c24ed4a0b906ea5471e9c95190432502580c53a52a3a82e45d495195d125a61e2490852d3a0a233e447d8b631856318c47b88fd2fc65eb4c1995f520424a1cae492d32dca2d2cb0190daa42312a490853cda4021ea49e6506faba257d4bd692ad20dd3c2647c858b11421b0c88198812a86637475399e0b12b1c04c4a9029261e50a478457e1b0fe339447c9a3916c630ac8a29a9f232647a447b88a118c623f45c7996919462c44ab78a75330e68acbeb929d2fc2416c71a8e2f1c6e4c6485a9571182e5f548048f1f23d1402647d8cf926e22bf48d792812d1e6a54adf9a0b2bb65744c1995f520424a1cae490092f315f563e9847711ee228478881ef2fa9416ebf09969171e68e4d4f8b1111ee47a4ab78a75330e68acbeb929d30fe23e46728b63185645148c98c6311fa328c82d88fb19f247ec7b0937115fa4a04821983133a64c1c85987eb27a6305cbf194172f5a45d495198332ba257d481092872b924a7c969978333cd60c6beb9830b3cf56fcbc8537191fa05349b894aea63723e4a48931a9ec36a7c8f48b1119462e3cd1c987f11ee55bc53a998732d268acbeb929d2fc2416c67c91fb08ee3c44a5e8877228a07bc5449323129a23e42c58ce50fa630ac8c988a118c623f47b090b324ca1facb0393d3182e3bcc2f499e72c462344bf198471da6))) (q (ReplayFast.packedGroup 6 0x3c44a7c919f24da512487d53c591fa63443e99a9f08ee1c04980814d03b647a4169956f1b6e0bec8a8932f28663a8c8b092eb11420e5c01993c532363d74a2091f111e63744788958d1e965934aa0817520ba467431b963cb1e363c4a5791d32d4e23ecc3191612ee6234cbdc92f50126025cb10809911e62344839814d03b65944a97990f268246acaa38f112f2941cea738dd3266e1ee4839530191fa076c0a691e905a66344380956f1b6e3b6411e823f0fa66a7c23b92eb006623ec98098eb28fa1b3cbb980932e9e23cc7dd93eb21c246ac788944aae9f23ec43987e10d2622f4ba79a22aee723f4744991b32e223cac68d86d23d20b4c01981db11da024c9e28e89353e4bac45088fd029a0e5cb5c991b11e665c447d94af047e6344a348f1111fa5dccaff8f15283617342e88f891e6e583431b863922a21f2cbed93bab1a36344a7357dba2c264ba975c8a123d26a7c47c92eb2fb661b4b5557dbb0da23e447e814d0066076c16998af25ea1c04bed88f9315e23f4cef821d029a0e5c01981db05a61c04ab795ad1b6e0bbc08990d722a25a647fb81751c1e3a4470591f31bc6184c6d58de92b3206343dc818f2e0e4adc147875105224454c608e16afb755bcb858db6a5d761b447c88ed25d647a416981db0066024c9e288fd2fb60874450814d315e646c47999591f3a454438097012b26506cca18f432e0d5aae47e96ab235223ca97ad2f529861bd43a095acad3323e410e839700d20accb4c8fa0a3d323f447b91e930fe23bc0198397029a539c898986d295659bc85694bb3546374c479991b2c4243246f6916320e65ef2a55d4ab1f2647a43e99a9f08ee23dcc3f913130da632c67288d311a223f447783970066539c936814d03b62bfc4508c63171e328c58897fd11f633e46e7956f32ca29d4a6492812d3a374c6e894d122a22d2c94791ab2c4256648b093f72a0a3c443dc97592fae600ca878c171ed2670ccd295bcad3b61fc47b88ef30da5ff447d88fd295e08f47c99131072e00cca7381db2192646cc6857fd9f2623dcbfe91309f7721cc380823d1f764fac8d58f112d3a467ac65c8fd11de0e5c01994e7029a076cb858309319665acc8d54ab9f2647a43e99a9f08ee61b489888fd30fe23bc1cb803329ce05340ed8aff11ee318c5c78ca316221fac3f087e9305a63c447d8cf928fa1c049979433328a55bccb294ab1d461ee453a94c9182e4a04bef88fd11de05340ed97c5072e00ccb85919932d64982befcce51b6e3744a688b4b251e46ac9fb95052fae5e1c7888b63233e4e14a0897df2b7b31e4ade4db7847a00cc7d08db72a393e4e8f487d308ee61b489888fd30fe23bc1cb803329ce49b40a681db11ee22847c998631122225404980972c4238648a8927f0e0208f48b093a32e165fe4bac95ad0e564d04788919f0db648c4af3885f25ee4d9ab37c8fd081659ba898c8fd30fe23bc0a683970066076c47b88a111f25c2c898986d32d6646c479995923a64544b80821b0492368c8ee596b91fa025c04c996aa26323f41759130b0ff61b4c3f50f99a12342c87c957706ae55a47875983832a23f411c9a9f1dc2579c79a934122c2660c8af91cf06060c141e98f8129e243249d9566f91fa0534c31966eaaa7498c810518782b66a7c11c98591e6a0bac3f09051230e50a47698f111eca4514a7890c91dae46b4c9696192cfa20144058ecf2aa63a74a8f5145871e08e410a90ef04ca457ac3fd87f228a47a447b88a111fa11dc92e93ef0b165a04392871f20fe3e441cc908111ee4fbcb4086ff23d2586c9745081a102225c98787af0f4e588c7469a9f08ee414441096ed200a3cb4c3384a324b214cca1495df241e172c8944e8d91f63a34a7a83712c725e2c47e815d29ea50a4a4698b72d353e4647b987f24ba4fbcb40907f0dfa1bfc392858b23d26a7c23b88fd04724514450986f112e234446987af0f4e3e44bfe88f69f2323ec1d594af1d1a3ce4c6394f502ba0be4a13960d21924fac76b96ed277e4c0c7c888f70d86495c75d4f91ac724284b1187d32c7250a476990fd325a3e44cfc9044b0df49a43f08f3911f541fe37a88fd04720e3cc54907f11f6057482896ed1dae463ca78986f042a5ef2b40d3ef0b1649748f487d311fa61fc11c914511ee2284b4088fb31520eaca5798c71d1a53d4753839906e24fc47f79081261e4ca4a4f934132261c9cb62987f11fa47a48a2925d27de5a0411c88fb295e0eacc638e8d1d4e0e641b894f527e262a447b8fef0b164204450930f293e4ca49a099130e4621c443b87d3285262448de867b0d0259e4438887711ee3eac76193ecacf31ec427e84fb26066a3c7698ec31caa59e4484591382ba6a7ca7a858b0fa611dc47b88a12c72644cd008e2f30ce5c4c93296071de6588c78293eb21416806a148ed3316e46f472c87370db6680444b57138fa608e4a3e8ecf2956521ca6b80352e26699ca8153f191f633e447b91e90b161f4c3f587e928fa1ec446888d3111e1ecc9f8998727da50a481784a90cda4e6acc3c8f723d21f4ca3e87b10f66234c4688b8f353e464cab78a75330e2c447938afd25025edcbeb996930fe62a498d8c1729fa33942c584771142318c47e8ca3284e67546df8e351c5e645cab890b516c6410cadf999b336a48e26dfc477284e1ecc3e9947d2956) (q (ReplayFast.packedGroup 6 0x6a7c46988d130da23f411e823f16222bf47b89193321647a45c788f316c668ac9f59351310a41e4beb96572b0a65fc54481df03e263dc38088fd353e3c7c47d970d1dae386c8b0915105ee6a7c23b87d311fa08fc11e93eb0e023c7c47d970d1dae386c8b09151233a31e467c8c2b260e2d2c5888a89308a65a494e8ca31c7e1c04d4f8f1f19f223ec588984523262d2c82b858b113e1f4c23b8c2b11fa328c17298e122a24584a19932f1ff23a8cbf996e31f8e5ecc93b8c79276a57d493190212b923204cc28e0d18ca55bc6f88a75270e5d14c5e95ce9c7f339495a8c652ade45d4a0a93f91e633f1cac4519d9a12670caa68321064646743068f311c7d386e2c584771ff24e1cb1694bcae1b1c0478f88fb0fa611dc47e823f1f42583476c915122c23fe4a3e970d1c364f3ab41d68327f2674cac45075847a53c4034815b047e0b4c83a99971f06565cb0588f332961e2c7f287cb2bd536ce6d988fab15f61b447e814d072e47a4c57889f2c2a08e485694bb2d5652bc47d977311fa05341cb8239213e025c11c814d072e00cc0ed82d304de0a04c41957d04c255ec9a08dd32e3a5502b0ad8af113e585463288fd029a0e5c01981db23d20b4c5c7996919466a7c5888c2b1eba024c04b9621013223b454484770fa6659c97a94af1b9e583411e8fa122a245841d183a928664cbc75186db2e7223cc5b19a2b2f964dc4c75812927d65f5c6728f1103d233e49048b4b253a4f3c734970d233e4e147f28f69324a5044b47930733a661dc93688f302524c8444a92f707ea217c8e596412a9e38449a093a7120d61debaf96e320ae611457f90050b9a61da97acf5d012623b43e99a9f08ee0264b108097315e23f40a683970066076c8f488fb0fc2234c97a88fb1eba024c4769621315e23f40a699712e9e618c70c52f591e663ac8e9986325ea3c443459585321e3f0c37a88d131614bd6169803310e6024c47692f511a61f843e984772c42227c0a681db2a1e39a499b87d3257e4c5299bd3372a5e374c9a095412a86593cbdf526fae3a1ae4385889f0b1649bcb67971d11a2590498994290e2a5efcc8e573991da1a4c8cf8593200a5ce430058eb91da11dc380823d31d64fac36791ab1f763c44a2590e09ebb62bc44f88fd029a0e5c01981db23d20b4cd4f8f5d28825dcc78888fb295e373cc8d84770fa646cc6db958d1f0a375c6e891512a824584a159a3b2255646ecb48b8f11fa646cd4f8b11029a62bcbb988fb16963c1cc7997d7253a373c479917919f251047888b611eba3a24615889f2c2a31941cb803303b647a41698ca311da2a2ca42996328d2659c9c2968f260e674ccac8ce51b723744aa081750b16184c7e692e30cfe5dc4bf287e9264a4434288851711a2234c23797d9241d36e65c791e92c2a62bc74488fd323605347ae94411e225dcc47d8cf9295e23b4545995919ca3194d4f8b1116963c1cc7997d711e645e45b09967270a5a3cce98c2b260e227c169803328d2076ccb19969253a328c7d08db700d236e406480e32fa651c4672917916966a7ccb393852d1e65a494e8c6505a6328c588824b246a574c2c592e30fd24602ae9caff308a31e495a5471982e505cb5b88bf28e146cebb5851d0a3246ccbb895d29f9b659c9c2968f11fa29d47e697612fa65a82cacc8f3113e0b4c47e814d0066076ccb194af072e0874cef995922a25c2c0348db90192363491a570b9f425c2c08981752e0e23f444f88f332b26a62b83d7071b5e432c18f83e730c247d4d0e80c89b1b0f9cc3058af91fa05341cb803323d20b4c47c98af047242b4a5d96ab1b1a530c176951d04da3ee4abd58af91f223f40a683970066076c8f482d3353e62bcb5c84770fa64bd4380823f047a56b43958ea3266a024c04b962132d65c2c08981752b4208fc23b9a371f7623caad0c8fb2b4223cc349925aa66b6a7cb5c847711f262bc3e991e905a600cc97a87010e5656b475188fd33be08740a6839703b6646ca208f11266a23ec17290af22a20ea471d803303b60b4ccb1958d21d255ccbb54e3b9c7623e41cb80331b6e47c4acf91e69c7713b471d976aa66b23cc45e859f266a68dc82e91daad7323e4d4f98af11fa05341cb803303b623b404996b932363c44479922332d22e3c47e814d353e2c4454598ed11da659cc8a97d7253a024cc8d88f322f22d84b5c8f111d1247a40ed88f9315e30ac10e8ce72c2a31941cb8ca316964e14b47930733a66344172902d215e45447ea95f911fa23e41729a98abf3305ca0b96b719f23eb483691e72bf23b5cbdc88271032605cd1a5223a95e474c47d9269117a167c911846f2ab640148705a9991e622fcc2595a53531634647993f311f55856b0a98d125d659bcd5188f311fa05341cb8239213e228401981db23d20b4c85694bb235252bcc8d83b111f6024c04b9621013223b446988d12e8e05341cb8239213e00cc3dc86c52ca2539c936962f0e0a3bf2ba3d8832a5e4cdcc87828526820abc6e991ab2e8e57c4aa081751e22529c3e793292a8e4f0477588611d8e3eac9bb58d1b0da63443e9847725d6228447e814d072e00cc8f482d331e263443e99a9f08ee4bac45088fd029a076c8f482d30e0208fc11e956f1b6e4c0417d915122c24cbca198ea3278a024cb1095990ebe53e43498f4b233d53e6479937127d6) (ReplayFast.packedGroup 6 0x597c8855237a04e1b6c36691e3068e6354b47989b280250a479b92372d263bcc01a8c17248e66641fc8c652b3e55bc8f757a7a9662a24c7b8b4b18564c1cd4f8b11151261143808f1f11f623e48168ce719f265a494e8c7919464ad4632956f22ea3e24a0a93f9048e5ecc764967b187e5e9a714c8bf1c521a4c82a91a30b323cdc3078e7eabdf23bca7a88fd29e201a476b82d32cd6468e34987d308ee508c2628ecf28fa521c8d195eea29b49b42c2914d1fee0d24a6d981331fe485c9c698d4b1ff30ac651968f260e4fe4b3d95f5276a3f1ccd596e3282e63fc60b54018976500485097f721ba1e6c903589bac46221c92393491de6626aa80d4f5037a587c47988ef0e4251dc9ec877528523f9479b8f211f2a43f414982912a0206dc1fc93d49f6b339c615926d0b0a482c7da82a5265b305c99654a38e026a7c8f488fd047a595ca7888f31e3e33e447d9969171e2c44c578afd1ee223bc8c9990b34565f5c94e8c79047e4fac8d78b6300d23b5c1bb837902b653d43e988d311a261b461582d31946227c2c594a31e221a2c8d6992d16965a3444a88912d3e0a7479199971c5a413ca458ce51e524ecc7f28a89182e319494f94950eea3f4cc2298f733a64ff4cd186db2852505cb9e8c812ba2478cb0c92372bea4ab46fe88610a2e5bbcbe1985d14ea3ab482f568db0da23cca518f11169662bc47788fd047e08f49f5992d235a6a7c345858b113e1c048f4965729e23c7c67c88fb18f20ddc1bc815b29ea1f4c23b88d311a22e3c850948b278e5a349e380690fa611dc4ae870111de0b4c10e8ddf29161a2c78887011e3e23ec11f823d11e64fac3e9895d11de21c42fb85eb2ac2586491b8f2110161ff401a851725ce225caeb947d2c4622c46d699451f564d1c8ad9027024a1b6c6e591e3061a663a6efd5ad0e5654e475194a928523d6ab46cce52d1a23bc2c59969353e2c4457e8f712326642cd1597d7253a2d8c46988d130da30ac65188710bd6617491b96930a2e305c53a96b1250265bc821941727f23c94ae893b52bea675c81094111bbe5724bf18fb0ad1b56b439595391d4650a4b468ed2a94762bc477858b113e1c04d4f91e911fa08f4b2b94f111e63c7c47d823f27d60ddc1bc815b29ea1f4c23b986d29460fd44488f2328563f943ba8fd30db650a4a1a9246a9476a7cc5788ef0e02595ca7a88fd06f20ddc8f4823d29e223cc2c5889f1e3e01a476b815b0fa611dcc36823f05a650aca5198af11de23f411f823d30da6a7c23b87d32cae056c479889f0b162e3c8f48b1115fa3dc48c9990b235e2d2c38088d111a653d41bc837729e2408c976942b19ca4c8c78f8cf911f665a4d1597d7253a31e49f58b6300d23b5c61582d3194664f4477858b113e65a4d4f8b1115fa3dc48c9990b34565f5c94e88fd047a23cc63c823f27d653d44ae8c2b05a6328cb0f93c7279243ac10c8245182e485c61f96b12d1e505ccd596d92e7a57d4ceb94b51cbe5a32c9ed4b3327a2a24a43984531ee4ba4d479057260e440c45897f328525b8c91b8fc72f6619fcc2f8fbd2db2369c9da87492f325a12a51d0270db61b34a148f371de6491cb119a8f09fa55e4a4394a3316a587ccd650f3897643cc3be568d9cb248daa15d3eb285607bc8505a03897652d2c9ed8b50a365daa811c47726463c7c3e9872b200a52f4a1386db1de612ec811993d248d4bb68f4821d315e23bc2c5889f0e0223f411e965729e223cc78f88fb047e4fac1bb837902b61f4c46988d130da257416992ed03de52cc7e09a0321424f1c9e481b9204e1b6c36691e32d1a53aa976c8fd23d2677c10e9a9f08ee62bc477965729ea4c8c44f8701047a53c44798f1f047e4fac0348ed706ee0de43e988d311a22574169942b25da23bc2c5889f0e026a7c78f88fb11e63b5ca7a87d308ee587ca4593c72792409c3669363285238943f593d3246e6a3c76985172c466402976cfe303e24bb423b88ef2646162c44f87d31c8e1ce43a1874728ee540c45880351f7a5e12723c8ef0b1623eca148f371de63d6c33f9221316a567ca438e4723c14bb681386cd26c650a471287eb27a64994d478ed31de622c49764f5b9e421d44cd653c9837a587c477858b113e6a7ca7a93c92c4622c4b2fd65f0e861d1c8178f20acbf50a4882965f1e6d4f26a7a81bd27914d8e47d86db0da6478ca3e8ecf26c63d6caf7810101f6432a9e4d61f11de162c39094770eea4f647f294291f2a3c8491b9105048e54049e485172679595ed4f96570d2611dcc5788ef30da23f471f88f9346e23ec172915122c240142cc87010fa650cc9978ea3117e13147fc8eff26f259fca3e8e5d3219595e71f986d11fa08f411f9a9f162262bc57e8f7111de464cc8591e9171e23cc5b19a2b27d64d44c4297d72cae561454481f131ee2d2c6159307353e2c44544984532d24a7447e88f933be339c11f87012326328c78f970d11f633e46c8902d31c25a7c63c92b527f23194b3d956f2bea53fc7e393b49ed7164c2c5889f11a62344c368f6b32fe4f1cb169157335938fed4f98af11de38fcd1b88fb2cd61a4c3e9847711a62344c3688fd12ba1c0445f84c5252e3bfca1b937924ce1f4c46988d10fd260b4a3e943333de6432933d9cf05ee4544a19911124cd3bfe23b88fd047a08fcc428eff284651f271fd8af11de))))) (q (q (q (ReplayFast.packedGroup 6 0x4a74476948530da23f411e823f1856328c8878f1327d665c4ce78b4b16c233e43f499a520ae4b8c98396e314ea5ecc764974524ee38347bd95f524c64084d3f8c791901443e3e5989b117e6a7c44f917932d22e3cc5788ef23262c4457e8f7132165324b2b8a8b308a5edcbeb929d11da5214c3688fd047a08fc61591e905a6328c8878b612b4a3a54cae97e32d1e4c1c80a8c2b171e6a7cc5788ef23262c4457e8f7132165324b2b8a8b308a5edcbeb989b22f223f48f4823f047a61b447687cb221e2d84cae968f260e22fc44f8e952b4a5f8ccb4929d290a328cb0f93c727c22d2c60b9057282e5b8ccd5979124ee38347bd95f524c63dac76b8c79190269fc9788cf9282665c2978cc791dae22fc615919320424abc791927b1fca4bc453a4f6b8f966a7cc4d984f11a62344c3688fd047a08fc38098af11de53c4b06958522a23c448b0939d1c6611bc8028f6b286540568428fe329ea53c47888ed700d2405463c8cf924663f9406792f1244148ce7919a8f2af229d49199507182e5ecc764979124ee5082d25da9f16222bf4c2288ef23263dc4c858b4b334a30ac8bc8b6120ae5b8cbd997451c1a22fcad2889f2c3e4f7c9f097e3349550867068f519ea238a66408e28a73b4e749c5510fb53e6214a5994f5221e18d431d8deb9bd65272c4dd969171e6a7cc5788ef23262c4457e8f7132165324b2b8a8b308a5edcbeb929d11da234c468986d11fa08f411f870123d223cc8d793eb310a52cc0ad94f11696665c03a8c790f96626ca108ee3353e2c4465191e9315e23f4b2b88ed32d22e3c477919315fa3dc4c8594c915166114bdb97d7253a63dcc36823f047a23ccc42837906ee4fac0f78b4b02b6665ca78989b2966508447c8ce718f201d48d78b6323c66a7c5888ca323d262bc38088fd12ba595c4769969171e23bc8c98afd1ee2642ca648a8b308a5edcbeb929d31ee61b411f823d11e66214a7a837927d607bcc968b4b02b6665ca788ed71f82626ca59942111f208743e58c7916c6415c03a8c2b260e46bc46988d1204e3d34bf996089e9b23cc4768c2b11de23f45c7902727b21dd4bf994291e9a5b8c26692c52f663b24960869f249e3b2c858926d0b0a482cbf18e6d054a21cca1650b1ad2642c48dc542191e623f411e94f10f9623b403a8ed730da23bc11f93eb03de64b4a7a88d311a21c0444f858b278e58b4afe88fb1f2a606ca1090270d9a1b4c769846f2cfa4f9c2fb93beb13747a447988fd047a595c476986d047e6214a7887cb18f201d476b815b332e2d2cc5788ef27d607bcc96837706f26a7ca7a94b315162e3c5888afd1ee2464cc8591af32d25324c2297b72fae4a7446988d10e02626c7718b8f23d262bcb2b88ed353e2c4457e8a8b308a23f47b888ef2326642c8d798f711e661b411f823d310a53d41bc837702b6665ca7880750e024faca5981ef325a3b5cc4d8ce711f231e45a58b6332d25324bdb97d7253a328c8f18b8f23d262bcb2b88ed353e2c4457e8a8b308a23f47b888ef2326642c8d798f711e661b411f823d310a53d41bc837702b6665ca78806900ea3f0438093eb296607bcc968ed7313623e410e87cb18f22d8c5a5905718565324bdb97d7260e65a494e88d311a225741698ca3204e5fccb7197b31d9258247da93d90efe4374450906d20563784903942d33965142771cee30d9a409ca3b92172c11478e36d86d923c623ec67c8349068e3e5481698d5256a319445091752842536ab04c8f303de2d8cb118887117658246ec88fb19f25084c0994dba9b663faaacc6cd2ab13ed667388f918f22d2c5b1902727b21dfc81588fb19f23e54816981b256a3ed4cf690ecb1371f2c47688f303de234c46888ef353e227c2c593c72bfa23ec7ca981b204e1b6c366989b29d659f4d47581bb0364412a51cf7b190257d4714da7f2aa5595e47e823d0e0262bc47791e905a66a7cb2b94f529e23b5c0348e2911fa08f4b2b837902b61f4c46988d130da08fc4ae8701353e2c44c578afd1ee223bc8c9990b23d22e3ccb488f316c646bcd1593eb2fae31e494e8f1f11f633e4a5188f92d3e5e9c788992d169645345a59a9f0d1623f40ad91e90e0208f478f88fb30da08fc47c969f043a33e4cb4929d18f24fac1bb837929ea1f4c46988d112ba62bc1698b8f1c026a7c3458f111e3e47a447e94f100d2056ca7a87d308ee234c468986d315e23bc1698eb90db63a8c39094012c46221c9239349300d5006a00942923723c843028ebd0e9645547ad4eb98d1611dc3958eb90bd63c843a5934722aa3fec8858ec52129380662095ad204e21c42f586db0d9a617479091e331fe3804c6a57a791fa595c0ad91e911e61c04d4f823d29e23c7c47d986d047e528c47c969f171e2c44c578afd1ee223bc8c9990b34565f5c9f58b632f4e23f4b2b815b23d223cc3809a9f1e3e23ecc36823f294623e4b4f8cf932d22e3c58898af15fa3dc44779193321668acbeb929d18f246bc5b183790fa6234c468895d16964534b2b81bd2c3e2e3c8f498af0e0223f44ae837906ee08f4a789a9f16222bf47b888ef2326642c8d7823f11e64faca51815b1e3e23ecc3688f92d3e234446994f5204640b4cef821d19ce33e4cb49a2b2fae4a7463c80690fa630ac1698ca3246e06f4b0f9a9f29ea234c46888ef2a02588c44388b12692) (ReplayFast.packedGroup 6 0x2d8c47994c916964fdcbeb95051856328c4768a89308a63dc82b930725661bd437e86ff182e505c79296d92bfe3f640ec81df2c3e0b4c47e81bd03e252b41c7839921a633947fe93b5006a145cafa91ef33ae34246858e1f2aed57feac294f52c365054aff80b922363194a8b94b519ca4ad2959cc2b171e6a7c58898af15fa3dc44779193321653245a593f72fae2a24c7b930711da227cafe8cf92c3e162cb16948b23d261b45b188f32a0a4acc6159a9f16222bf47b888ef2326642ca648b4b27ee5f5c54498f7260e227cafe8cf911f6522c5b188f32a0a07640ef961f0b161f2c47e8ca31e2206f40f894ad1c360e3c1cc8ffd11a2234c28b94151d914aceac294f525661464bb552b3a82a3f1c959539998566a7c5888afd1ee223bc8c9990b29922d2c9fb97d7113e522c2c5961f11fa0e647fe851714ea4a04cd29307071e3394afe8cf92c5a2d8c47995050f96328c47694152f66546437e93990b764e1ca3e84a3328e319494f975ea733339447e83992c5a23bc9a691b927323104a1494b52d6e4c3c9248c64aa3323b447e838f19ca0e6444f95fd19f223bc2c5962d0f96328c46888d32a3216ec992938728fa128c8678c6533865d7a992c39911de162c44f87e90da64c949a2902733d647b2a8cc8ef269a46e47789a04abb76a7c5888afd1ee223bc8c9990b29922d2c9fb97d718565a4c37a8c172d621bfc37e9485113e57f467c948b1fb2587c2c5962d16c654146518a75250265bccd294172db2576c5a58b63353e29d4cb78afd16224a04479961f11de0b4c47e8ca32dc65464b639783276a55ac94f95f533ae3394a8b98ab006a5fbc30794deabb7586caed8a8b18ca555c8ba8f7b21055a4ea42961f11de162cb16889f278e522c5b19a9f16222bf47b89193321653245a593f72fae1f2c61590e314ea4a04cb79693334a674c9838c651f8e1d7c3ad96e330225cc45bb90e51516234446985310a72606c33384772646502ab49c89f2bfa33e45b188f316222bf47b888ef2326642ca6493f72fae54142c587cb1856328c940996f334a4c1c8b88a8b2e065eccb6c95db18ca45d43af93b52bea498c81095c919023834ba28ead324a5a4cca185ed1fb5438e28c850b0f6145c66159307113e57f467c88fd19464acc46888d32dc654645bb978327f24ed4c0d929f2bea56b4ceb917119c9586e6159417113e57f467c88ef0b1658b4aed8c6522ea586c92493b5260657d4bf1926321c64082959c4770f9630ac4778ca32f665b64aed8c652eaa45d43af93b52e6257d4a3e926320421fac9e995c92fc63f6c6408c172f223832aedd5db25663dec6408e391c6657d484e926326ad4676a8b8ce4a567576c7bd8c812bea498c81095c9191a323c3cd92b3182e5cca764cc2b2f663b24476847719ca23f4934919d2652426cbaf4e1b91da11dc44f87cb11fa41f4814932f2866386cd4186cd1cc6467a887d10f313645e4cb48b8f353e62bc477919316222bf47b8990b2992595c54598452f6e5f5c94e88fd047a08fc61591e9194622fca2f8f1327d62d2c5b099a520ae4c1cb7197b31d9249dc85d94f11dae3ee444b949718f26a2285dcb8f23d261b4b2b9a9f162262bc57e8a8b308a23bc8c98f7132165324bdb97d73136443ca2f88fd047e08f45a599a522f24fac5b090572dc642ec61597b3260e65a494e8ec924ee23f411f823d27d62d845a58f13117e328c7d08ed71f72225ca4b8c7935113e860df8ce71946574445f88fd047e08f49f595a51e2623e44ae8c2b1f4237d46e891511fee454c8b08fad27be650cbf18c172f2238347bd95f52cf64a1c47d940f2b7142ee61597b3260e65a494e8ec924ee22fcad28f1311f2677c47688d311a2328c85d8fed309607acbf192c31dae3ee4c05889722a2525c8b088fb19f2650cd20967b182e57d4bc88e0d30654b0e45f88fd047e08f49f595a530965f8c7898ce711f225743808c2b1f4237d46e891511fee45847d69943182e5e447068f7b2bea59ec961940f11f5630647c98c124d64e5aa2fd89b11fa47a488788f9353e2c44c578afd2cae2a2cc2288ed11a62344c36945f313622fc88788f9353e2c44c578afd2cae2a2cc2288ed11a62344c36870111de47a447e961f16963adcd4f8b11315e2bf4b2b8a8b308a23bc8c98f7132162e3c5a599a52c3e1f2cc4d88bf221e339c47c996929925edcbeb929d11da61b447e823d047e1c048f48ca3310a53d41bc94f120ea3b5c63c9559287218d4320902531f65fdcb418e73112e442c78a857f22753adead28eb72e56222c175907522164f7c8a89161273a11bc8ab93e6a8bf52cc842907516963ade8f49a9f315e23bc8c98b1115fa3dc4c858b8f334a30ac8bc8b6120ae5b8cbd994c92f6e5f5c9839969253a3b2493b88bf2b4a1f2c3808ca318f2556475b8689132e6a2436c887323aa517ccab8fc31d7e409a75bd84b2fc63b4cb9e846f2bea69446d94ebf9d7e3adad44cce711f223ec67c902d256a6a24b3d52c3917e5694adc939d33ae533c67c543998f222fc67388f928723734b4188971d2a50a479b85990c76191478a98fb22765fdab41c8fb205a33e447e88a120da3194b41513b9d9e44ec3ad957925861fd274ac4bd1ce65fda887d89b22f265a45c79a9f315e23bc8c98b1115fa3dc4c8594c92cae2a2cc2297b72fae)) (q (ReplayFast.packedGroup 6 0x2c4457e8f7111de464cc859a2b2fae2a24c7b9307308a23b4cb4929d16c623cc2c58ca31696594c82b91710dea1bf437f8c17282e3c9493b961b282a127c28b85110a164efca6f85e52a1d45c65b19a9f11de464c5888afd151261145a590570b16227c88596532c5a30ac7b8990b34565f5cc7b930711da65a494e88f30f9645c487194151f8d3f2647992b330da41e2879c8ed08ee1f2c8798fc924014acec5788ef0b16227c3e5910f23d22e3cd4f961f03be0764959966b291651849e3962d2c26197c9719481290a47bca7a8deb1b9a23f40ae815b1f0653d4c2782f72c2623bcb3587cb0d2652f4b768ed729e23c3497e54bd88ee23bc2c5889f11fa2254a5e91612f5e62426e6ca8b18f2373467c93e114ea568cb7690e2a7c3328cd4f8b1115fa3dc44779193321653245a593f72fae30acb0f93e1182e5ac42c5962d113e5184bf1917916c24e14b4794173356541493b984520ae5b8cbc88e0d1ef657d49319a4b34fe49ea8f7c8fd309e0bdc7ec88bf2c3e23bc16994ad20fa61a41c583a91ffa00d428b91ef01ce61848a08e4507ba3f7c3bf97f70d9a1b4c261938731115206477966b11da508cc1f52e3913e4f1c32b961f11de162cb1694612fc6522cb099a9f2cd645e45888afd1ee2464cc8594c916964fdcbeb950503b2077c3e58c2b194665c4ce78cf911a2234c93487e925c629d494099a5260e60fca42948129ea37ac5b093e132de305cb7194171f8e5e4493b8e0d1ef657d4931902134fe634cd258c6515165f24a2d8f96a9035f8cc278c2b11de23f465195f720fa61a48148ce507523ff4ca1954d2902305ca0b99ab2d6e3194a8a875f2c7d4ace47e88f3256669dc6158b8f353e2c44c578afd1ee223bc8c9990b29922d2c9fb97d7204e23f495991e911e6102c82593a102ba07bc7d990b929e2431c76d87cb221e62bc78f86f50dfe656c47e815d1f06084c90986db11e6065420599bf1db653d444f948b2c3e23bc2c5962d278e07640ef82d307ea5a7cb2491c51fb223bc2c5889f11fa128c260939f23fa1df444982c5272e62428e2d3bf25d23bccc4891c506de36a2cadc8fb2a4a501a813ca8b31ee4c1c5b1984520ae23f495991e911e6102c82593a102ba07bc7d98f83217253c410990c724261b6c0ca99bf1db653d4a42889f2916587c2c5962d278e54140ef87cb221e0b4c65183f52d3e59246728c79204e1bd437f8c17282e3c9493b95d132b65c243ad9219277d656e632995b19f24f8c8d0595bb2b629d405c85173339409e36d8fd911e623f48719027269a470cc30832f2a5666bad3bc8fb117669da93dd27b255d37aea7a86350c7637aac1fd83f11d9412eb0f98af11de162cb16889f291623cc959819516c62e3cd4f8b1115fa3dc48c9990b29922d2c9fb97d7221e30ac8f488fd11da2a24c2298f720ae4c1c82594f5037a3c7c37a86fd0dfe305cc06941707ea494c24f8511277e43f4c5d52539e4a6a7c47e98af11de587c2c5962d23d223b478f86fd301a2a245b188f316962bf45c78b1114ea50548f498af1e3e1bfc37e88ef24a65d6467c525391fa47a4479889f291631e46158b8f353e2c44c578afd1ee223bc8c9990b29922d2c9fb97d731ee4c1ca8297b324ee328c0ad815d08165a7c67295d1032a3e0cd3c83f505ee3c7c37a8c170dfe1bf40de94f52c3e162cb168b6303be413c9df92e921fa62441d183a924a6656c63288912f9d603647687cb11f654943f088bb0db2234ca09947d11a26034aa55759a0a2501a827cc791fb21f2cd4f98af11de464c57e91e905a623f46518b111dae128c26094f118ca084cb24921332b647f436d97c30f2a1df278fc1bd11fa056c0ae9a9f29ea11dcb0f88ef0b1658b444f93c711e6065420587cb1e3e225447d82f707ea5a7c827989122c250cca5e97592a7252a42f29544a09723b423b88ef0b1658b447e840b113e412c70d86fd0dfe69842dd938728fa5462d30c8ed08ee23f420587cb34c223f417b95f71de16986d3088fa9c3723b447e8f1f11f60bdc70d5519898256a2778c8ef11fa0bdca56986920524d348dc8ef10e594ace5b188f3171e6a7c58898af15fa3dc44779193321653245a593f72fae587c2c5889f221e30ac8f482d311fa4acc0e081bf291657f47ec88fb295a0e3c1cc8ffd006a145c8f78a75250265bccd293072a32674c7e38c65282a5b8cb84876101c65fbc994845325d154665a59a9f11de464c5888afd1ee2642c44f948b0b16587c47e81bf038257f447d94ad07323ff428b8a75250266941c78ce519f258b4479819116c653249fb97d72a0a328c63c951901c2576c94f85bd0b764ad46329709298954666159a9f16222bf47b888ef2326642ca648b4b27ee5f5c44f948b0b16587c47e83991ffa145c53a9281334a4c1c5b188f32a0a23b4a0a84772a321bfc9cc52b3b53e23f4c578b1115fa3dc4477919332162d8c4798b8f29922d2c9fb97d7113e443c61591e918f261b4a4592b303de5614a7a815b2d261bd437e86ff182e5ac4cbe961f11de162cb1687cb0172446c24f85170a22146446888d325d26a3c98193bf29be542482688b11da618342f4902f20063a94906597d94ea576c940996f32fa3c92959c89f171e47a4c57910f353e23f45888afd1ee223bc8c9990b2bfa33e447d961f0b1658b4a458c7930da) (q (ReplayFast.packedGroup 6 0x50dc1288de719f223b454592352a9a6904a428c791ec53836895977127361a0433d8a7532de5b8cbc88e0d1ef657d49fa846f325e694467c96ef347e3a1cc1f9387290a07aca4c954d151660bc96a913334fe4a0a9fad22727e945c6959910f315e23bc8f482d311fa2e3cd4f9171117e59acb0999cf0fd260fcc8a94f52ca619fc53a92dd301e5f4cbd29a9f322a53d48b898af11de59acce787e9307e227cb0988bf2566162c88791e905a623f474a922728523cec01a8fc928d24e6c76986350c7611bc30457a596c25694a4a97a5117e5694477966b1f92489c79d57a5b53e23bcb3595911856464c5888afd1ee2642ca6492812f6e5f5c8bc97a52d1e4c1ccb4929d339e234c468997119f2227cb09858b0f9623f45a5939b1e9665bc90e96e32f663f1c93b88fd194600d463c92272e7a4e2cafa845d233a675ab29d91529ea45c4c5799cf11a6234445f92b323d20b4c6f595a511de162c44f965322163f2432e902eab235bb43d79590a43b23bc2c58e571e764edc366921ca44f22fc3e586cd2ab267dcb764f3ba4d223bc2c59429237a63743fb97aaa05f3ff4a6f87f70ff6183c81794291e761b343c692269bd76a7cc5788ef0b16227c3e58deb22156456d4f9171315e23bcb3599cf0fd260fc93488d311a265c467c889f2c26613c45f91792566443c6158b1115fa3dc48c9990b299247a416988fd171e65a4651991520f2548ca568fed2bee41f4c3490292fae2d84ad29943072a07ac0fb8ce5253a5f8c60b9a412d6257f433f867b14ea553494097a52d1e505ccd5927733ae57d4c1997c72f225b8c5a59056abfb23bc2c58ffd1f9244aa8b8d2b3315e23bc2c5889f221e30acd4f8b1115fa3dc48c9990b23d20b4c47e8b8f32d2328c4798b6334565f5c94e9171290a07bc5a58fe3032657f447d8cf92c5a19fc340867b14ea4b74c07928132de669498394a3128e53d40ae94f12c1a31e476d8e35353e23bc8c98b1115fa3dc4c85867f14ea4a04cd282d3301e4b74be9996f0cf61a0444f95fd19f223eca42858b185623f46518fd90c423f249108b791cae0394b7197b31f8e49dcba28a8b2eaa1bd460b88d330be4ed4afa926333ae408467295c933be0e3c64091d11c1a0ea4cfa9790aeab30ac3108b792dc65ecc7ec867b0d0219fc44f95fd19f2328c469985f276a57d493190212b9232049888c65094612a4baa57459ee2642c94099a518565eccba2909d1c1a52547a84e35a73638d437a86ff182e505c79292771d5a5f4c44f95fd19f223ec3e588fd08ee546cd4793bf11a6588c4588ef32efe5cf4afa99d719ca0e3c86596d729ee3d649a397b09d5b2a2c75695569c6b23f444f95fd18f26a7c4a38c2b11de464c5888afd1ee2642c94099a5260e5f4ccb78cf932d24a746518e3511fa227cafe88fb18f2064c0ae960d18564c1cbe98cf932d24a743e58ca308ee546c4698f3108ee064c44f95fd11f60574b0694f129ea251c3e5838f219667eca7b8e2524ca5914d478ef32c463d62798cce5256a31948ba8f3111f62ddcbf8981b033e0684a198dfa9e634fe4b718f309c6b2a2cc0897b31f8e49dc4698e35292a5cf4afa926333ae4084672838f29ee43daa51c8f3256661b483c5557aaae528a87bd0f71c1a476287bc8ef23262bf45888ead2e8a6494ca1562d913e4acc47e88f322e207bc7f195fd11f6064cc5788ef0b161f2c88791e905a658b4b2990f7128e53d40ae94f12c1a3b6c1098fc91ffa537cc4988650bce50a423a93bf0d9a39843be878d202543de95988f330da41e27e4cfd90a2e62d2c49c8ef0b163ff4a6f950931ba624a8b8d8af11de45c4340867f11fa47a4479889f2bfa3f2463c9a9f29ea251c67c8c2b171e2c4457e8f712326642cd1597d7151263dc98388ed32d24a748d78b632566162c6518b4b282a5ecc7e3927721ee1bd437f8c1727a61bd460b88ef0cfe2c4457e941514ea19ec340889f2bfa33e454498450b16464c1698fd90c4262d49108b791cae4274d0384a318ca4ff47bd8c812bea5cccaa953d3aa364e6cb769a8f25d24f4c46988b124e25cf4bc895f51c1a38a287bd1e9353e62bc5c78a8931ee30ac47791710cfe23cc5888b6315fa2d2ca0a97b31ee2464cc859a2b2fae4c1ccb4929d1f8e49dcc22905714ea19ec34088fd113e57f47e48c7902ba53d44a38cf911da4acc2c5910f05a6328c46990f718565ecc477919316222bf4c2290570d0219fc44f95fd19f2162c7ec8621316a2de4a438e5730be4ed4afa926320425af4ae488b119026a3c98884a318c943dea8d939b1c6a43dc78891ad27d63b6c981803524064a7ca4a973d2bea675c672838f2a2e67eca7b87eb27a6650a981c8ef0b16521c72b9a8f25d24efc7fd93030bee4444ad65a078dfe23b43e596ed351e4ba49e987af0f4e3fec2b19111340e411287bc8d30cf61a0433f889f2bfa33e447d9a9f08ee1f2c16988fd19464c8c87b985f22c24ed4afa926320425724640931118ca5d54034806b2c1a4a7c8e199f133ad5d56baa914f0f9662d49109487351e4ba44588ffb26063eac2b197649c6b38d47178e37317a19b493895712e8a508272bc8ef10c218448de56bd8cfe29d4340985f2d7a395a84ece351c5e62f4254909d2e8a31949da8e0d236945c647e91e91f9231e4a7a8947315e2e3c8878c2b353e) (ReplayFast.packedGroup 6 0x61d4aaa88ed22323f94c1581ef223964be47988bf325e5694c4784752a4a0bac193832521de6652a92c8fb2a4a5154d19976cb29f653c74a9a9f315e23bc47e92b311f20e3c8879781128e53dca7a994f325e22fc8bc91e9043a2c4457e8f712326642ca648b8f05ca474487388ed15166114bdb97d7205a65a45c79a9f315e23bc8c98b1115fa3dc4c8594c911fa47a488792b311f208741c79781128e53dcca794f5325e439c54598452f6e5f5c94e88ed05ca47443e58ca3293a2d2ccd296830db24144cde9a19244e50e2816cb612b4a6574b47902d23aa0cac83697b8a05b31e4cb4929d11f240b46738c2b194633e4af29a9f325e4e2cb414e95a7e623eab41cc7932d24a7447c902d11fa0b9445f838f043a339c61582d3194633e4b418e951e2a3f64bd595e59c725794ca1932caf5723e41729a9f325e677cbd58ed306964f7c9de91eb0cfe0f9cc309220b11f64bcc479a572f55439e45f9a9f29ea1f2c1698477098a1a4c873988f1d0e59fca3e991f1cee5072ca7c8fd256623e41c7910f353e5e044a394f702ba53d48f499df043a339c6158b11315e2bf47b888ef2326642c1698b8f32d2328c4798b6334565f5c94e994f32d22e3cd4f8b11315e2bf47b888ef2326642cd1597d7253a2d8c47988fd256623e41c7910f2f02251ca7b815b02ba47a4cef821d18560b4c65182e5205a474463c83a92eb207bc5a5992511fa5e0495988f9071e443c4a394f7315e23bc23b8e871c4647a416988fd256623e41c7910f353e5e044a394f70f96087423b988f29ea62bc4779427169631e4cb48b8f16222bf47b89193321668acbeb929d235e2d8c67c88d111a663048b486f527ca4a9cab8985d31fd63065c791e9315e443c95988fd11f20e3cd4f9781128e53dc4798b6316222bf47b888ef2326642c8d79a2b2fae31e4bac8b4b19f21f2ccef82e523a211dc74382d3043a623c8169969253a339c6158ca3182e545cb6b8035318207647f980e52d1e66646d98c65250222848a58a751e2a19fccaa90070f7a6a5c295592595166114c7b9057260e6494d4488bb0db253a4aaa832d06620cac6ed92511fee41b48f581bf27d63d1c44b83e725fa048ca4b986105464aec7328f2b2442531c6d25a8998564c1c6738cf935124ad47a29800b29f23ec67b952511761b6479a88ed151607bca74984531ee2d2c82b9307329e474463c9875223211e423793891f8a41acadc8e13292a038cc9297cd313a562288cc6d90f96623c88c990533c1653e3e5994f231e3b5cb768e6c9e6b23ec36c95250f9611dc79a8e2b28fa623cc6b99e12b966412c92cc2b1f8e5b8c5bb8b79324a3fcc33798b332866712bacc8fd2f024acc47c838f221e251ca7b98af11de23b423b8e871c466a7c5c791e9315e23bc57e92b32f0253d447e88f9071e443c4a394f732d22c447b89193321668acbeb929d18f223b454498f705a61f2c10e8477311e234c4689845284e40b48d78b63194633e46d98c1722d21bd49f292a72ae261745a598fe9c47388cbac4db399f230ac9838ce7171e6664a0b8c6522ea4fe46d995f5276a3c945a59056af035e04cf1910f256623e447e838f30da52b2cf1d3f311f55e0647e92b311f20e3c88791e911e661b4a7b95f7295a0bb447d95252f02388c23b8e2b280d5e0647698851b1e5e04cf158c191fa23e4172838f043a6304d2095b3051a6354c7f52b3a21e62bc47791e911fa4acc8b88fed264622fcb35984f081658ac4769423307d613ead288fd353e53d40ae815b309e0bdcaf788ef2cd6489c9b694291f06102c2c5889f0f963d2c895977127363b4c340992f10ee21c4c6e93b7237a444401a8f8929e24bf4ac8952ca64745c48f488fd1fda05740ad8f83353e53d420592b3315e23bc2c5910f18562c4457e8f712326642c5c79969194623cc5b19a2b2c560654beb88ed15123f8c9a8929d08ee6114c7b8f1103e24c8c983951b11fa23bc4769a9f29ea11dc9918a890f960b4c7e48e6f1d262d2cd4f88ef23262c4457e984520ae065447e815d02b63e0ca7a840b0f9630ac65182f72bb25a7cd3c83e119ca31e4adb94df0cfe53fcbd98fc724ee5cf4ae895f52f2233e4b779a3f11a65532a6fc47711de162c47e95091ffa537c8e8886531ba1834a1493970d9a3a947738ffb2129546ea8d941311f633e417b95d92d3e69e41f08f8d19ca31e45a595b70cfe415ca7f97b31f8e49dcb9e95d12bea5bbcd1f88d32a994db64779a9f28520bdc7c1840b0b160b4c7ec8fc929be46f433f839910ce63749b692dd24424c84c9783a301ce61840728ed31c8a0f747708e052ad64352af7c8ef2cd623b4c1f8edb0dfa57ba749c8fb1d266032aa6cce5194630acbd9973d2bea5bbc477867b0d0223f4c2f954d305e44cc44a992b26225bdabc8ce2320a23a4ca03531198565ecc98897c718ca5e447f78c169fdb23f48b8840b256662bc477858b113e443c6159a9f16222bf47b89193321653248f48b8f32d2328c83c8fed210a3f5c4798b6131e63c44c849041033a066c1ea959d22f222fcb35984f253a49148e9907d30d240a49838b4b1cce33941ca83a911a6650cbf18c17282e66ac93b95d11c1a23f41d4839511de3c4447988bf113e399c5a583cb0b166a7c8c98afd05a6328c5888fd91f923ff433f86810cf618847c29221299e)))) (q (q (ReplayFast.packedGroup 6 0x5864bf797ff2d093c76cb49a9f16222bf47b888ef2326642cd1597d72c5223cc47d98a911f2162c6728cf911fa08e48bd82d31946305c82194cb0cfe446c78e98db0c2647047cc97d12dc65e64c074edd91da23f48f488fb11e6443c1d5986d22a208e49dc98a911f262bc4778e4b1e72631c2c5889f1dba59a4a4886f504a642accc690c91dfa089c97787111bba4ba4c3391b09dbb65a45c79a9f162262bc57e8f7111de464cc859a2b2fae2a24c7b962911fa47a447d88f3221e0eacc36915111da1f3c11c93b9315223e47258f39318e2d8c2c5889f19ca33e48bd82d31946305ca658edd2c4224bc86481c7038a084c11394d72efa377453a88d111a656ec47688ef33865f4cbcc904500d6183c7f291bd1f2a00d46e455bbad0a6534c088a9f2b760294aae91c1268a598cbe1888f34f53b7660b88fd23d223ec88783ab30da23b43e78239277262a447c98af11de392c79c858b113e2e3c46888d31dba6a7c5888afd1ee223bc8c9990b34565f5c54498f7182e532ccb4962911da2d8c47d98a911f2162c44f8ce519f223f411c917b05a6328c27684fb09fa29d4974934526524d04a6b96192d0a6534c08911332a660f49bf4edd9dba19fcabc903b34ca4a6a76ecb8f353e2c44c578afd1ee223bc8c9990b34565f5c54498f7299665a4b1488fd23d223ec479910f075661b447687cf04724ee4c5488f91c962d8c2c58ce519f245ec1698ca31dba5a14ca68b4b29fd603eca69684b14723bc47c858b0cfe3ff428b98a311f1410ed4f8b1115fa3dc44779193321668acbeb996929fa024c5b188f311f662a447c82d314ea4a04cb7904329965594d10d7d13442603aab2c8fb11fa4634049838b072a23bcc5488f90b16339467c917b05a6328cb0c9685329a5b8c8538ff32b2a5fc41619564b0cf619ca44598d91f2663444f9a8f2cca1c64977961725d23e149ad5a8f91f213eca3e92e9277e6a3cb878ef32c461c5478296171f1253c26e4cdc923ed3b7647699c32c32411476e9a02ad0b31e4cd5973d24ee5a12b0cc8ef2fa65e64035860f237a5864c5a510fa21e5e1c887809311da4bcc8c788fd315e5e4447752f3b53e47a4c5788ef221e463c47988fb07ea4bcc47c889f032a025c47e8099218e5cac205809311da1f4c23b892f2c425c3476c8edb1b2a084c6f996050db646aca7a81c52b524dcccf098d7353e47a4c5788ef221e463c47988fb07ea4bcc6728ca31856024c5448b8f31ee23b423b96212b5253ec60b941723262c4457e8f7132165324c2297b72fae4c1ccb4929d16c623f404c840b012e431cb868ed91b2a2d2c82b8f2524ee5744109892f2e56065447c889f1db637ccb0286db23565df453a8cf9209d635ec6b93bf25d2164477990fd2206422482293311ffd56a6887809311da6a7cc5788ef2c42463c479819511f60fd48f492f311f223f4205892f2e56025c04c90c7113e5c3476c8edb042637cc6ca96050db646aca7a81c52b521a2c5a58c7919ca33e46158b8f23262c4457e8f713216532454498452f6e5f5cc7b930716c665a494e8ca310ee21c4c6e85f70bd649948de8f1d237229d4a0a868130be5ecc7e393f92ba26814b7695af209d681647c809311da1f4c23b88951dfa6814c3988911d6a3964c1e90bcab5323b43e984772b52480426090fd24ca3cdcb76942911225562827d867209e4d6a8d5c8f911da1f4c23b88fd22a246ac814932f1e224dccad492010982635c9c392e931294bce0ca809711fa0264863840b01264bcc6f9970d1db1463e8879787231e23e47299a9f315e23bc8878093012e026447991e9171e2a248c7986d2e1a23b4b1088fd11f633e4b068c7911de23e42c58ce5353e63dc5b1996923262c4457e8f7132165324c2297b72fae4a7423b8ca3169664fca7a9999182e45a437a92a72cca1ed47b788d3236e662c7de5999b53e2c44c22919316c62d2c82b8c2b1ee2642ca6497b72fae4c1ccb4929d1946505c792927733325744632917525664ed453a95f533ae4084ced9a26b27f6a7c588984523262d8c5a5905718563dc4c8594c92f6e5f5c9839969253a11dc47e8ca322a2474c81483a307520e54a7d8c17282e3c9493b999918ca45d495993b514ea57d4c9f8f78aefb23bc47c858b113e23b43e9962111fa19fcabc977d20766994974836f3121689ed1395c8b27f676cceb5999a82e4c1c93b99991a12342ca08835906b62174c0998d5327d3b6604988ed0fa611dc04c9621012e4324a7893eb1db256148148f111d0e43ccad484c1270e5362b86c8ed11fa08f4a7893eb2e1a56128c7da9f315e443c04988f311da026404b88ef11fa463cc368efb314e3b6c71191e918566a7cc57910f01262a245c798f711da11dcb1088fd071e23bc57e986d012e23cc04c918f1df653dca7d8c17282e464c5888f7132165324c2297b72fae4c1ccb4929d043a5df453a9517014a2a7cba6927723a2677c65188fb19f231e41d483a316963de65b18f7911e630ac96695569df723b447e823d29e23becb86cf112e194ace25598a2a9f71f4ca7d5249ac3e23e42c59249265223e444f87612915443e88798af11de47a416988fd353e1f2c95988f9043a0e3cbc0894729ea05740ad94f7329e5aa41758f832db6381cc9783e3071e6a7ca7b99df043a0b4c0ca9903218223ec79a962307e6) (q (ReplayFast.packedGroup 6 0xe64c5788ef2e560b4c47998a3265245ac12990ab25d247ccb0f99baa65323f4205823911f664dc1d598c728ae4244a7890c91e263e0c9d983f5315223e444f93ab07320bdc1698895268a4ca49a094d72ab9391607380e5019e54347229938a6cb22fcad288ed0d261f3c9b29010aabb557447d94031bba04948eb51afa21e46bc729997111f262a49f94e53a21e394c47c98a919ee47a447e8239071e0874b6a8ce7171e6a7c58898af15fa3dc44779193321668acbeb8b6311e646bc8bd996919462d2c89f8a8b2cc26114c7b979b20ae58a4b6b968523d2443c4798e5311f22e3cc5791af19ce5bac89f8ca3353e2c4457e8f7111de464cc859a2b2fae2a2cc7b88fd04720e3c10e96d52cc25e6c5a58b63308a415ccb496292dae5214c5499df2a5269c41d283b1214e5ffc53a9a5f298d54a645d87cb0dea21cca9499572aaa1b647df98191fe95a16b4296e3306d429e16990a71fe65fb4bf895952a1a686c8ff56e3adc65fbc3e586f510e66a2ab6bd8a919ee23cc47e823922f60b4c5c78c172dae532cbf69a5d2d0944fe8f498af221e46bc72988f9315223bc828913f11fa08e416996d7051611dc4398e3d33fe501ab75d8a911da44fcc5488fd04720e3c10e96d522f60b4c60b96d72dd6544414597c32f7a69c2be1da9f16222bf47b888ef2326642cd1597d7151263dca6599692c5223b445d8cf719465afc46888d32f866534b428d091a16609488f884d1e5e69aaca6ca8931ee23b45b188ef20a2464c57e8b11329a604453a903b2dd9394e72991aead2323bca9a8c170f9e22ecc7b87e10b162d8c828919315fa2c44ca6981110e638f436c96911f7e5bb453a9a49100619fccf556ed8f9e11dc43986d92dda1cdaa9ad53530ad46be88798af23d22e3c8d793b930da63ccc36910f11fa4ee48838093290a6a7c47d98a911f262bc47791af2cd6162c44f83ab04722c4457e8f712326642ca6491e905a62e3ccb48f1b339e2d2c93487e930de4fdc7259151333e5f5c53a9281334a58a4d048a8b2e0649ccc1b9a212aca305c12990ab0f9637aca4e961f345163ced4f8b1115fa3dc4477919332165324c7997d716c2024ca4288fb315223e4b3591790b16339447e83ab19f245ec16999691946673c93487e93282392ccae88fb315223e44778e4b2cd6162c44f9a08b2bb2a2ccae968f2c52479453a9a212a0e5864c1b968516965ffad10c0933441682645f88ef0d2651f426287cf34124154739967f285211ac8de8e550a914ee688788fb315223e4c5791af113e61b49dc9269117e225a9dcc8ed0d2662a447c88ef2cd6162c47e83ab0472392c9dc84c5339e22fc3e7929726ca1fa4a3e937aa35f443c47d98a911f223f41d58239353e2c44c578afd1ee223bc8c9990b23d22e3c47991af30da631c79c926905f24324c39910703de62149f58b4b06e24d44a59992d2246077c47988fb11fa441cb06807505f24fac0f7918d353e2c4457e8f7111de464cc859a2b2fae2d8cc548ce511f233e411c917b05a665a46518c172a2253f4b63968f299643e4b42994d2dc665bc53a80b9015e0964138826b01bd61ce47e910f11f60eac11c986d318e3ce417c90c924d223ccc5788ef315223e42c5889f11da61cc43388d125de5c74b2098810e161c54a2e88972c3e19ec761907929ea42ac72b966d1ff63ebc7698557310d61cecb48b8f353e2c44c578afd1ee223bc8c9990b34565f5c54498f72c52611447688fd221e23ec1d5823930da2d8c47998a911f2162c6728cf922f647a41698ca3182e532cc39867f09da57a41cc96bb2a2253d488d87cf34ca52d4b42994d2d8e5b8c5a59056abd362bc47798730cfe2e3cd4f8b1115fa3dc48c9990b34565f5c54498f7182e532ccb49629308a23b447e910f11f60eac11c986d318e3ce417c90c924d22d8c47998a911f2162c6728cf923d20b4c651988126523ff49a0845b08aa535caf495712f320dc483c92491696319482b913d34dd448e891971ca1f3342487c8323005e6a02b63d6c72f0654fcbf85873971e6a7c58898af15fa3dc44779193321668acbeb8a8931ee305ca6599692c5223b447e910f11f608e4c368f3916c662a447c858b113e339467c917b23d20b4c6518a7530e60e6443088652a2231e43e7911333565cf4b4292772bea3424685941133b65744810885d06b6604cae498d519025f1c5a5912eb0e729d45c79a9f162262bc57e8f7111de464cc859a2b2fae2a24c7b8c17299665a4b1488ed11fa443c47d83ab047261b4c638f3905f243249348b6311e662a447c858b19ca33e48bd91e905a6328cc40932930e64d04a6b8f7518f229d460b8a8911da23bc2c59a9f23262bf4588961f1ffa2d2c01a941523826534be198d533565cf4b429277225e57d468494112ba25094ae34f75a0f253d41b896192a225a14be18f74a2276534c088aa1153e444cca997c30abe3fec71c86cd34f642f4c914f39b0da2e3cd4f8b11315e2bf47b888ef2326642cd1597d716c6443c47d98a911f2162c67288fd075633e411c917b23d20b4ccb48ca31e72392c8a893b91dba52140498b4b1e3a2d2c04988fd11f623bcc5488f90b16628c8218c172922094ccc64f1d95166114c7b90572c523c74b3490ab34426a7cc7b8b1115fa3dc44779193321668acbeb8a752e0660dc5b188f30b16) (ReplayFast.packedGroup 5 0x1f848e78093220e42e49d0962b03de4d4486394f502b653c4b0f81df1f06084ca2b92fd275266fcaa596cb107e5abc47787cf0eea4f6429d8f9aad5f5abc8e19891338e42fca8493d931b61c543eb825d32ea3bbca5251cfa88a23e444f91af032a64dc45d98af11de41448f488fd2e56102c887823911da1f3c8e78399217e5d749a09445315e23bcc9b88f90fc223f48f4910f235e23b48e783993102227c9a287cf032a22ecd4f90511dae025c7918fe51f96419c3ba97bb28fa4e1c7678825104641148dd84710c0a39dcb795341a682611ca7897292b09611ea2298af11de64dc47c87e111fa47a488791af11da473c1cc9881113e5d74c23972b217e0e2c1ca8ce5032a4144205823922f62e3ca7890912b0a3fac9378ed501326894cbf8c6516963ff48d290b6a4df47a447e98af221e46bcc9b944511da473c1ca838b08160654a7895851fd63c4411c909111de23e43f083993102227cbae98472e563394d4f905122f62e3c863962711a649bc60b91bb0b7a68946328b4b216d5abe1d283b104f609e4b575341a68223bc76d83031be64ea49cf98a1270e3b3c3078e412bd96896d1294c4a16f33dc85b8ca318f265a4d4f88ef23262c4457e8f713216532454498452f6e5f5cc7b962929964a84ae892ad16c623b447e999b276a57d4b77982f226664ac8c18d0d27fe572464097ad336a5a4481d9414a377234c45d88ef11a246ea8e7c8ed11f222ec47e823911de0b4c8e788f90fc222ec47688fd0472102c9d596bf0f9e227c0ca88ef20a20b4c76b809700d23c8ca9a8fe51f96419ca3e8ecf270e4114cc18e7721b2593476992212c3e59f28e7d1cf0606084c6f992fd27524744132939f2a6a457a8e7c8fd29e223e43f088fd081608e48e791d3218e234c0148d8f24de09b412c5445a35e0654c9b88bb11fa102c887823923d20874cef82eb2d5257dc1d283b102ba056c7c19445332e46bc8f488fd0816443c11c82eb2bee05740ad8f832d520e3c0ca9937117662bc47782d3232e025cca593b31eca54dc88798a9326e22ec3f096bf315e23bc47e91af08160e3c11c82eb264e57dcb549789230d465e0ae815b1f060baca7891972289665e4768093217207bcccb950d2baa4ea413d8f2ab26f62bc47791e911fa46bcb95840b221e08e416988fb31520eac9d5909128ae0bdcc9b88f9318e0e641ca838b29ea53c4789889f1f0643240348f2334f23f94c51966b117e4d947918fe511f60bdc9eb91731fa662247f15365ab4a4d94722988b0cfe47943f49890b14747a447e91af221e23eca2b823908164244a7880691dae0eacc6390c9315223e444f94f52756))) (q (ReplayFast.packedGroup 3 0x602447688bb2b4a677c47c88d129261f8444f88fd220e024c2cf972b081608e478990c71dae3c8c7f29017248658443448fe91fc664b4a7a948b32a221847d790331f9659f49df50c79e26102c4779a9f218e53c4c34958532fe589c7fe958f1e22393480259df91fa441c049859f1176102c11c821d33be0e3cc5482eb2d526164b6a95f7264e0e941d8815b1f065b4c87793a904f609e4a0f96db30565cd483293d0ada723f420582eb2bee056c7c1838f264e0f8c10e809305a63c4cb698ed700d251fcbb695971ea6560ca855445b26e22ecc5788ef23d223f48d7972b0816443c11c82d3353e0654a2288f9113e) (q (ReplayFast.packedGroup 2 0x23d2c57d8af31be4e52c57c8d5315e23bc8f488fd235e5cac205910f04726a7cc9b90511176511447998090b3e23b4ad299df11f21f84a4988d111a6441c76d8303042637cca2b93a92bc240749158ed3285221bcc8398dd107640dc8de99f708a64efa883d44511e664dcd4f91e9315e23bc88791af20a2) (ReplayFast.packedGroup 0 0x31be62bc47858df91aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040008848000000480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040008848000000480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040008848000000480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 207, 210, 215, 219, 234, 243, 251] 0x808040008848000000480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
