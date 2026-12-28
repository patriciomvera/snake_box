import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115195) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ba354668c5)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239471865)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xea1941a825)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e26c4581b) (leaf 0x128649276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a804)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d459835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15e2ac4782f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb7d68236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10c177) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x73066)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea19422825) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb6d66234)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1171a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5)) (.fork (leaf 0x1de2fc588af) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x108153) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2e45a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11e80c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xee1a433827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2344580d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e29c4b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1da394668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x72064)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xba56d236)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x87)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1161a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1181e3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102169) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb4561234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb8569236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbc5712e0)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2544681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x107151) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4f01e)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11b806)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x85)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb5563234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x16626c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11e88c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xace2d3874c856323b45c088e6820b041456b42af91922b7a120c3b504810ab64088a1d048909c61d78270855723b45c188ea84ab095456d42a993b62ea44ef42a79e7204ac79d40f396960952061c0c301e50a967848f0b13f627f408c410795ae0a6408342a1820e2b5a0aac1190fea2322080cad71636040203cc07902aa2b5a14fce631cf104a676781291da109fe7ad827e853725ac570428d96be12c2143c75115b10a0e1da84aa849f093c7b2427f849e3d8a13ec96f15c109ce1d7825684e3130c259426f89662d24254426d93ba2b92132c80511d50986385867c84bb1324257425795d213a4120424d954a0932129cf0908563c2a128c87316f221c2127cf5f025e3d82125c24b15ad093634f8746849718e45c2863a848f21e443d8af48193032408c424195d2075c12040f381e60462122c86b175a21a2121c25715b503b60768ade84831314258407980f22b642db8ae0847f0464114880510e108f623d847d0dcd03ae47180eb11d108e656d826903be0962119c69b0dcd08c64758bab11d108be3b78228845b21b45d4887084572b54034826901ad08a643e88770231089e3128ad4844b0f04111c4e90951087e2768aab15b1086e479821a843b0c9419380fa81db03b4462821b91ee046210bc62915a9084e3788b910dd5083e084810b022d083654584b083ff223444880fe81db2b7c46080ed118907ee191832101f507e67c08f9082bf057c6ed41f782be37620e7c15f1bad072e0af8dd48393057c6e94127824e33d20e3c12719e507060938cf0837b049c67741b9824e33b20a8c15119cd06ce0a88ce48363054467141af82a233820d6c15119bd054e0a98cca8357054c66441a982a6331a0cdc153198906660a98cc2832f002c65d419582da318a0c9c16d18c106460b68c5e831f05b462e418d811631020b1c163186106260b18c2e82cb0594611418782ca30820accc13031205646024167831230020b0c6f116f21bba0afcdcf000237420adc05f00a9055e61c8c3b00df166c0378ade82ab16d45704153997e048c660415199b633740a3c6a10d462b640a88ae4824f33a40938cea816f179c05b8ada81c332ac6548c7d165231fa046cc9301c23252005c00b194a324c64a80f1001605740b68ca5011a314c6318c75001605b40458ca5011a329c6458c8d18fa31fc6388c61031a3142078cc67164e31a2046cc951926312458e8c4a8017063c046816d18ca057462b8167188e058c61b80f102a605540ab815b028e002c7c78f8d178d002e0058bd4828f051c5f1415b82be2fb20abc15b17f505560ab8c0a82a7054c60d40f182c230a2046c16d02ba022c0b1816518f231ec6338c6918c6314c62a8c491896310c6188c2301e205640aa8c03180a2ffc5f9808d17e103c66098c0d181e03c40c3418f82da05740458c8f192231f463f818b18ea318c62a818d988230e458b8c3a831731fc63e8c67164631a20c4c18917de046c5f8418982aa2fca0c3c63115ad05b662c812518b5057604581671889022e0b6818702ba05640aa8c15182e303c6018c0517fe2fcc0458bf0830f0594612416d82c630ca0b3c16702ca0584613416782c630d20b2cc1d0006307a0b1cc2b023a30b20b0c15302ba30620a9c15702a630220abc15b02ae2fe20adc15f02b62faa0afc15f02c23e347c58bc482c3002c5e9415f828e2f820aec15302b2301a0a9c15702a62fda0abc15b02ae2fa20adc15b02ba3e2c7c48bc282bb002c5e8415b828e2f7a0acc15302aa2fd20a9c15702a62f9a0abc15702b23e247c38bc082b3002c5e74157828e2f720aac15317ca05540ab8f851f062ef20abc00b179505560a38bd882a7054c0aa8f871f0a2efa0aac00b1799054e5ed814795a22f5a005cacd179100260048b71001504ee0048b6f001504be0048b6d001504ae0048b6b001504a60048b610015001e0048b51001500160028b05000d049e0028b03000d04960028b01000d000e0028aff000d00060008afd0005048e0008afb000504760008af90005046e0008af7000504665698acf15e1045e5688acd15dd03fe5678ad315d903ee5668ad115d503e60058acb001103de0058ac9001103d6562800a81e7208400340ef903e001a076c81b000d03ae40b800681d3205400340e78fd2000a072c6b5000d038e3598006819f1aa400340cd8d4e001a065c677000503262e68006818f171c00340c38b86001a060c5c1000d02f62df8006817715ec00140b18ae2001a056c56d000d02962b480068143159c00340958ac6001a049c561000d02462af8006811f14e4001408d8a6a000a045c5330005022600385310009021e003852f00090216003852b0009020e0038529000901fe0038527000901f6287800880db142c00440678922002202dc48f0011014e1d3800880a30b94002404f85c60012026c2e10009012e159800080930aa4004404782ce0012022c1650009010e0b180048083057c002403f82b2001201ec091000900ee04780048073022c002403181120012017c087000900ae0428004804f020c0024025808e0012011c045000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3b4a0e0c1c103960cac6fc41cb866a381a0e0c3331c2506f60de81c1065637da0e0c3351c0906f61998e10836306c40de832b1be906f619a8e0283630ccc70741af835e06c41958df283630cd470041af866638320afc15f035e0d146df41af866e37320cdc1f703360d146de419b866e372a0c7c1cf031e0d146dd418f866e37220c4c1cb03120d146dc4189866e371a0c3c1870382027c66a81b0830f05ec67f416782ce06f40d7819b19a5059e0bd8cfc82af063c19081570312061c0b3833888a33cbc19d8f30870f3ae41c38eb6889f25b457043158eaa2b743ac875b0eae0464189831485df13a427682ef15c90bae08e807705d504b6091817d029204b2225c267027e081a224c001106220343f5435587060d5202ac11d00ba01521d9c123076604d40964443823a025c03b8054844b0894574425995b6095459f8258888312c4574410182020412075c0eb15c110fe2588ae8887b12a4574443789662ba220ac41515c910ce3a78ad888631d2c56c442d8e9a2b62210c74915b10d1e1a38ade883f00043f5441d93b22b9220dc9e115c910664ed8ae4825f04bc5584417800a208a209c9d715c9102e4ef8ae4827704ec28440d781ae2b52203c62115a9100e30f8ad487fb188c56a43f98f522b6a1fac7a515b50fc64638ade87df239457043eb91da2b821f4c8c315bd01ee03c8ad100f50f864628ade87bf215456e43d790a62b721eac12302590d2e1a58ade87a7047402a40d181a22b5206dc0db15a9034e0698ad481ab035456a40d981b22b521e8c41d15c90f3620d8ae4825704ac24943c788b22b9a1e1c1230cf90ee64268adc876304ec56143ab90a22b721d4c8e915c10e9e4718ae08013002456343a58f562b6a07ec0fd15ad0e862558ae884b7096c56d439d8c7e2b5a118c23115c10e4e08e8582871f190c56b438d8c722b5a1c5c63b15ad0dfe3d68ada86b318f456b41a98f4e2b6a0c8c0090a2d0596216843315e5027e0d4809f196632d46558ca901c2064404f8cb301c232a46558cb50c9e2b5c64a8c991906059463380b718d1064656a811119263264641816501e3319c0558c68813f0d640c88c95192603c40c88c9306fe0d6404f8165190a31ac0c7832102ae06240c3833902ce2ff45858bfe86ff0644649835915aa31fc641809f02c903c663e8c8301e2059204fcc67013e31a21bdc1d106eb0a2c12f42c99d260b2474a40b3816602bc07d436d877203ea081c10315ad0dae08d88290ab214f21b0cad5013a043c06a435d88b22b9a19cc339182106460c88c9c865f0cbc7aa435b865e3d4a1acc191193d055e0ab8c3c86430c846264357909e2b72104c205166208221aacadf070a0e2c56e87fb1191011e09e8047040d0c3671f830d1c810d4e6bb875d1af10d46573846306760eb422c434f9d2623e474a434d90a6151c01a8ad486931c040e68119000a045a1a2cdb5031636ca1a1cd851b0e35dc6bc8d6b169e358a1a0ce3f10fe390219fc74715b10cf62f987a28677287c23e8ae4852f053c20e428f829a1f1456c426f91ea23c457a42239126065e1118ae883272b5406d8b0901ad063656d817704ce096a0c5c7cf15b60a3c14b8ad90fae2b5a0b6cadb04d609520aec1f303e203ea0a9c5b30c7105461378ae8824f1a7c37340df82ee095205fc35911f22b7a046c11b0a79022e44c889501fd002e19d833d024e05440b18cd902a6064c0c6800b011605740b68cbb195232f4633818b011a31a46338cab195230e461d80bf0bfe2b52046cc4118aa02346348c67195632a46248c4b01be18b456b408d98c631446308c7719160234650418d831a31c40cb80e1190d064e0cb80e10326322c651800b19790cf60bd8d028677341468941ab82f634020b1c1ab0676064465181630326323219dccb9032232746498c95196e32ac5958ca88323058c6448c87031605960ac8c6c82c705640c68c7282b3064419d833d02c6059419c8158867b055c61f433b8642313a19ccc0d0aba303a19bcdc1000e370a19acdfb000a37f2199c33305ee3822199cadd1056382213ec27d15ae3b0c1ce8ec484fb3b0c13e8ec486633c9416a8f26865f2ba47a884c71e9d0cb67b8813b1ee506567bc80091ef5064e0c68c77032a0c840ae8c52831b064c196815703190cb61908c5082af30e40ab8ad500d630ea0bdccf719f205ec573432b95c237b44098dee86472b6434f87c50e9d0c86624807918950c766548cab0cd6199408c43199c7239347278e3f1c8238cc5ad8e2a862f049408b43158fea2152189c94b128a2bd2188c7590eae08a2187c31110fe2b72181c6eb060602c408c430b86021dc41234309917e2b7a181c6e7019a1baa180c7730eee08a217ec313061e045a17dc7d30d321b9a017c027005e080a17cc4af15d10bd6324811885e3074c0ea80fa85df204447642ed82de04e40dd81a285d7075402a42e9813a2b5a173c463076e0fb2172c4270852045a171c3cf079a03ea170c45d08ce2bca16fcadf118a2e9446342dd91822b7a061cae111da030c4714237846e045a16dc06901a50b6678489ed1e150b5e1018b13040d0b562328ae685a32b9c5ac8458859b0464002820e807f00fc08b42cb905a03fa164c90912060462161c76915e90b064738ae0857b34b46a1423b9aee08ec6bc42b992d62b8215ac9671261)) (q (ReplayFast.packedGroup 6 0xe461c88ad48057147c56f40278056009c06b40298052118c09f819c8b271a4c37c86ee8b23283450581188b1732ac0888ca88a5314a456c438b955610da04ac095015a0e2a2c3c39d01260e322c2cadf058a166416e458396fa0aba2c0c81113c50e462c0895707222b722c0c95315bd15fe56b85b3049515f640680fe8af712dc25a4045808a045a2bccadd045204643fb83de80e713a425a405780e6015a188cf03095e14bc159cf111e26094c77c8efe82cf35dc3b38d7882b32b641148311056503860ac80e102cd15de0fc803502ad15d670f8e3285633c245068f0a8047035c01180d28387349c0e18d2884632b8410d82b1046220242d4811885630ac457045739dda3bfa167cadf058a2b3416745718356071a29fc1270d3e14fa2b7cd270e0234a22b6cd4d1aa915ae56c86930dde038c143456995b21a4c21980e30ddd159e09f82008acb131425a45639aee1dac6bc4561827e0fca067c42d019e0cfa0f4c7ef083d079e0f381e901f5157e0ed81dd01f515564368ba710dd153669386f91a51152e5728efb04a612a47808f110a5d15266ee82c71bbd149e2938ae08a873adc1ca8eb8884b37741628dde88471094211453f812a1bba29ec55b15ad144656c87570a21047e6558ca9023e048408b43c3878603fa29dce8b1d3d015e02b83d28a733a7c7574537814202441c545278a4e14d610d83a88a6708a408c880510e5149e5708b830b56149a298cf011e2102fe05f81168a5f0cd4190824f067206ac13f81c68847108c579452d8eb20462295c35717420eaa075c55b055903265708ad70b660ea407580c9073914a63ac85ab0859149656b896b0a49149e570821b023220141f5452595ae16cc2ad838c8a4702a41c183788a432b64349875708650e3e1c78b8106b1055656f80ed0436165c0aa451f843604643fa83f08a3b2b9c0bb851b95ce118c168451989920e8228bcadf0ff62a2416e451595be165c27e451383de07b426945118d2e10ca287c33b08f221a2266c2290eca1332263cae9098e075c17c450d83ca078c269450b943a049a046c5410119142635e86bb01fd141e0b980fa85530aa457242898512097a181c86910da03a418142db80520b6a282c13302960f52281cad5014613b2280c13302d20f5227fcadf0b1e2a2427ecadf0ff612e227dc1190452201c43944f992f625f407f44f78fe2107a224c9e913d604621dbc7f1089101be0378ad486db0edc1b642db95aa09dc16d427184e22ba227acae90992079417c44f3887a13be0f781ed01f513b656a827700ba034a275c14907a90f261e583c901f5138e0dd81bf022d136e13b8133033913562f48392872b0e544a78ade89a70c1418380fa89a32dcc56a8035097e24dc06984cf80d22b7a266c2470ebe08a2265c80b083d12fe25f893d07222b7a25fc94315b90b1616287fd15b912e656f893705b912ce56a80db162a0352258c06501ad12267758efc83973b7c75d81ca88e33a5c754446b9cda3a0a232ce451cb506260c48e2e88c3386c71743379c3638d2199c3370665117e6be8d9288b335f46cc44579aa2359a1cfcd511ad906b60d68d4282f705ec68f432b9a12347a0e4c17b1a3106be6848d1883130cac0c481af03923792195c32b1c3906261a4818908d636aa1a4c33108ca3652198c1b908c235fa0dcc1b908be35a20dcc1b908b2354a0dcc1ad08ae35120d6c15b037234ba0adc17b035a346a008c11d002207ec0ad417b833205ec685432f889e0e7a151c6f9038a0d22130c6bb12fa048c34d868304c102061518080865b141c244415982b211c20b3c1591932059c1988cb0833305640cc832d19350a9e153832e86b70a9c1ad4335866a0d6a257cf071e2d12b67828f1689573c1c78a44a99e0a3c52253cee51ded12967728ef489473acc0fb44a19d223a9224fce8f1d4912767488ea289373a3c75144999cc639ea24bce3b1ca1125671e8e50892738f472944918382389a0afcd9f02bd123e6d0815e891b35d46c4448b9ae6362223fcd751b15002e0058d3a88fb002c69c4471993206620acc47102b231ba238cc6b190906567b48194838f3d9c0ca41b39ed23db20d5cf671ed9027e04f8d22830f027c690400b813e002c6924163830e343204fc4710356071c0d9809f02c6335a238c1871a2111be0c38d0e832b3dac0ca424f9eba093a197cf4d065d0d6e7a5832e868b3d241ad43399e8e0d6a153cf23054d0cd679082a686433c7419c427d9e360c820fbcec103ed073e75f81ce82533af4094827d1d9104a60948ed4838337ac0e041bd9bd206f20d8cde703610cce6f181ae8657072419983351bc20cac6f84335866a37fa199c3331c15057e6d8815e833736bc0cd418f9b5a063a19bcda90311072623581c9066e369c1a28db6866f0cdc6e2446b9b2211966bd84619aca117e6a784599a82115e69581b99a2e06b60bd8d06833332bc0b3417b866205ec0dc81ad19a232b40cc417b82f633ea198cc97065b31ac640415797fe055a0fccbfd02ad06560fc8195065a3dda0cac1951efd07e60fc8331065a3dd2198c1951ef90a9e1538f3706623cb2153c2a71e810ce619c8f3506623caa19cc2a71e7d0c861908f3306623ca2190c2a71e7907de0fb827d1d9907de0948ed8839f073c13e8eca839f04a476b41cb839609f476341cb8252) (ReplayFast.packedGroup 6 0x1226419855910d109f65728413176e10720e5c27b1df22b941cf8d811b2e063c70f8e331c92397c7388e871d360bd40e08f01095e115c22f833108c2119423581cb1dde3bfc13e43458fa61a7c3a9427d9e260c84153824f0ae209fc1a2827d1e1a3c3c16c8ee9091119067848f0b13fa1902325c085010e00aa076c0ed15bd17662d7838c81db176407645f195be23cc2f846038f621efc1d244a795aa042430140478072011c08b427b9b4a09ec6d1409f894e027c3218d1c813f027c69a46439a4e34a45a18d148c833c242158f0a8c7f1784046463d84ce02d40bb837a8c77195432d8118878b074c1e285a28c73202c2ab80fe8c6f16cc2c345d1926e12fc2e8804f068d07ee57481fb0a3109061208ae88c6b17a42f680fe872716341c943ef95c20e9c5d883ee81e72b6c079824284ab2b6c133855f04a918be2ad862e85130744144463390262b82318c81115c117c63fc83108bab2b6c13480a904a9123656d85d50be2123456a462f8fa6049a2bfcad712d615fa246c26904a911fe246847f1aee35e46b78d63169e35822d3c269094b077c12f439189ba17aa0fbc1f7072106c60fb84a4831f063c0d844a7813e34da1c8c5a7094d07062d38ef2825304a474b8eac837b06f41c881c11c5118b60de8e248b6b06f47114129825216d20e7ceb1039d13c65708aab09e22b622fbc0ab0bee2b5a2fac0ab0bea2b5a315c269015205fc1444621929a18820d6cadb0f9606b20f4c82503d11356386858f09a914160b48504876f25ec1db462985e62b9a14bcae509d20a5a1a6c34d15b908ae56a83830455004600680108857111c21543e187c22b7a295c52b15b90cae199832a896312c456a442188422b62313c96b15ad189657482e3074118862cc86208c4715141eb46218ff62a24465461f87822b92155c2ab15c118763fd8adc8c33046c07f46159d5e073a309c7c50605183656a80a901ad0ef605680930de102de1de83bf01f502ae05580b715a9182656b8103161e04120fcc1f90949181e70b8e1e8c0b0b6457245b782b616dc15e81c31a29044e0898ae1069e2b7a301cad500c6064a1afce9b05eb16d47558128823f1c6438b80fe82273a4c1af8e94803b007c00e8cab1952047c0898ad50a3e2b5a101c2f50c8900c6018820287eb2a0c1d841a983522e741fa45399d1614e40e7460184a60a9457245ff86822b72238ce3f16b639020e5c471039517f64528ae0859720bc16542038076080a2f7c9670ab621b2218cad712ce0e32216c42d171e10c20bac5a915c105c60b8817501f5036606c8ad485ef0bdc4158adc8073080401c82068aef2b646b08353082b35ac6c043d195aa31fc2bb41bf9e220c820d3c02d037e069a11bc235046d013620a804d07a10b6e34a8a1d0dd22e5437640a795aa0e0c56a80a705b517ae57484e903ae11022f3cad90b0e033c064424d849a2b622e3c89f114603fa0b2c10d021e059410743439b0e0d0c6b08d6a8b3b059c2b18118833f35dc2ce8d78813309ac0cf4097812e026407d442b88561114572811713f6171a2efc5a71de1176e3db8a11076117662ca8118887310e44f68ae4897301a403584b88ba701e41d345d1897e24dc1a545cf92be0e9a01fc1a3004a00fa2e6c7c7067d1066572841b17221062037c7b50b32101a035c06b00dd172e23480330339172609b82008b8f000c08c45c5901e107a2e1c95f0559170609985bf84ee08022dec4bf126e0d1a2ddc82d083d133e0c58432839b0e54134845101ba253426741c59a4e34a40e281cd022d0bd632382f48b070804020820486b3156c1ac457d821a043c5794145826205141ea428395d2130c14144f595d215f41e784f505c515f657484c9087e10dc0f181fa89eb07ec27a457781c206642c58c928a971314039452f943a08cc2be8244894713241a3431195be160c1f4415782ae0c420d6c5d706fd05060a08d1515aa15dc63f8d05035911be0ab854a870f055c29741f9870e128a0e5c1f9070e072a13ec15704f904a61c3812886670504237433187220cca0d8c391036100de0a08037066236620dec391037912461c8849082c705040b1417b806e05040bd409f8282027a0c4c03702820e440c441b9828200dc0dc41c9806e05040e44349828200dc1a445b9806e05041988d928b6f050401b81ac82b7050401b815a8333050401b819881c3050401b80e0866b055c19a42a782ae0a9a1adc15706b50c860ab8320894f07e425344a583f212920e7c387039d07de1c38eb503ed16d60fc8ee08b4f07e477145a58bba178407f42c795aa02741be80d6858b0b141638ade8b4705341ea4025833a00940d145a182ee2b9a0c2c183030a03ea2cfc23b1b0916763bc87750231036606c8b0701ad07a640681e887c30fa45d083e08b372b5c04e81028a93013c08b45478ab6287443442499aee09246bc45438b560b0212ccadb04d2096228fccab0c9e32a2078cc6718d203c42ed8ad488fb257c498445195aa035458980d8861b0c347198e151c3d10862108b97067d10ee412882901fd1096054826904b1061e4f6843b15c9002e0a0847d0016070c68a400b830e002a0fccae71db60eec76e4141999a0504667415788a22b9a01bc03702ae15dc56a854703f100de56e81f9006e055a1c8c42515be15221c3ceb91d6e0e441c3854315b9))) (q (q (ReplayFast.packedGroup 6 0x226044864a891b0bfc57343bf8bda12320e8c1d10c5505a61df81688d1f1a3c56f4217842e2b52136c26d15c91cae00382468cdb0c6c3364729926e11f2393cad90e3216c43e2824c8cb31efc32c472593ee04ba34ec69d0b9908060f2805d04011c8e02e84428e4309dc2b345cd95b216cc2e646b388c2119473945b995d2075c05b871a80e313141d0406180c20baa02cc07100b10fd64a883f482af3d140ab428982d60a22198c5b906610f7656c8aa50f8a0f7205bc327016d199e54f86b2816f087405b816887fb2b5410d826f0f66199c1fe471f9b0211620abce8d1d3e18540fb81570e3b0bd474d84179cfa3a1a0c7c21b0892105c08c4037806e063a037c06f15a91c6e26280b707411c5604780fe8e2716ac477425b95b6099c0ef825a8e23154c43a46fd81ca10722b3c4c50acd1a9e47b83f08d4b0af41cf448992be122220bc8090ff2105a328cad9154a16cc3e983dd8d3e10821edc3db07ba06860d18b07034117be72586a4897b177c353446d845217ba08accab022a32a21c4c46d097a0e2222fc29104bd0e261c482810275111e3fa887707ad0c5e22f8330854b3c2478582a5088e111418b430198fa2b546828ad71926147c055416982d20c02326c64d15b10cf63e3833c8b6f0704780426384c6097a22fc6db08bd11be63e8d050dfa0af4002846e880f38fc72086510b6d02860508406885727f4215416d95b602a40b6470f9c661bb22bbc57704763602386ce9f1ce2185474381f706be0c7a384cd9b033510e678484391e151c1e1d782e50d191c0e69886a08dff15bc2ce46fd98fa2b5468282bd0156153418e46fb8266168a37bc2a31a511bb672486a4813300cc04c46e583c6079407d41a582720692371c03500660ee2370c2bd1aad1b6e15e84568db315dc6c082bd0492071236bce331d0e1a0e72486a51ce104966938d29038a049434045779aae35842bb8d6b0d051b56743835e8da7365c0c746cf857a355c6b546cd80d61b3202cc05907a515c613c857086930d2419845318952177c29883868d9b018416e46c98a8a0d5a2c8c21b0a6604641148ba70fea105a275cf090b223c2a180c1ed09d508be180822e8d8f2b9434b89fd08390dee04d826906f51b165438a8115e913562d784d48d8712ec21f46c188c2119235cc7ef0b891ade47b83e08d6b2ba418d866e8d671f3400446b1826e0f522a1cae111ee150a1c9c71907251abe5478af4844f27ec20b40a18142089a1c9c5b107251ab610d859505bd132e3f984ca8d1f166434746ab83c615ea20fc7f3101a107a354c68b0be203b2340c6f90e0204621e2c133078915ee09983d485531a5c154451995d20c6c28c44e189c215ea049c0930805197e114865e86730ce4570467b93f604622dbc88302310ce64088ae112d616cc55283ee84ff0ce413f459f896e12f4579446f8b3e19ea0abc68102ad0c7e34081c108dd072e340831f039502ae2cf80ab0b6d0506055859f02811a9e340846e870f1a041c34465863e119201bc0ab0b3e00da24cc31f09310a7e18f829e82f702ac0bd41898156167c0c441b98156167c0dc41c9815607221a4c0ab0b3e0d222dcc0ab0b3e16e2070c0ab01c10af62cf82bc8017167c0058d4b1abd093e340824e84ff1a0413f46a5863e397a351c59f1a911a862cf8d468d230c7c730436b8a820daa347c94d0a2d1a3609f84c507ed155e4b5855710d10c2e2a9886110c6086c155422f861608bc123443795d210dc5a683a08d172b9434a89eb04d914b63ab852c8d1304d41ea4687827e13141f64685847635822c8c439024a1642341cd831a9a115a22cc459031d102e3fd840a88e311c4715468195c21a045728f57154e3d62340cf5709e23d6218fce55063e395457088931cad0c7e56f831f1cad19fe6b88342842f089c5b9821689d704d4275467d95be1fd4338459f9a7a076469f450795b2358c6b7859e83c32ba4261831b074107660f08adb0e3a076456c42f995d20c6c141423795d20be421e4209846e08221cac39515b910662ef8f0082f305e428340ef88be0cc2074c0e901de106233dc0ab038a00742db46799a9a08ec6aa84148cef0a2c0bb826b0136097a33ac3b5098a15821e8c07901f9066609b812c82b702ac56b8c930a3e056a078c0ab03320f42055cc6718d203c40558ad68ce716d471b467195be25342cc83088cdf130c1da8283169a10da2ddc89f0b75158623185608cdb0e0c04e837885f32d9417c46698e161c3407f41998332038428f8c948ccb2b9c1da851c88172b7c49b82ae87d301ac03483e884db09b45d5840a830305f40c0821c8cc705e40b9821c8cc32b6c1338adb03be037a2f1c03500660f5a046c5590bc6023217ece3f05fa39021d9c18f1b02365a13dc6f90dd105360a683b2831f09ec0c7433184f60cc20cdc27b0335123e13d848e82bf09ec0af418984f60622257c0a915a9055e77c8ae503823c040ab84af1dda0e1c77482d91e2112ce56a802d09650a2613382888cbf08b42a984fa8cbb04fc133855f00c208022b6cd8506860d4c2b644cf848603cc26744398872061c08b43bb87762b9a32dc21f09d2107232cc6950dea1bba32bcad90ad62e0c2b4465595b21f1408f80ff0d320a1a329cae1100a23cc15546519c7e221c720464d84763602292c5250fa62b5a2b8c4c10275) (ReplayFast.packedGroup 6 0x1f14570870501d22a2411482f7047909b62cb86b6847b036c2aa862704d9085647b858907c1059e2fa809d0a49031e573821515ce11e40e38ad502ce188454487fb0676253456c8ae10afe1d2412d87c50e0a0e4c07482b5018d08565708ad906761cea063c21b0452031a0b3cae702ce2b6419d873b15c1059e0e387fb15aa2534570800715ce1154183850d06161d2423c8ad90afe096c1a78e7d1a0a058c68a8d1d18fa03c40d786771ac2027c6ad8d6f0ada35346aa8d6b0aee066c1798e150b6a0bdc005847f037a0d0471584971e323a9c7a282ab1cce17c434082bd08ae059c4b58c95042a387c204870d043a104435541679cce0d3c23c83411c56253456c833b01b608f40b3841f081d08566b08c7d01e206bc15e845715aa2b6422c8215006d0c2e26e873d08821cd410e42b595b21f1457088250876142438b86990dce195c185400795ce114c003416b8be60ad2003c31f15ce071c003848308f60cec56c816b15c1073e74d81ce82d7209c572895f10222a9439688730d2e21f4114821b0e25026e04d816a863f13141b9843685bf04cc096421582ce0c72105c2150415001e0038ae0825318b471b400795ce001c0948ae5038e0cec16f8b5915cd0b7e4af82ad0aa6114c4af81d7098a2b944088441043e0bbc3a083a6858f075c1e782e304bb087439141f583de110a0c4c55310dd04a657380070d5903a656c86930eae148206dc2290a66031e2a9855481872b6c0bb848e800f2b9c0038ad906761cec570408d8a120f0a003cae705562b6457381c7126e023423c882701861f1419d8ae112be001c544870509fe145c28a8733018e14244058251048a08a43688520818f2b6438287c50cae09b4309400795ce2d9c56c8ae1038e023441380c301d211dc23982df15ce2d9c56c8ae112be194c1a78e7d1e8a399c19d81c7126e023441380c31e3203a43e2834108ee11cc13b8d150ff617dc2f985fb0bf22e2c56b8c95018e1a040038c7f1a0a162c05584791c56058c68e80f1035e19dc56c8d61013e356c6b7856d001611fc6a68d551ad615dc0cd81bd092e0a7c24d8b6703be363436984a7065e18b418c8e330d421bb47458e711d3e3a1c74d81cf03ee036c63f82771a0a11840c48e151aee07d439840db88ca11ac094831f08021d1a003c6c304ba137426084b9081615f447a82c701b6036457986e30bc60d940038a1102a2091c278800885bf1ca42928abd156e143404e8ae1104e09dc49b87fb0d86097426e84c10972102c2be88f5058e036c579872b0bc50aae28683a2850f2e0c143426d8aa60552063cae115b223dc2d582df0556031c405865484bb0dcc1d040e995ce071c04680c30a1e0daa061cadb01521982046cad50e862b9c0e3833b0d4e1ab40468ae115aa179407483bb104e2b940eb893712be1ca4408868b04ba2af455b841b13ca030c1f5854507f903a60eb8518811b0cec04683bb079e2b844138ae5126e1fec4af88110b2a1a2c07482290e21023657081d706e62b9440883b702a21cf410f84fd04fa163434d8509011a03fa12ec21f04b903a63fd89370b2a1a2c57286a9089204640c7802b04da2024074858d043e1a6c2dd8619098d1d2e31e8c92860308ec36984591b1a115c31e83008d5b075c5b384e906e610f2353cae706762b64353873b15c11a9e0e3874315aa2b9c1b5850f8a1a0e8a1b5cae108f2209c56c87c50bca24dc19d895f0e522af455b823d1016143c15588730aa623d447b84cd048e086c37a869302c21e4414388d9086508f656c839308f21f1419d850906d61a6438b823d0cae154c35685328b2b165435347498b2a23dc46543c582e60f123a3c4630d191d06572821b11ae23643a047458e4e13e23a1cae706ee198212dcadb02ee1984592825a824f142409380fe8e831a5413e41278ab21f14093473f85e62b7239ec4dd0741071e57382f315b906ae0d581c68e772b9434f872c8e731a5420e46198c320872290c287170614821b5c3930b4a0dac07f4541995618ec654445f95aa25342a0806e881f1c3422c8e1e88133d14198870d1cce0e8e28c8b6904b90cc6207840908790cbe22b80ef04920cc2040c32f01020e8a0d6c7b5035905ae135816b08bd1cde07081ae8dff38dc36cce4d0d410a8e10e81968407349c694854d038a325415180050ab625ac2d485d70f96080a12ec31b04b915de2bb86d91b020af400286fe8e6b1034355470d9c6e393424c849b0e191cc6019838501a50816264806904091b0e26f86c28e5f0e4416e457f95ae156c3e9857e8e1b38cc35086ed1d161c32396cae5154a204413e46fb9a9a35541cf8576894f2b542c58d0518fe02ac6a6845702c6347407881af0cee355c1cf85770da609dc70f8e211c2a129c19845eb9d1a3a7a2eec3af098a17aa211c4c90bd50fc65bf83f084eb09d421143938bba0e4a198cd0501de0cc42b186f78dee349a348c13f098a00e438346819a4e1a04694465d8026003432e448f95b6077c2ea41bd891e06f20afc15f037912462478490849f057c24841b3849e06ca0d5c24f0355126634884988d471a4473b46a18d2239d204fc09f0d45066e6ce819a8cef34cc3504627926e113c4a7894d06f22b5404e86268cdf074c37d433d867a2b6a20fc97b083d132e44684ca8c9707ac33b462b8cde2ba2046c82f0119)) (q (ReplayFast.packedGroup 6 0x202257c5f515d205dc56b8291094912861e7821c86db03ec1b68688865f2b7449b832e882f0bfc573422b895e08aa1c3ce711d1a12840fc84a9082e0e1a287c5590559129613384a48a0b112c552824115b113c6573847b07820f1a1b2c2c506c908ce2ad8a1d0465129e56e84a707bd01c60388ae8889713c45728aa715c110a626281df089506de04f8d0502c5036621480d8836b06dc0da403d807a2b520e5c1cb15d10bbe56f894d05dd0fc61f88ade87330e642278631048913fe0eb854a8803100457444158e362ba20c4c08303110aae1558ad6857f257c15f40f781ee105215ec97b057911964bd8464883f107c56e44099116102206ac0d515a90b5e16b8ad6846b0f2c11a40c78d7a031a0d6c1ad15b513de3988ad487470e8c57444db8d862ba226ac59515bd085610a8ade84db09b456f42b5856a2b7a267c30515cd131e1798ae68983286c333442388462ba225ec88d0d71121e19d848689670f2c0f685a2851b2ba4146843c885b10b456c428795b20a1c21941a983522b6a258c1d50e45109e2ee8ae8872722441c943799122135205fc0bf1d25071600d801703890dd601984da861f3ba425e42e9806a034a095c30f02550b9e50e835115c901161f9804503450b963018ada843f076410f843c857729f45418af485032ba43728518849701e4125427589b20aec17340d995aa109c10780d9050209d2065c0cb0e290afe227896b05d20de20d9c3ad022e0b9415f81b2817f3a5408980be808b0094022434783ce0dd206cc4b309620b9201ecadf0706017c1a380d9069600f42a4434795be0e0c02f8346894f2dcc1d5448395c22a942d583ee813311a404c44179e223c042ef8615082e3a8223cc1770d7e2b6a236c82708d911de23984770af911be0ef84c90b0511ae10f843c88cb1fc42e2445f95ca287413e41bb95aa06ec271820f00ca0362173c13f05cd11666aa85071ae215b2229cae5143a1cea226c30515cd0186059806088872ba426283af074110c6573847b07820d7220fc87d0c45025e02e809688372b5c64a858b039106661b68198882b1d84266440f95ce0eb423d83c6863f385418f42bd901a13da12ccadb03ba0962014c277005106e643d8a1710dd00de07883331a3a1c0c0d782bd0df635340dc80370d0a1162205cae1019e14d2204c8270e51025e09f85be80b303ec372809700b1087e10f8ae08193258c064429d853e126a0c8c29d032103262c380c888031b9403843fd95c22a942a142f18b662b620ccc0fb05e206621f8c15504360fc21fbc1e30a09079678c832080ab079402a43eb9aaa105436942d78f8e054a11ac17d03c6052c358413d846a04f416b43d19b02066a1e1cad9154a1a721dcc5b50dfd0ede56a85e108bd0356019838501a90cee19d8ae687532b6c135816d01520764267438d976219c20a0c30702810df6726849886d70d0470b43658ff61a1a18cc46304ce0c621a1c2d508d20cbe30e83b8863f38ac1a086c0863304fc0d143118ac6092437b430b86fa0e5c1bc430196ce10f217dc2f315cd0bbe07687f50621095656d826b02ee00a412a42df8a7a10c2160ce1f0dad06ce231813f09b20fda0cac1b3032909761d48ba7058106d60da83d107b9026e0ae809a82830c140a04189845206220e3c1ed0299001e00383b508c61a1a0c7c4dd086d03a656c87c50e0a03a20b3cad70ab625ac155852505f618d2003cae708a62b9c003847b0906071c3fd816703ae0b7c1778ae7000e059c0e3847b03ae0b7c241825d031d0bbe56a894d031e075c182830709a602cc10e82eb0e7a1b3212ec1d7060e0974269418f95ca2b840758ad682cf2b9c003847b06762b8439d8ad882832b6c0ae816c800f2b9c2298006811b16b41c64007811a001c0eb8518800f059c68281631a2a34740a08c7d01e206bc33b8ae71e32071c5708e7d011a001c753833b16b2063a0e5c4370989063e6828163013e356c56a868f1a9a35546b883430476399c572800b08fe0d3c71580eb06821cec56b8c951ac618f4237867908ae36340cd830101de06f43168e21092e0c64719829f0d421bb424d8e7102ad059e573808d0a260c1c27483c5043a15920a0c08d000e071c573833b02ce063c5ac8f1915c21cec6b18ae515c20d0471588f7069e39f468281631a2a3474753809f00160bdc17985131c2a08f456b8c950b16192c0708d8d035e19dc6ad850708fe124438484970b6a38dc72684990936050418d866d089e0bbc21e418f95ce059c0468ae1031e071a075c96b01d505061a787fb1cce1a847458e9f0c2a07dc15a8d4d047635540e58141129a165215aca8904d908f6408896b0a8d063e5ac833b15ca0bdc0c789eb10221a5432d8240831f08a42aa8553031d059e573808d047a059a155c7cb0d76142431a85d8847b0c9c331866f09a5059e573808d0a26065a063c5590c7d0236573833b15b2059c0638007038e2b9c0468ae7018e09dc11e8663064e113428684d302660094348423d95ce05441fd844d0d19059e39d8ae0811b11e45708a8915b20cec06187c50e0a03a40b38663064e0c6c136822905ee0bcc22684d30aaa136c35585590aa600d40a38591043614ac4c6899b07c2132c2c7808c82cf2b643e28ae10e0a03a40b3823d070613241bc838b05ee113c29480da847b2b84544826d15b2) (ReplayFast.packedGroup 6 0xc1c17f89cf13920eec1b9848902e21d120dcc2f715ce0bfc11e8ad705e62b74182830715d204744e789d112fa27244bd83bb02e22b6439385ab0f8a13e406385090ab2143c56a86f310de06e41cc88d312d2256446e82bf045219b41aa86f505762b7a0aec4e903ae107a08ec11d15ae273c4e583bb0516057456f811d15ae273c4e5852107dd0a2e56d8ae903be2b8428c896b0aad060e570896b07dd057608e8ad713a2272c1dd83a308462b840ec85cc823b2b9c574833107760c141838183078e047427484ef07c60a8a08ecae715d20eec1838305023a2b6c4e889cb139225ec0ae8401079608720c1cae7060e0c1408e8adb15d227444e589c912f60eec372818302ba0f14151418382de2b9a0aecad9024e162208ecae715d227444e5897d139225ec1dd80b5060a0c1c208815d023a062c148828b067e049c56c411d894a060c0bf8185054604741d543e38b4611041f1441195ce096c57443f795c2228c1fb43318b2a2ba41988ae707760c9c20884550af6134a2cac9d1139607642ca8adb0b12075c574459583be2ba225ac95f096916366b086da8b132b643e2833e8b0f2b646b1823b1ad60f422bcc0e11a3a19dc2bbcd050e6d15962b28ade8adb341414945658ff62a241c6868e82bf0ccc1cf847f0556057a2abc3ef15bd152e199839f08fe141c0af417b81c205ea2a3ce4f0d41150e72786a28933393c24c453d9c9a1a8a249c62d092514e63168e388a3716d424944ff8b6a38e20cdcd83033513ee6c186d2836f06dc6ac4457836e356a005c1b70015027e04f8d58873f027c6ad4333813e002a055c0ab073d0cae0558456852702ac6ab40f181e20caa0dac0f10665065e32881b4819303245704171832e2ba20a6c1710299049e38c8717024d05f63858292817b02f4570413182fa04c21c0c4fb15cd0a3e1c08adc83cf05cc0f3414b82960a3a1a4c89f0691125624a8ae8884b2a142ed42bd884a2b920c4c3af09fd052603f818881f3074c0a44015801e005207bc0f901ed05ae41282bc8117209c49b808b02d511f6413847c81e709ac079415f8e12057a27bcad91ac608ec24540e181c20cca155cad91ac20d4c15540658212019406e44bd889608321a2c5b3154a0d121d5c3ed15b10e5613584f6863f0c7c56e430f9dd212740fc8539061d09961328ae083272b540c9839501ad02f647b80bd04b9024e1238af5142a21ca048c091012504f635f851a812f075c09e401380d213240f185c0801b004c00686e5012d00c623181a0805f00c40178608804f08a401384bc86af2b741d58357058a16f2022c3d500890fb650e812686db05e41b643d580a20fb21d2c1d70ac906b656d85090359050e3fd873e826304c40a183cf07a90dfe1d28b8b06fd13ee231816f06b907a64bd84cb01ce07a226bc1470e5912d641380da85bf0b7c56c44618d7e0d7220fc4c9078212d21e9c6ed0bde11c42304381929a107a13cc0af0ba60f4a116c2f705fe0bcc56e8229045a28742a984fa80c30c1403084d28277135c13c83810275079e1e7857a80df2b542f2806e829b079c0a680fa8a6b0bdc17f823c8a670bcc573452d86520e820e5cae715d20ed40e5413988c604e2085c10b005a03721e1c3c315b513362ad84cc8a470bcc56e40f382ee03ca131c2e115e60f1c03381a0832f13bc0cb4207850a098a09cc3b506c9010609c8041040d0a3e0a3828f0dcd0fde57088110b9d0f2e1e583f6892b13141d7843e8927124c24a84711c6d0d661ac8ad68a4325ac570451789e62b9a28aca1d0c5d06be07881ae8a0316cc266c96b0c89111e2238adc858721ec43c80f70586133225ec4bd15b913ce18283070dc912f611486c90af109c618d82708843193436943a79a3a1c0a046cad70c6a023407f434992be202c1d342df8fa616cc21042ab9ade3612119ce2b06821c3a0a9cad70fa6054a0d1cd4d04760d22021cad712c61f2c11e82df0ab620cc41885af055608cc07f40418082010c0d140c995ae1f1c2d980c8895f0bfc573446f85fe2b9a090c1190a5a16ac3a940cf95b21f1c2d980ce81a3048406842cb8aae13e2151c2a315d105260a48500813703fc165809a871f0e3c56b4025827e009201fc03f0d11119619d83c68893112c21f4435912601c2217c039008905960b2842f086a15f221dcad70f9617cc16f4137889613cc57440c781fe10ec0634015826e005437284c5007110ce56b896b05ad030621980c1067d0b9e573817705cd10c61798ae6846f112c11b442593fa1ce2207c5ab11ee23ba1cecad70b66258c3e385f307390f0e0ef8424859307640cb429395b21a643e2852d050d0a26570880507dd097612e8ae080070b2400180be8487062c3e2824284bf0b5419d83c6849b14a4114405f95d20c1418d830700bd026e2e3846481032b6412685ab154a1a7c32b853f0232112440489e280f701a4237405f95d20574141401182ee00445728463081d014e16a8430804f2e8c1eb40118bea0a2457487970bea2b645708aa5095e17cc2eb85ed0bd217341e185b301fe0bfc4b5801115c212bc5748ad90f2e2a942e6814702ee0f3c3554011901e000456a826b15b21a5c552817705ee134c18382f303e6026c56e825f0526004456f81ff097a23bc4e388f70cbd004619381f315aa0e0c008805f0a46009c306807b00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a5413d40df84360bba012cae101be2b5c0ae8adb0049057657282f70479037e56d80b501be07740ed84d282132b9c5708ae915be0c6c13a824902ba114c084424995d22b64229850d074506ce78c812c808332542eb87cb0081007663e8ad5003a1b6a077c3d104920f440cd85630dee1b6a012c02503b60d22020c5a90c8e133201ccad90476358c6a68c7d15aa0c5c077801d8a9a0cac00e8087063900960bb826709b2118c020817704ce04fc0128039036502ae1888d0501550d661ac84ad05b23bea1adc2530c090d2626c865d0595037e56d826701bd0c4627f81b884eb2b9c57483b515be09d418d8307080106e66b08d6b15b20ecc18881b88567115c283428b91160aca0e2cee9025a14ec1528615038a005c0cb86db0dda0a2a159caa5056508ce572823315c10cfe26e862486430e2c2f341079c56031477d8ae51cfa088429d861503ee39c47438106856720444af840e851703bc145835e854f14f419f83410c0d041e1af85b704a6041a03bc2a106be01da083c4a9020d01de2db8076832f3ba40cb41ef860a0c1c1b98400837f09fc32081be83db09fc0ca41979dda0a9a096c49b0a7607e42984107854201de788812d0355013602682ff15cd0136570835b009a2b9c075841e809b0134574407384be14aa026c04d06b618a456e8ae7076a2b5c04e816f02d20e2450e838100e601dc19381ef020e1204270857c809b2b841ad8651009904b6190827e809b2b9c1ad804d091a2ba450e858505e62b7417b812d15c2204456c8aa503da2b9c56b8ae9076a0e0404e835b089e065a0f6c1ed0d8e19d20f6c48310e504b656b8adf06b62b9c5708ae9025a07b2153cee906920acc190827f03560a9c1ccc4ad06b2094c77c437f9dda0d220f6cad90e0a1f140f6436b9c56125c1b5851a86b7161457241c1838212aa1acc5df09550d262ef8f02866b3a3475043339d16127a187c3330915002e005848a861b0ccc23f42ad801611fa150cf4506690a667a2835a84ff3d1413f426384c62b9a14bc40715a9065e0cb8ae084e309c4574429386b22b5a122c4a315bd078e1bf8ada8263078c09840ab843202aa09dc4670275079e0f181e6846f0d245704221861a04a210cc0f1052507d63e385d7054105ee11082190881041e56b81070c1215741cc404d809a2b9a0a7c17b0e05015e4058056825b113c4af866c818b2b7470a8542809b0bfc026812d018a2b5c0758ae0825b2b942c2410392d60912062c4c715b9015e4b58870809b2ba4570830f013a0a6439f804d060e12842ca82e300ee07d41e08ae505fe015c156404d8e7e0c3c1838299013a2b8417f804d046e04b4269821d00ee07d41568057889e25ac15f80c502050136182830f060e0274572847b029e13a414b804d016e015a187cae915b22b84229847b07820e02126cad9154a144412641ed95b22a942888529045904b60f6812c85af2b5c2f982d685431544324850080df2b5449d806e84670d04715867306fa3bec1298ee91e8a387c119833f05420d3c73e830e87b70b541e343ad87a20ee2039c45b08ea0f1a02bc3ad02de053c277807306da015c1ed44f7801613da1dcce1515ba38ac1a083b88a87387c1194425956e109219fc53d067e150a2abccab0cd632a2203cadd129a155c05041299c5604a42c742fd8042007c17e401980fe020c2034017802e006417e457995be086c2bc4595846e2ba22c7c6d906d60d522c2cae708f60eb41c04237846e14345734425927e1092298c6151e8a14c202bc05709c5108e2118ad6846f2b9c570858515ca163c4088307016e08dc50e86df04f9163e5708ad90b0a114a1fbcaa50b620fda2c6c2d509e1161657383c108f60e022bcc58f11220f822abc28f0fde1692241c48304511526060811887a70f4c73841719a3a05c20b4c16909a5144656c8aa50a21033606686fc8a1f358c2878ad8825b04cc096454795d20f0415140f581ea1aba03acad7013a01d21c6cadf129a0b141c6858489cb07fc3f783f0832313941cd8190861b04a418643559c3e0d52287c6e10a1d0e1e37086a486ab14e41aa4115822a0722150ce69070d042656c862a804f009c56e407595ae01d408482a0801325a4004452181f605e401443598f960d62198c3ab06610c5e56c8d6304760c5a186c6d9061a151a1f5c23b07d5143e6b584ff84760eca27dc88b02a913e627284df15e512ce1a78e7f1d0d128e03484a2894b0aac6a684588933387c27f448982de069a0c9c06b0c36064a238c40d06d90cde710833688ab118c34344238f8e18da1cac39515a9007619586db003a1bda17ec2fd0bfd107e1798adc88230df419f849887c7341407843ab9a2a15e21aac6d90a8e0cfe2388e32804b099c01243319a0a0a4a097c26f025d0bd62698ae68597134c573418795ca107415e867a81e303c438186770c8606ba0c1cae10b66060a001c18700050a2e3598e8683870bcc57341b98d4a0ecc27d818184761632001c2f500063a6a011c34b004615220b8c1c30e05047608e8ae7139e272417b82ff15c206045748ae702e22b6c05a866083032b5c2d782ca82e32b845738305060e2ba40b88327043a06040dc872683032b9c5748171060e087419389c9060a25f44bd83bb09f214242ac814b03722b641f681810d5506e60bc8133096505c60dc8ae7060a) (ReplayFast.packedGroup 6 0x31f40da8ad91ac20d4c18787c5018a38ac1a0806b0aa6155c2a2856f03ea02840378403192a1e843cd8ea7015a053c6c6839f049e0aac24b8709053e0ee40638ae51df6094c73e81b2818f1a7c50e86f2818b0bfc57340b995ce2b5400e8add05f2159457040b395be086c4a6859900560464059852c80972b9c12d8adb15ce2b74332804b15c101de50e8f0b0c0226fc0a4406195b216ac3ac842c804b0bdc012402f98fa0f8c56e8ae501d6325456b8ef915aa159473383b5068238ac70a81b5018e021c18e819f01be358c1878331056635ac24883d1092e0a7c01783b30c7a3632012cad515ba2b8457382f9003a159405c8ae5102228740768ae1004a02e4572881115ba28740a480eb192a2b5c0308ef915aa2b9c17c8adf00ee3a9c00e8565076e253473383b5068238ac70a8c7d036a01ac73e80c501de2b7400e806115c22b9c17c8ad515be0edc01280b915ca204450e8149076a02bc03540ef87c60e7c18680c7010e0c740cf83311e3219fc2488497053e037c6b18d6b07a200bc1d9863d1b1903b628282bd0ce9037e552869f0f8a0482063cadf043625342cc802b02320ca40c7867c818b2b7c38584e50cd102e6030801d15c202e403680e8817301845738ae101122b74030801d15ce0be456f83b715aa25342cc83b515c21ed456c87c501722b9c1da847b070102e60358545052e100c35d80b881132b5456e82f915be253400e8599076a1ed411284e904460c9c106808901da0a5c09184d281731a641de406b95be086c03581ff0a5a05f4059c4dd0cf901de2f2840880d72b7c2cc894d01122b64074817d07260fc43f780c680c32b6c573802515c22b7412d804b95aa05dc56b857f01d62b6457281c7060e151a017ce2b0095009617f8ae6803b00bc0128417003a1612017c02f15ca2b7403080eb15c1018617f8ae680732b944f582a8805f2b9c017802515ba2b5456b803905fe007403083b5060a0c1c56f894d0ff603e4269821d01660bac39e806b05ba0c245d88ae080c32b645708453005d00e656b8ae7005e0c6c28c83cf00c22b642298ae0804b2b6c5738661017200e46c78c7d036a353404f8d0501e211643848e1504b6324c56a8ad70a3e056c07780251cce0d5456f8113049e146c70f8539082200bc03b8adb0cc901de0628e7100ee0ddc7534039895e037c01c407780ee0d3c57040ef9a0a08646a680aa804b2b9c257802481bf0f2c17a407795ca0b6477c8f190bd601dc73e8e8680ef185424e81f7095201da05bc0df15bd00be31480ef0b0a2b840178add15ca123407540af898a2b9c1da8437064e05a2025c0c5009500be5738ad501de2b740938ae90cea0ed423182f706ca0a3c57483b508c60bdc1b28ae5143a0bfc09f894d098a2b5c22683070a1a2b841408401016e10d405788110a0a13541b48ad9005e1b1c2158590824f2ba456f850d05f1045656c80ff023e1a6414340af815e0dc420a4113813e0c32084c1d903ae1732083c3b508aa19d40288463027e13140ef817704ce10ba077cae705fe00e2036c27315d1012e7748adf1cce088473883331d0e07e419a8615032e10641af84ad1d263a5408982a1122a06fc0d5403995aa2b8401c857f003a2ba412d8ae68073007456c8ae915b6077c2148ae7031a0844120401d9a2a31f456a8109009601b468281af036a353404f83e308b20c3470a84911c562b741a084971aaa2b841a7801d0726114c573803908a62ba40eb8225078a0c9c26940399ac235ac077867306fa045401c8ae9078207ba01cce7d093635347538f1915d20f0401c846315d213141e081b90a2e363424a83a102ee0c9419383c7060e11c201cc1071cce143428c401d95d22b640eb801d15ce08941e2832709a500760368add068231f40da8d4d013e0f8c22c830d1c2a124471584971aaa161c339837d1ac635ac56c810915c20d3c68a8d05035e2b9457380eb003a2b5c64a80c50c7a0a9c6c6849d00720c7c73981271d4e0dcc0e54127869e3c640ab4115943a02060f4850908a61f1408e81270101007611d8d4d07661c7c6c6874b003901b61798ae680b715a42a4404b95d2131408a86bf15ce0ed433a846308aa0f1c028804b00b60bcc183850d050210fc167806d07f608cc169411595c22b9c0cd81150f8a071478c8ad502122b744a68ae9076a131463e867502720bdc0f7850d051e3a9c21f8405025907160848ae9076a13145728a1d0d3e2a94408853f038a061c33a411595c22b9c0cd8f191c5631f40da8d4d013e0f8c22c8e151aaa2b646b185870ce639f456e8ae9076a095c57280eb192a2b5c4088a1d068238ac63e81b51a9a027c1f18459061a3854248849706fa3be4120844b0212075c21a8d551ad61ad411d8ad5129a0d3c68a86750c7a04e415e8d8d09aa0bdc25a828f1d4e0452119c32d090d07165528ae907fa0ca4296843703b203020cdc2f315cd04b657483af1cfa3bec6a683e31aaa109c6b08d6b04a606d404f8459061a38542488e2b15ba0d0424b834f1dd2066c6c681df04ce0e8c21a85671cce01ac14f8089025a16741d6419b9a9a0f8c6aa81b5013e11641868e15092238ac56e8341092e34543848233037234140d741159dd2126c0fc8e151c560ecc70f80c51c660a9c09681c5022a0a920c0c3d10302066a0c4c189064e2b9c1e284d282bb)) (q (ReplayFast.packedGroup 6 0x2b6c0268ae101ba03ac64a83ab1cfa0d047158d8d01c639f406e83411c563254070802f1b1a2b6c02683ab0a96125c733829d05661c246b18ae106b6159400b8c7f0125038e77484190732037c0d5827f01da03c47848f0b0ae627ec222835f024a143c16040938366108203ac18915b1019e56c8adf0d69001e0038ae0808703b409c80f0800f105c0178adb000e2b643e2870501ba209c4af8ae700860934408825080872b941e08373060e0c14200400795ce0bfc0178adb009a001c57083b500862b941b984e90a2610f2003cae1005e2b6c03a83b5027a1ad456f802f15b601d435f809308c60ed444580dd01d6170c2ae809d08c20dcc003843706de144c1f28101087a0684086810f09ce019c2cf409395ca03d203ac02f15b6013406e80750d6a046417f8811104e257c50e887310f621e456d8adf0b86154c07983b506e6063c0ac86950cb2058407280e301262b6c547821f048e1edc0f14093883a048455b812f01250486408882712be2874439887b15b62b7c2e1855301e60ed407a86630592063c0f182e502b21edc123826f045e2a3c392411995ca062207ac1c7060e144c2a34089851a09dc03484c9011101d617f8074811307ec099820b03cd01d6570802f15b603743df8119143a20442e186dd104e257c128887910f6062407a83b50f9a1ad456f86c500ea31fc1c6845480eb00bc56d80dd009a1efc08c8a1d1022170c36e882712be094443c887b031203d40c587cb0aba1ad456f807511161f34362826d0c8234543e284f71b1a32541d582b30e1202247338e7d069e0a747748ef90d9634a41a08e2b0836143c094853b036212a406f81ab04fe03b420c81cf1d0e1a0c2ba82f31c2903d621280f504f904661b98ae5078213a41d2401786aa15d429d86830c2a3a1c00b40c995ca3bec12980c8802f0d7c00b400387a617ac30a81f7000606340c840f3957a055a00bc1f70b6e070400b40dd95ba0bcc57340c98952106400bc0df01da09fc0d540038a76185420c8003095a3a1c06f8683032a005c00c827f09d603b2001c00308323c241ac812c800b2b7c10d811907c20014107819280d72b5c2f980c88097021c059402f95ce0bfc5708ae702ee133c0258ad701ba01ac3ab802f0d3e09ac0548aa507521c141918307068d012e06e806b0eae00bc573817702fe1454025834515c101ae01780dd15ce05dc054826b048603cc17d8add15d20ed403581410c960bdc0f08ae1022b2b7c3828a1d0d3e2a9440883dd050e093403081490eaa1d6c12881210b2225644b488dd13de1b14189815481e700bc56b80f301d62b82079c73f15cd012e0ec879302d900be06e8ae702ee05fc054826b048603cc57482e7005e053456b864b01d22b82017cae702ee2b9457483c108c60d74183830505ee0b9c0358389033e2b7c06e80f30e0a14cc56e80a904d6090c017864b15c2012c56f870515ba2a240da822901b615544b485530ab204642c88579132226744ff84cb062a0452025c04b06520c9c10e836d026a0ffc20683f3096e11dc106816680972b9c0bb8ae10c960f04231835d08e601ac1c4853315ba02a423581b900c2012c18541b982ee081c27c830082cf2b7c054826d045215542a9821b02aa064c1f0402f82fe0b9c079853315ba037456b855b15c200bc0b341b580c20ad4194846a833f2b945738ae9078201ac0f0414d8d26156c37486f9063103ce57380a9099e095206ecae705fe05345738ae915b2192c56b81b515b22ba41358ae7015205dc3258ad701e60e1401985cb053607f41ca819f01b906d656e80eb15c1067e2eb819e829b2b6457481eb15ce2b941128327064a0c1c0a6419f95ae193c14940f395b22b9c05480f280872b5c2f9804282b3067c56f404588c604fc022856080af2b643e9855b02b2015a0d9cc95004b3414012404b95ce0ed4025419f926e13ea0bfcae702fe013405482590baa076c269419b889e08b20cbc5eb09660cd20c8ce87066a18540fb835f038216dc096418d86b63ba20bec1b7055905c622b82ac82d30f8c22b41038206115a0adc015022d055e4b084c0829f0f641f383a08273094c77c85728007106425680df032a09fc07680f11e160ac40018572825b03b407781ec824f3a9c38e85b68227109c25240919a9a0242081c3ab01c205c2078cf1303c903be788829881db3c440f240df9e320a82063c37d066503161be849a817b0df424e40b98dc219fa055c2e915a9012e28e804a8123024405540b38e0a037a01cc03915c902be1fb8ae0814312140c8409187c615b2044c1bd06d501be299801c80732a9401c401d95ce2ba4286801c80d707cc0f882ca80972b9c2318177078e0cec25a401d803a2ba2017c80b0205009610c8d6a803b2b7400e804b004a00bc5708ae701d22b540f0856504ae2b9450e881101d900be1da8ae6804b2b7400e804b15ce2b841da8ad50f6a0be456f8599129a02840448ae5012200940358e7d15aa2b7457382f915be253400e859900962b843da85e50f2a1e243cd8ea7005e02bc035402f80de3c6401740a18142085c05980710652055425e80bc811301ac0258ae715c20bdc044409195ce0ed423180710cc60b42037cad50a8a024420180ad042501ae56e801d004a012c5738ae105f22b7c1a783b715aa25342cc8e6701723ba41da87b51c2a) (ReplayFast.packedGroup 6 0x444b58422800701bc0178d4d000a324c070809f009a31fc56b8083010a15041f1845900320c3413480a91a2a153c2b781c9070e06040de805f0b42123c68281070f3a1e7c01b849300c218ec11580d515be399c56e8e1506aa12645708e7d018e25ac64980371a9a038404f83e308b207241c3818106aa0d3c35e86bb15ae054c56c8d6303460cdc20b80eb01163bec753800280c3017c03785a1091e1e740028ad70a9e003c1c78ae080bf105c03780c302ee01840028ad70a9e01fc00781df00e6029438080b1015a025404c829315ba0efc02f80bb15be14bc57283c105ee019a039c06f02ee01840028ad70a9e01fc041800f01521bc410986eb028e2b9429981e707822b74269825f05ee08a4193805500f214dc02f852b15bd019e039830280c3001456b896b15c1003e03780a9000a003c56b404d80de00bc083804d00de02a4002802f00260c6c56b800f09a601542ad82b90495015e1788ae0809b01340028ad700ae2b8400281df0afe2b64112405795ca14d4570404d80de2b7c0a1800515ae030c2eb832915c201341e082fb15ba25342bf896b05262b64305872e809b2b840028ad70a6a2b92007c18b0f9608e2002c00b000a077c57383b500e100161928327000a0614573400980f216ac166859a800b11bc18d8adf00ce02d4247806100ae0c9c00783c905ee0d8c57382f30b4e0dec56c8295050a062c57081df09b600143c9877f0f3e079c0998147050e002456e87fb06f62b6419d825f14460f1c170810f009a00d4371852b12960b0a026cadd0ff6073422883df07ea0b0a004c00907b6103424a400980122b743fd8269009a129c295803500ea0d8417040758b420672002c31b15be02d40308057064e003c1e482f715ce0bcc56e85a70522062c57080050aa621f42aa825f03ce14ac0a380a502c10016193806100ae0c6c03380b50652123c17b8ae705e60c940028350809b21ec43c80f705860aec4a583b080132a8c004400595be2b743fd800f07922b9c0ef81450246169c148837b15b2062c570826900ea00142658077043600bc13484c5132a0fa402640778b260c62002cad915c203fc08f85b10ad6001203ac55902961aaa002cadf15c2086c2d8825d0892137415782150009019e573802f020d015e1bd805715b1018619384d315cd015e570802f08a6041c573405188d20dd2012c025001501362af85c901f500b601680d0809702741c180d6801b1314006404195be0e0c122402b8cea014422a4025805e013456d401d803a0bcc5734017876a01c2005cae705e60072003ce7d15c203741a08e2b000e3a9c0178adb009a34546c6800b15ae324c075896b01c20eac0818ae51df60f040158ad91ac203a40af82ab06a615fc2d984970e1231fc12984311c2a005c0178adb01ba2b5c2ad8ad9086617b438280e901d62b944b587cb04e20bdc22582df00ae1a64046401795be399c1a7829d002e0ecc0128541098a194c0718288805703740058ae115ae03ac5728188801739f457080dd068238ac0038ea7005e2b6c0268d151b1a019c1a987050f8a01d41a780931dd2012c6b0800b00ee00bc56d804d1a2a019c1a9804b1ac2002c57080e901263ba403a834f0e0a39f406e83411c56001c7538d8d05e638541278497005601fc04380610166112c1388e67053a07e406486150a760ee438482ab020601040b4402b85e62b840178adb009603a403387c5000e037401580b9033619b205cc2f7022900ae06e83411c5600bc56d804d1a2a019c1a9804b1ac2002c6c68e15049e125c57080e901263ba403a834f0e0a39f40038ea700560c6c28682828057399c14e81f90192185429d83b90e120aac0818169192a31fc4b5855b06f216644a681f5035a00ac073823e80ef2b9477c869f154a287419c881105e6104c2948c951c2a01dc081824f0556125c3848673018a07e425480df035609fc07684190c2a14ec1dc8e67063613cc141404b81262b84033842715ca2a9450e881100960af433a404b80ce01d42138ae5067232540498ae1069e00bc56d804d000e3a9c06e8d8d05e602e403f804a81733ba473e86b51cce0d0471583ab02e238541278497053a07e45728a1d15c22a94408869f08263be403b84a901be06ac13f80ed0832185429d83b90e12036468a8103075615bc2bb80b881b3061c33a407785ee01da020c04118fd024e5708075069e00bc56d80670e0a0d4c2c58e7d01ba0d0471580071d4e01346c6845307820d6c0498ae100ce109c22940939ac203a40058093005e2b6c02680e908a60f0406e87fb0f8a1c14003809d05e619b41c1831b09860bdc227839b072e0e2c294822901b608b4128833b16f2288c50b8633047e0a3c23180d908c20f340a3828702c21d6c3aa80a506260f5a049ce670aca0bcc63f8e1507c605a41278113092e1c2414e80e504c2024a072cefb002e1314072806101c60ad2072cae101ba159463f802f15b6013468a8d05035e0f8c1a98ae11b1a0ecc28b86cf036615bc34085b312d610d410d826481c70ca41c540938e4e07a41f6407595be0c6c1828307076a1002033c58b1cfa2b8406e83411c56001c753802f15b6013468a8d8d15b2019c1a7807515ca3be40758c9501c20eac159854b0e12125c35a8e67053a0bcc70a83b90a7618540fb80931a0a1cda049ce67005e))) (q (q (ReplayFast.packedGroup 6 0x2da004c011098a109c29f86ef012e05ec0668008800b009c16c81c1006a03b400d85b680030bfc286800115ca0f040038005003a110c193832504ee04fc23180250cc600fc290400185e62b8401b8adf00162b640038003143a20445528adb0e4e1a7c3e28add00860044285853f0ab2007c003801d000209dc0068307002603ea00fc11f0ad2030402d822904361fd41138674802313141da800315b6007423c85090052004400086e5004900165708005076a00aa00dcef9084d001617980371cce2b7c00f801b087200ec0028ea7004202fc17e80031b1a2b6c70a803d02e2093c02082b30e12146c17f8e2b000e0ee43398d4d017a005c2ba8683032e18540fb80391df2049c25480ed005d010e50e87270101010620b8453000e0f0400f801b003a118c0068707056e05e41ae83070a1a0db42068494807b34140b18d1507c60e9c1d5820318fd00ee0058ae5060a0c1c1e08235043a100201cc3c115ce2b640eb8307078a0a8a01bcae700670c1c18282810769009e774837f0732010c01a402580c61c82003c00715d1008e0028ea6802f2b646b183ea802b1a5440889eb08be04742c0400b860e0054011800b0066005c016821d15c205ac09180270e4e03fa00bc50d002d008e1798adc80170ed4011811b02de002c50e8025003a00342dc8ad9089a1b9407d8ae109ae15ea011c11b003a009426283b504ee05bc33a8463089a04fc01181a70dca011a00ac01d004a09dc006801309a5002e00a801c800f2b9c003800a805f00bc0774035805e037a019c3c3003900c668a81c9012100be13f81aa805b0ca45744027879e03e200bc01715d100665708e7d069e1b5200ac025046a00342694013898a0ed400a81730023002c13b8044801f12c4269400580de001456d81770baa076c0ee84d2800b01bc1838373060a0d9c007843b15d214340088ae900de1434007843b06e6001409187170d32134c258858900622b82002cae90a1a0014007837300262ba428683730885004e5728ae1015e00c411b83ec80232b6411282c701122b845728adf057e204409b83ee801f004c0088ad700f20bfc1798add06ee0d9c182837306de0c1c0378ae10b86157407e81050092043c57480550a1a003c171817909a6189421e8133097601f4131401395ca0c141b9830715d20f042004011800a1f2c03c82ff06ee0c141b9806f15d2143402a817909a605d40088ae5044a015a002c00515c1003e2338570800b01bc012827702de2ba4002813f08c613141da81a700460c1c007821d0262056a007cae9060e0ed42268400800b2ba40028ad9004a01bc017892712362484495850d06e600c400782f315ba004c013860f0c2e0e7401683c1079e0064572402782de0d0c2788ae50516009c34b80390e5a0eec232401395d200c40378adf00260e8c28c8ae50776006401c806a805b146439e84fc801f001456c8ae9005e2484286892b124e00dc0028ad915d200940178921060e14341b980311256246c493806f04ee05bc016814305e60d9c1bb8add0066035c06980ab0222003c1a6844715ae0b5c2c6885910be18ec01a8ae4806f0e740378ae906e605bc1b3803707960e8c02982f515be003c281403780de2ba4018816f15ca00641e786ab028e1cb42328462806b1a5c13e403380ba0cfc25c4031954a187c235402d95d201bc13b8adf00d20e0c18d80a7005a143401a402f95d2000c0028ad900de009413b802f0bfa222c451891f1252227c56f8069070600cc017888b00de249448c85fd15be2ba41c18069008213241a5804f058a0e0c0128277013a01a40858307002605bc01882d505da045c182805880672b5c1ce82d70f8e00cc308802d014e2b7c574800300de13d4225803503b20424065833c806b2ba456f84c900d209dc3128583014600f2019c1a907f2023c08f4031870609dc04e806902161b8c03284e3034a045a017cae9000a05bc017803107960f0417982f715ba014c0198307043a054426f847d079601bc183821d014202741798add05ee11ec13b84bf128224dc2688adf00d204ec264804b0ba205942be835703761174095403395d22b6456b89630f8e16cc498893715be0e8c18d84c903b20c82018c00508a62b62017c02f00de179449685f715d205bc1e5805300622ba428683a280632b7c00782f506ce13b2017c5230bf217ec572800515b22a9403785f315ae0c1c4918ae90136048c10e80198a1a134c02e881104f1001600281d303aa134a002c02500de09dc1838373060a00645748004803301bc0128277003204fc2318199091201741044019803200ac574402388c604fc1ea856080330ed4574400984362b5c293825d089e0022008ca1d0ab6002c028813315ba11b40ae8030801f00d4019832e800b131420a814f0401000e573806f005e077c13480a9009a000c56f831b09920e0c102806900f608ac020803b0045000e001806f000a2b5c007855b00220c94194832715c206144b5848f003201bc0088325064e0614247800515ae2b844b583290006077c036849515b2112c29385250f2e033a00ccae5143a14144088231019a0b6a008c3b503be01c2007c06f03a22b640028ad706722b941e08ae112d616cc1e18003001e077c26284350892102c0c187970e321c5c31c843280072b84002806f00060f0c0e88ad915ae) (ReplayFast.packedGroup 2 0x2c6a681b705e62b7470a80eb192a0eac22c8709077214ec0118ae115be0d3c7338e7d000636346a6800b02fa093c1a08497053a32541d5801d15ae162c50e881100022b6c30a81f7039600b400280190d0615d4018801718fe1f1434f8aa50726002456f8393154a1f1450e81e908a6005428483910a7e)) (q (ReplayFast.packedGroup 1 0xc9c2694003800a000c57082ff079e000400e81c315ba03ac0078ad6800b000c1e7832709a5000e570803315be0d3c7338e7d0006363417f8e2b000e) (ReplayFast.packedGroup 0 0x2ba4573800315ca00041e2800100062b941e084e902a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000008000000090000000000004000020084008000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000008000000090000000000004000020084008000020200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000008000000090000000000004000020084008000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 75, 86, 91, 101, 122, 172, 175, 207, 234, 242] 0x4040000008000000090000000000004000020084008000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
