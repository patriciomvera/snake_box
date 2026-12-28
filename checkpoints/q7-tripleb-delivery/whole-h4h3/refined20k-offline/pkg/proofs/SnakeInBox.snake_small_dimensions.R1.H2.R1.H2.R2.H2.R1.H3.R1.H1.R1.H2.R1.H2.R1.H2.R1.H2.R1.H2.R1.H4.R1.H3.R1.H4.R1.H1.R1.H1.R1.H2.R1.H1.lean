import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xc21742d855) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x108175) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x1de2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f22e45a839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2cc51833)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d452895)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346288d)) (.fork (leaf 0xee1d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15787e)) (leaf 0x1de2fc578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16e2d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5a034)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e43a839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1c629451883) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822c457831)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1111b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2e45a895)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a22c448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da344668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1887092ac)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b435863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1622bc54831)) (.fork (leaf 0xc21742681d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x15224444809) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xc21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e22c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63746d89b)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1622bc48831)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2844e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c434831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f897) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e29c4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1622bc5388f)) (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12223c46889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622bc56891)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f81f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b61742d853) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca19431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a23346288d)) (.fork (leaf 0xee1d439863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca1d432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x188f0a2ac)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be3746d8cb)) (.fork (leaf 0x12622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e2d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5602c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642b849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16629451883) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca334648c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xde1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2844e895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18c7112ae)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6604c)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce18c23827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45b899)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102175) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4dc13d44459652169a220c5d90b3d10ee4d989b504f110de2cf8433876a0ecc13b424f96d6093c5e3824a846b2dcc4ea823513b110b62dc889088570eac1d48276884311b423d84199362293220bc383071209ea1fed03120810c861908e8487f70c8474143f986423a021fbc3211cfd0b6616c8d9487eb0b646c943f385b236421f8c2d91b1d0fbe16c8d8c85c30b846c343d185c236121e7c2e11b050f2e1708d80878f0b846bf42eb85d635a21e2c2eb1acd0f0e1758d64877f0bac6b143a585d635821cac00b1ab10e3617d8d0286e70bec680436785f633fa1b1c2fb19f90d861738ce085df0bbc668435185de333a179c2f319850bf61798cc085bf32cc17e82df19490d3e17e8ca083172d840c5434d92c22dd2196c0a3065711cc0934329876209da193c8470f562032192c2ad0d4626ec34c43239d323a6c18cc31916e10c8673c80011cf50c7e45988b5116e22e413f831d934e26ac5c2402b824e00ac096431b811a021a182cb67101a304440542f599b2336c176c6ad16d10bae6ae82b71abd0b866bd8d7d03131ef45b5818916ed0b766b58bc31ad90b6e6cb8d99036b06d43ee8b6685b336241658d8a81c71bac0718b6c82bf35246a38bbd1a39043e0878d328017002c6a18d3305ae002c17b82fb1a86057c6798d031a2a002c17d82e71a86057c6a28d291a5634746888d01060a33c216bcd07177234220afcd3319d22eb4675400b8636057c17d8d0505ee33dc17a8ce705de335c16d82d905ba0b8417582d7001640fc81e8c668017002c63a42d785ae320a175c2eb19190b861708c9a85bb0b7465542d985b232ea16dc2ed1991057e17d82f705ce0bbc1798d191a36341c6848d0319e633d46748ce319a2330c18e82df05b6328c6528c9f1926057c648431d996632b4089431b85f60bdc1738d2d1a5e34741818d151a0633d4182cce119b22e9c66d43039a3a341c5da8d0885fb0bf4647828d19210bf616d8c9285f733e415f8cfa85ef0b9c17a8ce485cf0bdc17d82e705be0b6c65a8cb7195e328c6528c9f1926057464842fb85e6331217bc2ef19a50bd617a82f305da331a17ac2ef19a90bce65e8003197d0bbe66582ad19990bb616c82e719710b6616e82d919510b7617082dd19310b8617582e119150bae17582ed207a40ec63242ed801631ca175c2d719010b9e16c82df194d0b6616e82d9192d0b7617082dd19110b8617082e7207640e463142e7801631c2170c2d718fd0b7e16c82db19290b6616e82d9190d0b7616e82df207240dc63042df801631ba16ec2d718f90b6e16c8c8505b60b7481a903318b90b760058c6a85b70b5c63c42d985b20b6c81b903518bd0b6e0058c6c85b331ec16bcb6118ed002e5ae8c6880130024607800a85ab0024606800a85a70024605800a85a30024604800a859b00245fe800a800f00245ee800a800b00145ca8006859700145c98006857f00145c88006800700145c78006800300045c68002856f00045c58002855b00045c48002851b00045c3800284ff2d8c5af8b8084f72d845ae8b7e84f32d7c5b18b7c84ef2d745b08b7a84e7002c5ad800884e3002c5ac800884db002c5ab800884d72d4c005426996a2002a12bcb4b0015091659a800a84872ccc0054241962a002a11fcb13001508f6542800a847725b4003423992d6001a11bc969000d08d64b380068433259400341f79282000a0f7c93f000507b649e800283d724e400541e9926e002a0f3c7d1000d07963e7800683bf1f3400341dd8f96001a0ecc7c9000d075e3e3800683a31f1400341cb8f86001a0e2c6d3000d068e368800683431b3c003419f8d9a001a0cec6cb000d066e364800683331b0c00341978d2e000a0cac6930005064e347800283231a24001418f8d0a001a0bbc683000d05d6340800682e719fc00341718cfa001a0b7c67b000d05b633c800682d719d400341658ce6001a0b1c64500050586321800282bf1904001415d8c7e000a0adc0070c7a00120acc0070c7600120abc0070c7200120aac0070c6e00120a9c0070c6a00120a8c0070c6600120a7c0030c6200020a6c0030c5e00020a3c0030c5a000209fc0030c560002090c0030c52000208dc0030c4e0002083c0090c4a002a082c0090c46002a081c0090c42002a080c0090c3e002a07fc0090c3a002a07cc5ef001103de2f6800881e7179c00440f18bca0022077c581001103b62bf800881d7120c00440e98902002206bc47f001103061968004817f0cac00240bd8652001205dc325000902e61918004816f0c8400240b5863e0012059c31b000902c61708000815f0b7c00040ad85ba0002055c2d7001102a616a8008814f06840024093833e0012042c19d0009020e0cb800481030654002407f82ca000203dc163000101e60b0800080ef0574000407582b60002039c159000101c6060800480df02fc002406d817a0012035c0b500090196059800480ab02c400240478106000201ac07b000900ce03c8004806301dc002402f80e60012016c071000900ae0368004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd9c69982d70cfa03341798d231a160d8c2ff82f506a20bf4310834f193a2e6c64f42d79a3a348416b82f2819b341c0668d088d1f0aec14f40279e7e009c7a0468d96da238c61e88e683b7076c5b3468b868a0d2c13b468996ee17845bb818706e5036e06f80db04ed1a1e47a86ab0e6d1a165238c4f14991a0e6e5884f1b99180600486010c351a065728c5115b918863108cb086cf0d9c69d460f8c1e401233fc60f200519f61b38d3c85eb0bd466e45ff8bfe33b233dcb6b01460b241234679932e2dba33bcb69116e225233acfe11fc615cc5bb46738ada15845c1438b9dda0e2c77746719c3e22ec710466d9e7e282c7a041ed949207b42af46698cc2266a333cb6f06aa02e41ab466590ba087413f8649800a09ea323ce5f058e3972322ce2d1c5e387c7108e1317b2382a321ca1b170919064528b6a86b30d645b7463f923e238231ec6f711c118ee18b84fa8c73061c27c463796de0d745cc83588c6b0384305829e8c67061448c8b6a8c632dc4199846d0b6118be5038a03170912062408b788c5b15ac0d585388c5725e4314c6551329189e3f087e904f10b1e4918b6d058d18965b682a50a310a565b682a5052a188e117822d04ed16b65b7816f02ee264a213c42714162dca1bdc37b16e113d63fc87fb04f10e5627a8b7686e715c42d64361851a1922181c7f50fda09e217dcb69113230d444a42f78f522242175c9bb137209e2173c12b175604c2170caf3151e16da16ec411081a2e0a16cceed07323bba087ca4b18ae291a005c2dd0c460b6417082ef1af20bac1b9836100160b9c17b82fb1ab2351c6ad8d070606043c6848d490e02336a087cce119ea043c6838d4719d2042a087cd0319e2340468b8d29021e34fa1b0c3611a220e540af8d2486e70e540af83731a5235040058d5a8c470b6c6d142dd9b6e36d43118da505ba369a311c2ef1aea0f441fa83c585b63682177c3c50c460d9c6a082ef06e634aa311cd5706ce34ec6998d551a922efc6a3436785de349c692830305e70b7c68642ef85be0d8468942df86ce188c31282ef05e6188416f462585ea337a311c5ff19dd18866568069195d187e73580071cd9187675380051d51186675a897f1d6d185e7b984751ee918463088b751fb22c1c7eb461196de18445ba8fd716123f62308cb671fae156c7ec460fa00216d47ff4609a0420b54811438da0520024815437386c2345c1c685ff05ee33ca1b0c3730c120bd41b046098bfe33c216dcd9705b62db43fe8d98848f091c5b546038f6222422ffcce9014a33aa2fbcd471a921e3c3c5827e8bdf194439945ed96de25dc5328653132917ae5b78a6516de19744b889948bd30c441a282e28bcf195c40745e58b6a16a22efc23b04fd1776352889a8bb7225c5b445d38f62225a2e6c6d90ca219222e5cfbb0a1a3ef22e1cb75155a313455745bf93a62dca2ddc88f16d116e649287bb10750eb679f8f410a06288c5b94329875a0ca22dbcadf187e2b9a2dac58916e916962d28b788b632dc420b827b00b612b205ac3ff016a10122d6c31709e116565458a8d04f1164e4048b668b232dc4239858d80c20dd228fcb75000a2af428f41b5836a1f9c5b64589964e2da22c2c76f04fd160e0c282468b03033c0688276894f129c25282768a8f14fc2a38b828aff26944d7827e8afb001407c80f7065d15ee5b989d9189a276a2b2c41706ad157e4ea8b728abb2aa45ba455795ea2dd22aac46f0802154e50f8a2504fd154620b837c8a9b293c6178a508a872b745478b748a672bcc4b98ade898b2db416081a7091512e618b8b7084c313ec5e284f480d301a45b8403f826209fc0028462807b387c1308e2080771e443c98b84807325c413c4031918222f45c240299086305c4204027942a284413f402580762d9c01e8b6f007200bc01f8003004a009c14680290a6604bc57d84b9098a00c45b4454192e626521bcc37916e114ee6e88de68a6b253c4ed453388e62dc228ecb6d0fae23aa28dc9dd16e5146614a8b6c8a0f15c41bd45058f4e1e82168cfeb05a23fb2281cf3f082a3d02280c27f12aa277227fc39f0b4912c65d4812a80632dbc53286a5096100a60148bab006200942568b7689fb1f6c57144e59e223c9a270cf7f059a3e02266d00b0999137e160812a89ab12642cf44d397e6169a268c8af16d5133e5b8856b06f1130e2619014899b130c809447588ea2dc2265c975132912c634f84b084632dac1188b69116a22ba264c95f16e9075e5b3880903ae201a263c6d70d31131653284b9096907160e281a3000e212449d44c3a01e0b4c80844c194ca1b745418975149512fe3f28ae4897b1b8c39944bb96da089414944b992062da225bc1a103b209fa25ac733184a1cc2259c1a304fd12c65b38b6f095e1e943d5827904fe25c44a58994895f2d9c4038c391009124e47c8492852f0a5c5b6447b88f62dca149c29316d912b65b8837d17ce0de2255cb4512ea2b821bec37d16e10a765b682c1053912a614e8b6c892f168c5bc4495929e2652249ca650dd21cca248c337066209da247c18709e1123615b87a50fc21e82245c29d17ae0a5a244c413081e09ea243cb6d0c0e08b40e3829289071264240c5d70b3d11fe53b8a7d170911be502846e88fb0ee41dd827688f708d44ec846f941209fa235cb6b0bae02741234463826a) (ReplayFast.packedGroup 6 0x255c3d7827e846f1ae411b855c8fa31ebc37d47cf92a21baa3e0c8f30fca23b2105c0d50f81081e103820b09111f363f28af515d11f2e17482e281a7010406981a90d8901de18a82e280eb01dc03a859e8f931b5c476822512362daa3e3cb790bb2167c3e2c22b045209da100c4a1093e09da0fec1fd040209ea3e1c0e108d210fa3e0c2b9054a069c14f426184c22dda2c4c58916e91efe02181c30d891ef63de8a6108b62dca3deca6716dd1ede7a68f4f0a063ccc78a8f1e8f6b2dcc52d855e8f672db43eb88f30d251e9e5bb85e1030a13c23d0cf9b1f590fce7c78f6b07e51e7e7a28f568f3b3c6c79a479b9e363cba3cccef31e111d267648edc87973b24771435186a20f2a332ce251c75187e7128e408c3b37e470746199bf238521f7c3ef1bcd0b6e16d8dc28c2736ac6e1461185b636f2307cdab1b7918262ff861f1c4d17fe2ff861d1c2117fe2ff86191bf517fe1f786111bd10fbe1e383ef1ba50f1e16d83c71b7d0c6e156801308560c6a16dc3a505b636b201bc00f001a0a340308491006d021e15680cf011a088c043457990aa085433243018af20c02290c6130a41099e309826685bf0b7c3a442fd85be34dc17e86091a9d0e9616f83a50bfe34e2168c2d10c1d1886310860e8f2f3ee47e447959f6e3f223c9cfb91f8d1e467db8fc68f1b3e547d347859f2a3e923c1cf6307f11e0679e8f528eff3cec7a9477d9e7a3d423bdcf3b1ea11da67888f288ecf3c4c79347659dd23bfa3b1ceeb1dfd1d867758f008ebf0c8c76a43219c8e0c823aece4906411d6670e8e308eaf386c71847539c3a38ca3a8cdef1c091d3e6f88e068017002c6ef474b801637723a4cd3707490b7e3a482df1a1d1d266858d22871b40641c643f5a02e0e321e8d01920390f1680b901c819b03346e3434f819a3712005c0cd00163722177c34f1b5d03363a483c507ea0f4406682ef1aed1d261a78db28cff0d3c6d8438da0360e32261d00d0985183e7fd860e8c8f3fdc33f42d19faa0b42310cfd305a10fee7e883fa8c2f3f3c1fd43f99ee20fe21fbcf6f07ed13867b684e10c2e3de2270c4e11f090c8e74b832287e33a541f843cf9d220f3a1e5ce8d07950c8672d8320877f39641df43639caa0d8a1a8ce5106a1187e706861d9bee18666f286119b9e0fbe6dd83c785b636a21d2cd4d05f90b6e30482db07de0f1c6b78d4b07490b6e16d8d9a8c1334d42ffcd0b1a3d0bd664f82f487fb327417a438d87fa0e343049026871b0e3481743fd87fa17fc30490248bff0e3481642d185a23fa43088fde85a30b447f943fb87f63f9c3088fdc87f70b447f843f987f2185c7be43f989c23e221fbc3f70c2e3dea1fbc4e11f0d0fce1f986171eed0fce2708f8286470fcc1fb83231d490fde30e8eb287e7186476043f187e20fcc1918ea287e7187475843f18c323afa1e7c3cf07e20c8c75043f18c3a3aba1e7c6191d790f2e1e583cf06463a7a1e7c61d1d590f2e30c8eba86430c841e586471cd10f2e30f8e76877f0fec1df86471ccd0efe30f8e7486c70fe41b186471cc90d8e30f8e7286a30fdc1a886471cc50d4630f8e70869f0d3c1f980cd1ae60f3a1a7c2db1b3d0bf617e83f107960efc6b842fd85b6367217ac3630bfe0bd41a882fd069e1882321c7b716d100fe35e80a50d6a00fa21bcb790baa10da1d6cf3f1e820eb4321474596da06cc312463d96da247c31e463b96ee175431d474395ca15cc5b845e9800217a22f3cb671096179a3a0c2ad018a0274043473f96ce2bd43da880c8b9b0a342e644fb96ee2c4425c84fa8a0b0adc2824725855a02840434167856e06e40c18166898f0ab42634231844a08c2193c32716cd0ede5bc83b70881120e2418b78880f10145f484068e271bf443683248e1f10245d584028b5329246168a5085332db428c8bcd0531169e5b48899183a225a2d1cb790b4e2fdc2d144b196f216a45eb85a2825f12c409740c3857e030a385c5a716f1167e2cf8b788e1316a45bc44f189e22dda383c8ad16d51c164548b6a8e0322545b446fb91262da237cc89916d11bce4558b6a8ddf229c5b543e587ca2dca375c001129118565558b7485ab0b5430a46df91ce2db236bc8e316d91b5615f86d48da7276c5b946d193ae2dca0c5c18903150b8e00082e28d9f27645b946cd933a2dba365c99b16dd1b2615b816687cf0f9c5b943e987d22dca1f6c3ed16e51216166848487d70fac5b946c7855a021a1aac35516dd1b16146803686a70d4c5b7432f800a0cba279c4f316ed1b0e27d8b7689f313e45bb44f789ee2dda0f1c1e316cd01f6001807c83c307845b346c1856e1e82124c24916d5092e1258b6a849b09345b5437786ee2dc21aec35d16dd0d6e1ad8b6e86af0d5c5b746bf955a2dd235ccaaf16e91ace4058b668d5f20345b346ad900e2d9a34ecab116e91a664ca8b6e8d2f0b545a7469593322dba1bfc37f16e10dd61ba8b708d2723a45b6469191222da233ecaa716e916862d08b788cc70a645b6429b85362db2245c48b16d9186e15686988a1f23ac5b6450991ca2db21e1c8e116d90026004861a86cf14242878b8285e72d9c3ed8afb10150b5e15b8871044a1e843dd8b6a80a32dd458285890ab9013e028804f16de198c5b340cd878603346a8815f1a8e35246a987751a6634dc69082f31a0e038c68440cd8cfa))) (q (q (ReplayFast.packedGroup 6 0xff44a586751dfa3c3c77b88948ebf0ff4446467f92961e0a1f9c67512960fca270c94b09c11986330867e86a3228c1a843cf91460f3a1f8c8a307e10d3e451875e85eb19841a742ef8cc20bba16dc2f50cc20b6a066c661019917fe33082f50bfd184617a86610c21182617a86610c1238ea1f7c66105ea0fba1e3c66105ea0f1a1d2c66105ea0e920afc66105ea057a3a8c00b0ea11d3e005874e8c430ff431042d187fa0b421fdc3fd07f5185e1fe86168f1b19d43c647858cea1e121fbc94b07ed0fe64a58f6507f1271e33a8f90938b19d47c949c38dc21b9413c49b7830a1b224d9c31507fd26be47a8994934f06e40de82768c7f18fc5b649a5830e093236cc6d90fea20124cec1c7039209da4cdc6451be637f24c9caeb15e22e122f3cb670bce195c42589929197233c465827e933322dc17d4997930212145c14995923e1fc447649939866164a475ca5f11d50cfe3a18b7686730ce419f827693232db40d686248eeb35243ba8d4685fb2dcc78b850305f926367e28fab1f5d262e48186ac93133eec2ba8fbc930f2db415d80c90cc511fe7dd8fbd156e2aec23f498585ea19841e386830a75260e52f86e7149126061c28387170525be20b830d06fd25b676c8b711df63bf44b5c38b1dc225a67618ecc92cf3bdc77c838b1d861d224b2c4c30c8e13344a449618dde310c320486990d22da24afc51716ed2576233839b07fd253e23a8374928f2bcc573474b92a61572005c6610e96253c6dc88ad128e002a4a7c34f001522b61028da48ceb3e2c3fe8f8c8cc335ac5ba86431ad90ff633a8b7085eb198417a865f07f919865b388ad05ea19841fe48ad96de0ff402982f49147228c4568b6e92973da40b98f669293407c1c6494785de0332428c85116e51bc637886b70c3522c65b680c9058222c24a2c0c90362245a4a1c1b30fff159c29c46f58dea19bc3ff49418afe12b249fc6831b4d24f65bb83171277159c27849398556174c34849378362243202bca250b7d009602b80250d890dce1b98b768aeb2afc55e827e88bb15d42b48ae088a7114c22e8b82838306fc0e08ade926b1ef422485a8898b2db406484c48a0f2dc418b8506926709e4181892e926311d453f84089017202c5ba492f8dea19bc1b0492d861e103c387423b96ea2dbc4ab86cd047619f216bc2790f520c0c5b482790b2a0b5a495c449087d24a65ba87af12a21572493c31708ce1022491c6f10dea09e2179cb6710961f6c179487f90fe2daa48bc061121924565978708921b010436248fb96ea2dbc13f87d312ae08ec36648538ede1964429877398321cd23b8c7710ee62e121a6cb73069a23ae355855e91d3306c28d48e391c630643e848e78ad214e2263c6b7098d2396481865d09691f465b488b50fa1238e5b488b50f5e176a470cb0716e9237e5b38b050f6212ba10cc67904321a6246ec6610cba1b140d88b6683b31a440ec87008ef30c4c171445b95e62dba0b9c17314ea116c5b7417394e62dca04ac17702e61cc2044c09501111dde3bc8777170922567868f251e6e22521c7c38f04f5211e423827e85fb3c7c7998f4885bf2da437d8c310e01057e16f815f05f9174e15285d316d1236e77b88d99d9a3b8246bcfbb157e3ef2102cdcb040a373246acf3f084a3d02469c5e1062e0ffc5fd840a91a32ddc1ca8be709f1225e7ce8fae8d67225c35948cd9b9621746e648c99bea37f2463c2c1052d154e79f85531e81067e28d819f0abd230e1a4834304ed2306110822304ed22f615982969167025c06148b196da0a940d38296915f372c42a8dcc915b3a1c2648e88912b1e043db87831ebe1e141fb8894915322cc454426184c22dda2e9c7b116cd095e1528b670556174c5b441e983d2095c5c24261862a09820eec1dd0bb515be161856f001122ae1608126915322e45c248a79e6e3d32452c9e70d9d022604486c691473a1c17c8e8891432db416081bf0525034e03180d289770aec25d489f916e1bea44ec6ad02e21aba44cc62715bd0bce17988979862164a44ac7911f262234449cfa1111f3ecc7e14427884e09ea446c6210c2e130c32383c5099a0fd2262cb6d054a131243bc22516d621dc6118230911722dc13f4889916e1b52443c2c3170522161a483430c451f563ea87d904f1220e6fe8e1291031a8c30d487f916e1ad4379482d96de196433c882d02ee306439c487d8d3e186a43dc55d03ba1a7243ccb6d05262f2c331418f8cb619e40c785928c9f193c1b0487796d61ee445a870690eb079c0e8870690e72dbc579887192b6216634c81730d9914065b9847b08de1aa428048538cb21dbc39c485188de09fc4aa86d2846308941188b6a908b2dcc4ad8b250abd20f65b7865d160a1a6241ac7db0fee18945b3483196da0a8c158848a84631ee4118480791f2201a417cb730d521ed2416c17702e61cd20cec691033a176a413c76d104b1a9439b451d91e61472411c59f0bb22daa17cc34d05f22dca407cb6f0a9201341aa480d84f21fbc1b0480b8f5e2afc33e420b844a082a404c8f3100f1f5c4764245848a2e12402c65306c11fbe3f787eb04f1200e0d78276900311a4065843e8fc71f8c3ef82788fff19541b047fd96f2128e2518b768fcf2dcc3518b250f691f765ba8b2512b61852282c7df0a091ed65b9895b0f691f4e5ba869d0d72) (ReplayFast.packedGroup 6 0x254441e420d83362c9a104c209041a1222251c47514fe1224203429b96da14645db829a86e72ddc2ea84a306e51d6657a88988ea71d643a98e1f1c42385c7058bd91c11261e30384a70b3d1cd64be8ade83371cd40cd873284d308944c3424584d209124e2c50903c62de24d6c47507fe0c445b8478d9dda3bbc1c589ad16dd1e164ba8b0a87f30fe43c643cf87f21e121b1c363079d0bd617a8dd8914703346ed478d938a1e321f8c9c51f450c8e1f888a306463b5a594c3f11da5216e1f88ed087ef3d841fb485781ca2ca21d6c50316e6154c42d885707592a8e5bb85738ae62dc2485c90b16d11f2643787e511e61f22544c5951665277600a8b308f3f05343cf44f9804213e24d7c6db135d21de1138876911b29bc5a546f98df22da23ecc88d16d91e0e0b489dc8deb2db448f87828ba71f6437a42ab854a0aac2e986ae922f031c48b49d596ee2dc418b857309e1238e15282ab0ba61ab241ac8e316d1208e3f888348417182c10547bf96f221bc431882286830d043df462b8c562dba31ccb770bae18e2334c66916dd0c6e006831a8b7b16242de46d9868a2ce224dc9790db10e5e02f83968753127c1d4433b8676126c4ea4a858cde2a1249bcfbb1f7a172c544472595462db21d8c0d1126d088e11180e507621c923efc86b0f4a1f7c36045b583c616d42d242ff85f22d7417f46138cc2184a5afc2c71236122a5adca5f0dba29325acc39b124d2aa64338aa8962f2c5c5b54b57858e0aec4b0c96116d52d564be897b04f12d4e57d821896a3256c579869885af0b5c5b440ed81da2e0a5a7c49b093a09da5a6c0d90d8d2d2e3558b4992b62c944ef4b478f4a1a4259ec49916ed2cee4ad8b6e9673126c3bc4b379ebe0fda59ac0630d892cce13c83030f76219458f4b3184021de2597cb6f15f6197434c4b2981ce09da593c21904fd2c8e5b3865113992c7e3d486c08db319bc36c4b1d93020d7258ccb790c16169258bc2bb049d1e8e59186968df31e8c45a86f895a7078c30588ea92732da45698690920f2da448387b115a624e2574cae916e92aa63518aa8962b11b421f441994be1062589c0d901ba09da588c5950b6d19fe33f8784872f031c0d4890c87270e4c1cb8b8287df0f1c1f7853b040a36e2098ca5f149904b60968ba10261271e7a484e1938e3d6c2704ab7956e3ef2423c84b108d2c2e5b7897f06ba26045b84b0983ca09fa0a1cd491a8e050a57fcb031492297c57f4b07963e1a5a1cbceed072e3bba3cfc59512a61baa1c9ceef1dda0e4c5b84397872e2dc21f9c79f07e52c0e4de839f16e52c064bd84f495ff0e7c5b94a1b943600e64bb80388c1b2de42d08bf50e15078e3068b4916d907865b381e3173a0782382cb6d0786309c34946f38de630dc3824afd955a09e44bd8a4695f3219c35d887c8ddb1bb4684815f1a661dd40648d1d07492bbe371869f10ce2aa2576c1ad036209da574c7b115ea1572569cc430b752b3e05e827a95972dac70486711593384c714498b96ce19744c54949869e390c3b283bf09ca0fc43bd8ed10cfe3b943c28efb0f223c3c3108f2309863cdc4a48f4d099a3d7c32383f7158b185c449c9c5112522567d9889494331bb450c4ac194b62dba475ca511852291a459c8eb16e513e623188b2816f13c405b84f895632da445a82de955f2c34587862e955b26fc4e08278955725ec4df8a489553270435d861a87530ea4553c2e906621de2552c1c9001a0d040218a94827304e409d836708c5191671786451c12384a551c29b17660a4a54dcb7106f62f941bc44db81ba1b1226cc4d909b60ffa54ac2770b021b12547c7d90ca20d82544c51317052a1e52f8a48950b1f642e64a8396d617842c14a8181b229d253dce1f1196388210dcb6f06b22f7c1ab4217842e086c5c14a75813e1b1a062c0c5018e09da22ac455170529ce7af8fb307ee29c64e28fa094db0c5c3874a6b81460fb2533c8f716021a5a530cbdf07d129560c288d0947f1a9c13f4a3b8a2a2dda51bc6ff0dfa09e23f1c127176204a2264cb6d0dfe1f8a201c8f30d210fb62028be508050be617c84c916dd0e465b983ed174a0f9a05cc0b9072209ea166c2cd17091f8e09f811b0fc62db2267c067099d28d602d812e9467105c1ac4a2d91ea1aac3994a2b8aea000c13d4a2980b609ea3f1c8f30fc61b5a513c003083e09ea511c04d03b515965b783350ac9035e06b8b829443060c2784a1f943e09fa29acb7314b614d2042cb7702f21b24042839484932dac1268ba90491287602d812a94371ba450cca65149125c65b78459101d1f3e4b887ce942f085c10d82dc941b0b1c48c8a0c942b2bcc47d4a0d941a2daa508c9710dd528065008b6c941b028c12344938cba124a500c9190f6527760bc81af0d91190e3218b74925724ac01580b504f508e63668859047121a65b7895b15e61b344398239847209fa113c869044e2daa495c135013204b2220cb79044a110210ec39b01aa119c49542159b96373410a821d04f5276e23980a307fd16163b6858493b3299452549d7827204ec5c149d5873a0c543e549d3818209ea4e6cb670f622bd4356498d923e20224a5c2c712320932474cb7512a20142214c7bd08ea10a452848959f86185c323488d8d2630bc287479796e623a436843fd87fa3ed43cb898d11191e0e36d850e8ceb)) (q (ReplayFast.packedGroup 6 0x14bc29187ff16ed289e6dc8a2698bf05bc39b4c5d8c3a1992628c6ab05ef2c9417b48db9db22dc45b78ec50716236a3f6c7ed0f762eaa627cb790baa01dc626c6230b3d289e3088a26989311bc353857a908b1aac4224c478b5a09ea621c8d504f63cfc20f8f40944f14ec49f83ee92cf3b645b88ecf1dc2259a2a9cf3f1e822354513855294a7281451f40578d4e015a42ac85510ba09fa0bacb5514fe294a0b8ce1f1c5105ae0b5873902ca05c441f416b82d605d441f4c3d8dce194c3994851916e22d44284af98dc62be261dcb251069131e43384c6981b254c45948bd96da0a8445e435996de0114362836906b130062818f1497db10cc2f446478c8e1332076cb0918a62df2074c35506b203a40764b7d94be26c45adc6dd14fe293a584c9b114fe2d6a3b3cc0d18011c065be87010ecd25265be870112910ff638083f107fa2c221f7cc0d17da0fba190cb7d0e020c8233acb7d0e0219d24c2cc0d17da26123afc7010ebd1e665be87988ed32df43b444e596fa139216dcbed05b517fe5f68c0d0bfd18465f686108c132fb46068608878f2fb41e3415f97da057a29dcc0d0a751d466068750801730340058def1c0d130e38084c2899b1c042664c3996fa3c32619cc0d1bd930c66068dea985b2df4787484594de21125eacb790e122f542d041d983b211ea25bc235096d2c765858b1c9857080c112868c911722d44454c2994be2d0c3748a48984f011401b4c25808a037c01b4c2196861ba4476480f96de113440749658e020b444b24a0d94760afc2ba46338c662832395c72b0d31307e57a87e515bd288e5798b6f11c22bd45118b668c3f187430f836298371dd45b44c1791c22b7a60acbeb06a5304606080a704f51d3e48d88630f8111c6238800882f3256c5ed416982f205a4364470196ee401c2f190088d9730346f6874e899f38643224209899e2dc2103c20704120b720eec1e703b916b645d825f16d505de5b785ad02ee314436544b78d2212dc3804c0f96e626c452f86ce981b37841018de293372dac7058e171335302e0a4812897833ebc7a48bc09813012c1c4821a900729c47d944fd95f613f20dbc1b71005300e52f89de8cbf19941a840538cbe014c5b3408781420e84043479b96da0aec589887887e71e6c1f94c0197da1a0c5b3821502860fba5ffce1f04b638825fec25f1be638846fe8ac897f72db415d80e110f12fde15d81b3054a0324303829e97b31ba45ec46eb84f22ab43754bf58bb219ea5f8cbed022e042c6998d47078d0e961d28bed9a0e342407142279bfe384c5d34203844e080c5b644ff8bb213fa5f4c2eb0b512e6e0518b9a97cb216c7724be396e629bc35585be942326fc5084ac5966e2b124b9c97312f209e25f0c0a107fd2f7e5ba8af30d392f761e484088eeb21ac43682788da32dcc2df8c570da10e961d2815f0eea34ca5edcb7314b6146a5ecc8f90a11174e4bb85d297a72b946298ae294432ddc1008317144106be1008166806706dc0d7847c805f00bc01983589617110c5854bd18dce20125e6c3170bc2276a203c4130132101a5e5cb6d11ea1a325e4c64312712f160518bbe97870d8c7148e3e978313847ce4bbf87fe2fc420042fd85fa13820a0c385028212125a5c489125a101404c827a9667190c0ed43bf94be0efa451c67716650efe35589de86c7228c1b1432191461d4c70c83211c5a0d3c7218765077e139442d877b1dca19fc77d87911e1e2d2c3af435191460d425dec8a3077d1d76451875c9773228c1904bb58c462de25c4cb7304f6122417883ea84432a0c1108b6a91c323845c48b6e860f0c1c171429396da0ae41494bb396ee0c5c31d808309e10b562d982d487470e8c4de8b729293228c70187531c2e0c84464894880d7102403583fe8737111c1cd843e976329bc32e87328ecf3b347738baf0ec23c3c3b38f230ef63cdc33f8f4d0f222cdc449875e975f3b9c4b648ab80ce22aa5d6c6db11ea23b25d5ca8d163d232671686450ce223225d4c06705cd28ee51d895f04f5232e4658b6890c3372c4308dcc974f38ac6f9861c96133e5c7ce4a2b92be28aa500c89d16121aba2a5c54b11c22dba28ec86316da24645008c2f0a392e967768eef05b20e3a5d1c90b053528fe51f8b72945728ec515408196d60aec1258081048d24ee5bb893b0ace2e7e04186c2964f238c14d4a3f947e11ea502cb73140a2c9a5cdc2bb048d24ee49d8b76973301b41254b97812e04b25cac017002210ca19fc567067d0dee5b8837f17420dea5c9ceed0afe3bba5c8cb710ae2019c1ba4b8d971a2dda5c7caa30a462b925c6c571091d2e2e20b8b6e9713156c5ba8af516cd2e1e0d8803697030a945b38b25120d228e726890b1c95033645180cd16fe3702066c0cd1bb12dfe6e58dcd17a236e25becf051e060e8c4de8b7296f71b944024b658dc60c92382c7f10e092d8e6298a4c86130c24171448f96ee175c247486f836e245a062c0c5063518565ba861518961ae2101c86f16d107fe10181ff17052d86350861a872b004c0078b770402175c0c2839496bb2b9c61d8adc96973c8c7e18f371f663d3459b8a70840b369c3098b671baa375c1028db90c1d2a1e1758a8696730e7c5818a8716e512ee25d8b6c9667076413f4b319e923d2c3368f2b0f352c9e4ac87969617112c5c1489996de) (ReplayFast.packedGroup 6 0x1b2c3a98bb906462dbc1c587630ed2288c62e8ee70d560c5c7aa8fab0baa3cac7e58ff51912369c17780cd0d9630cc70087531c6e2ee470b8e2d1c862ef41918ec510b62dbc1c587631d9a2ebc616876914be0c5c7aa85d516da3cac5b38fcb0dba236c5278c3908ea3c9479b87810f6e2cdc1fc83fd09c20d0466c83510cca18743b38c271966323c1168cb6991334cc2398cb30ece0b8c30e84e30cca3eec1a883cb0cea3e5a62ecda705de03343658c331be638043a98e3717722da45b586711c12385c7168e43177a0c8c762885b16de0e2c3b18d1d074a08146188dfd159638fc1b18ecd175e30b43b48ff516d619c46d382ef019a30cc7008e091c2e38b47218bbd1d8a216c68e83a5040a30c46fe8acb1c7e0d8c7668baf185a236c61c8f251e563cdc3c087b71eaa2cdc1fc86ab1f960ff45ba84e119e20d042638cd91a660d443b38c5c9447297c18b8b6f0baa078c2398a2316de107c5ba4a23930629243718c27196632dc15b827916ea109652f86ab164a254c45989df073e339220fc97f08e62f5c52f86ab062e17545928cf1055a219c5b280a5184e2efc4d984010d9e0214212841f0b61135e5bb8b6d16ce135c0d8847309d5135e5bb849f16da12845b48df31f56135c2c08b6716de32245b48df316ee3eac26b8b6b16de2db45b38aa303c60a945b48b75164a1ff46778cf115ce1b243218a2299130a5401b44d79b4e0bbc06686cb186638043a98e3717722dac3388e091c2e38b47218bbd064634741d28205186237f45658e3f06c638dc3388e171c5a390c5de8ec510b62dbc1c587631d9a2ebc61687691f2e135c7dd8f551f96322c7cb84d71f763d547e581e31fea322446d8c3899173fd476c8c8a99e325f44bd8a8899df0ab41008c2688bf2dbc026845f0ab20d7a652caed05352d260a38ca48d932da43558a5f12721c3452443718d5617544228b49073e2fe453642e386e20ecc19882e286e32da435585d516da2bb46138cb70c461b24222829b0c860dc25c3cb6d019201345c38cb7045a2642613c0dd184d33b6160829e988301a41d846df98821b7a675c8f5198a3106620850e96c32d8413c4ce985962e92673c6711c1533965fc840899c72c945ba4ce1814a1342623c7131326330a462c8c50da9096e70f8e2104b6311a66bce0b1c522e9c66b8a7a991f34cc5d18c8e99bf0d44332825f9c3e388453d825f04b6192266ece1f1c42097c12d841699b70fc47d94c7b88ce0ccc63d442f96de10e42178c3706aa014c3994371921624e2057c2bb0bb202bc196806106e210cc4ed4cbb91fe24e2295c6e30dce14aa3b3cd1d1b4e32ec29d80050ecd33667628b6f16e23b641c58c7099af233429d4c8f8dba323c5274c5f98be1cca66ac3a5098a3472668cb6d01aa1892651c7fd19a132862ca8ca088d3296c4ba8a48884711a4651441b9e7e3d0420d84231705245e1d289171a39334e1a4894489530acc2544cd1928e2dd2667c46909d533360d881ad065232f45764ccb9e9a3c7c59b8f3307f2271c1fe4cc99c862ef2663cfbb14763ef2662c86311ea1b7a275c5d509d632cc1004c3796de013461b4cc389ea165457249b38baa09dc21989b2959f01ac01ac035159d33066ea8c3086bf0d7c1aa4c5b95c2316c56e4cbf8b2a0c0c5724cbd867201da65dcd1d1b4e2d9c29d83ef115e17da65cc8e116222dd265bc491195932d62a989c699670ed46514cb1813210942004caf8af237325f0c3b517c11bc635186f0995b10cc4ee827699573bdc61c4ca985920cb21afc35f06a5329e307853a912b019403883ec899b078c795839f1e2a3fd479186211e6e130c7a683d1166e0e34538889509990d665b7833706b11c0642d83630e0111565b7898108a932963718a8688ab11541ae46f190ce1bc2621cf3f1e82310c211841b042d328e04f83fe99432b8c6208ae68347068c4ef4bf19a3a2fc264fc53b1bfd327629d861c8f1b3bb4777878d13522e1264dc8e115c132667678ee0992f187432f4c959e66324e77b8c9198723c7a4b3c96718712f7e4ad8bde991f1d3439b40af8bb22c4c05183b318fa02bc1ff4c8d9b96373410a82bf10a9322e7958e171192390c5de885b1c2638a43b18ee51c7e3bec1b18c2d1d9a1da47708674973b38fc5ce470592321c12644cf2b1e4a31fa643ce3f06c50cbe13d8417065d321629d8dff1c25274e204806b13a5320e18883fe9903028c0404c7f9e6e1e043db867f12cb2cdc3c88a711f663f0c30b896486bb0d745b74c7d86220b8a18cc3190f3d2c765b78333163930060358416973b0d8c598c8db18710d761ae8b9d06b5223e3c88a71111e1d7a506cfbb141a3ef21a0cf211e662cc46008f4880bf017c063834097db2fb413b4037808600da63dc3af089a035421f4c7981461f8a31fc91f0c7e31142844c7796ea31d64ad8af3164a1572639c38b1d8531c63a48798920b241434b4c6f90ca219c13c4c3796de11341aa460396d22c9430145ad9c3e16b4710483f986e20fa5cdcb9b16d520061d7844d10011eee3dd86c083af2d9c32e8afb03ad31b65b68c6b8eea2f2a634cb43123223b2633cb6d16861f9436b4c6398c62da259cc3af167131964eb82e698c72c94630c7b1127112ee07084ba8a632d9c42586570b2514be10182250dad14ae5448b688a472dc4298852d0a56)))) (q (q (q (ReplayFast.packedGroup 6 0x297c20c8a4908ea25fc31e8359010a06141238113012e15421acc0d9196d0b4e5b48b6715462ddc3fe835916de0ccc5b6860b0942127c42b8a5f10f22dd427484ed0ac215b403b8b250d5618f42a182b3040211f43f68aef132e2c545aa8bd3088e2c2c62d88b30af60b4c5a08aa1140632ec4c9435996d22ddc5b78b6716da13b42a1849f06b212845898879056618f41008b7509d215842b680770fda0ab45b784330b4a300c2d983dd0b5e0f541f14c038d56297c59288b30af6254c4f48514932f2c945b6887905660ab431e87f7060614644a982a711660efc2158a0b0b4a16bc1ee83e387c62e0c36384650222265a1accb7700ee2db45b38c0306b22da2601cb6d16ee13b45b78b670a872dac15d863d08d608021acc1e316ea127c25087fd15461fb4589835916ea1fb45928b6f0c7a08041568b5506061e7c4a9877886b3150c3c18b5506b20ab4100477995a61aac4f18c0287730ee43bc4b4984fe11bc36a4a21845a188c23e87788027004c0078a20835f08b400981ae818b004c00a80c4954b046c5a4475d8022003c55243238eba0c8a5dccbb906450d3e3ae834e89872ee41a743d189860f421e2c4c307891da66168768981330b47924c01985a3c8a17ac2f5186503360668c32977b39145de4bfd9bae30c22f1c5e316ed25260058948884703242114987930e2de2499cb551265112e2258b6c97f333145b64927924e2db231fc63f16d92fde6048b6e97eb2fd45b54bd1844a2fda27fc4ff16f12e3e5b8847500ce0de2134c26916d91e7e09f879e93bb00444ee49ad94fe26b227cc01f09f102be0578b6c8de326ec37846df8dbe2db23f6c8650fd9131e34f84c6806f031c01b4845908a2dca5b1c97717a105de0b781768f0723845c7451d8a3a2db224ec49d0f052be60388c108c7b06c4613435983620d621a8c63d06a128d648c86de8e03390c71f8bbd0e01220609b8a3488470a94211464f8cd6193a17bc2f716d11aee35d888095ef06a40d282768c1318241a849658cfe3d344b24acf9c6a321a541c91911db218c4764363848e0194126422786c6089a528cb251409288e11282bb0c69249e4318cea91b72dd4579895b0ab922c653f84ea8f871b8c373827886d70dac1b681268c6729bc57b86328f4711bc446475f8a761862386c3bb07721b2e5768294877f2c941df466589d61994569468f96da0aec11288788ceb2be454446658dc62d5231ecdf30c1118ce48487a28b57296c4ba8a508b332db4305859882eb297c36e81748b3308945fd4553866231f228acb5504f21b9c52744eb96c6293a22fc45f18b5135e5a1863c840b081461844cd9df230e222fcaf30ff21fec4b98ca0815f1b6c48d8cc480ef01dc5a18b79015e2dd2225c6db0c7d02be5b48b7700ee02bc5b883af0baa2a8c18b846707fe1fc40528c5b08961c4c678444b96d62f32221c60b18f502be0578b6900ee10965a186e9185225f44bd8c6a815f02bc5b8442395da1a3a057cb77084601dc5b48c2912fe25f44bd8b790eea08943f885e1168623d423989af184218cc057442380ee2da420e8b6a883f1bf45aa441d90c623d437483ad8fe231a21b1cce71c5101de03b8b7886a72b3c20442e39f2e2dac41a8b690ce2369c17780cd186637cc7008e091c2e38b47218bbd1d8a216c5b786cb0ea62ee41918fab16ce2dc476c857107163b946dc87631df637042728c2d05c63c8c7dd8fbd1e6e2af428a85170f0232342a9867f1baa3d346188b371bfa0ff456584e11c7e3d241b18f3311b632421a0c31718010c661d288b11a390b8e5b58df316d22dd47cb88351dca3bec6168f231e6e1e0433a867f1dc21e44766875f06c63f0c71f8fb3159629c46fe8b3718623d346ea83ad1b99041e025835280ef2d9c5bb810716e20ebc2ea892700ee2da41718b7480ef0ebc2ea8927062e2db43058b6f0666038421187c30896110c03b85d5075e0c5c211849f199e2bb4612407780ee333445e8c270ce6188c07985aa85c721145fc888c820f041c5bb8b6916e20d045ba410786322dbc5b68107044a2ddc2ea8b6716e20c5c05182bb08e62f3465988790766037458984eb030a0b8c54143718a7600145fe821486332dbc5b68107044a2ddc2ea8b6916ce2dc418b847317c2028c15d8bcd076616645768b75184e10cc541841f063105266a481491a8d041e5ba810716d22ddc5b8834194b60dc2083c10716e10c665b48a5f16da078c5698983149211d429583190849041e5b78b7716da2d9c08381ad036232dc18b85d508e632ca083cb7716de2d9c1a08107083911560f18436883b0c5c2ea8b8703b711cc659410796de0d045b684d71b4e0bbc06686cb186637cc70087531c6e2ee45b48b6b0ce2382470b8e2d1c862ef41918ec510b60e2c3b181e303b62db45eb8b6708be0a945bb8b6f071615b42b083171eaa3eac2ea8b691e563f2c4bf8ed91dca3bec616876916ea3e5c5928cf1055a1a8c43387d108e6309c0648cb7091605a4159855308aa1dec083867f126e1e44266840900d610720edcb67009a0a945b486ab14be260c52486e30e1a32e40ed864319c624e220ec41d0b610d065bb857109ae36e46d38d1d074a183c5b38b6916da2dac71b8df3040a30c46fe8acb1c7e0d8c33882ef019a30cc7008e091c2e38b47218bbd1d8a216c7668baf185a) (ReplayFast.packedGroup 6 0x279c169416b82de2d0c0b544ed96d221ac47a8c508777057c69988f50de90da615281a719d90d960af860e82d70da40b58b67005e0d945b843399df630020b5c16f16862dc40b5836916de2db4116822f06722ddc5b3857d0c7a28820b5c16b16e107661d781d88773027436342d388de1ee44b0416b86d211b45bb857116de0ccc2b0856d02de2a8c03b802f16ce29145a18a2f16da2fec16980e116d60ee443c82c705662da45928aef0d5613b41d383bb14a222cc576895305360c0c485816b12721ebc51f44ed8b3e10fc2e28b0a86d30da45b8445594be2bbc28a436982de2d0c5bb8b6f16ce0da45b6802f08aa08bc5c3445582de2d0c017836916ce2db45b78b770afa18f4064899108a910960af841d81da34ca1dfcee51df61da43bd852c86d32dc403b8a5f02de2d0c5b68b771f9600bc5b385710afa2da459286ab077e1aac5928ec51b4e0bbc0668d1d074a184c6dc860f17fa380c0768d330ece37fc70c864500161d4c1a78b6f07162d0c71b8cc910b61d8c5b3867106d10efe5b585d70d1e0894240870b01c62fcc27589e9181d0da652f8e371d8a19b46f986191c52321c7668baf0ed22dbc5b6863d071638dc7aa8ed91dc232ac604877d06d2336432f861d1c12175c34782250902038c38584eb17e627a460743699fea3c8479c8f4d166e0fe41fe84e11e921e7478a85d5073e0ea4626416f82de0da455187f112ea316a0b7cb67005e2ddc0b7836916e22a8c1df8b6d01aa1074312888512ea328c1dc8295128910763fb868118b61ff4546897f12e62dc415683b915d90d965b680d516de11341b243b191161bea1b4cb6702de2ddc03b802f06d22da435588f505ee2dc447a8aa30fe2316c4bf83b1186e1e0c3fe8a8b0772270c5418b6b185612041dd842303a90ec65518c5b11ea109420e86e916aa2dac2ad852f055a127c211436996e22db45b7816f154601dc0178b6706d2113406a836486d32da45928b6716da0a94026826916d61fb45778b551306316c3648cb90fee2cca1b2c33306ba0d941b4843f07621c320b7cb7700ee00bc0b7854316da13b45b4454396d21aac47a82f7154613b43f8868118b62a2c4bc89c318d913b655183bf108a0e9c57984ed0fea25d46518b110a8608945778b6a8a8712045778b6a89db25d462d43bf88d225d437186e70b2a251a17bcb6910d60bda1b5c863175907662ea859e82df2dbc03b8aa316ee2d9c2a8816f16d21fc40ec84ed1546150c5b841d983aa316a0b7cb710aa20efc03b8aa316ee00bc5b387f118b6168c5518b6f06660ee431e8a5f0c462da435588f5164a1fc462d86e912f625f41b58a2d0d0e1dd45b5816f09020e9c0ec45a383aa2da22a8c5510afa2dc22a8c55116e115f65bb849f16da2dbc5b3863d0c460b4a2a8cb67077e01dc5518b77005e15b42b0859916d62db45b7863d06660ee431180e110f20acc5b487ed164a2bbc5aa8c5b0fee1fd4181829b1972254c1538b1d116617142d785a2877f2dbc03b8aa316ee00bc5b38b71077e15f42768543084a2da21dfcb7700ee2dc45b7802f16ce2db431e855116da297c5b486ab0c862da407186e30d1e2dac2958cf112a61e7c4f783be8c872924275897f13d2313c1cf857a8afb1ba42ad8b688a87127c3f8863d176a150c1b58b688ab71fc452f84eb14ee29f4524897d15562a8c20e88f50d561dd45b58c2b1842175c24089110e162fcc2bd8a0713ce311a2a8c49f176a0b4a296cee1180232ac79b8cca89d32da46f98671192d00be296802e89c73e5c3d044ab873e0b74202442f80b601f2214cc0918fd0f8e79c8f4c805f00bc5ba40d79db21d22017c0d7005e1fc45518af309550f761158358872b218c382437194b62f6c1b6cc1d0da50dae62d87ed19e225ec51b8aa881af00bc06b829116d210f4212435996d60b2423542819c162dac66b8371174d035e06b860b16ce00bc5b486ab1546078c52f87f111ea1ba42178c9b03ab1ba44be897b18d9074e0ab8151147d035e5b7802f16ee01dc0f18b6718522c243748b7112fa25ec20c81d316d62da447a8775084a30ac14782810bea18f45ba86ab16d625ec4be897f14be2dbc59280d705ee1a441008b550c862d944db89e704ee0ea436741d3883a2da2017c02f16e103ae6578dca805f2db43058aa303c600bc0758b7481f32f047df40eb92ea251c62d8a8b154a0c0a017c02f16d103a6576848a81573eec5158fbc805f2db45eb802e81531aac2af40859b9621546e6402f96ee0d645b78b6d16ce18f4042860b0bea0b4c2b08be70ada01dc52f802f16da0f745ba402f96d6175c15d802f072a0adc0d681850cca26dc245824d08ea02a40e981d501ee0d7c0748b8306da03ac097402f96d62dbc1b58b6b03c62f9c5518b6f196e0ab4235809d09c605fc127812d00da02ac20b835d01d619cc07c857d065e16c4017842911c225ec4be8cbf16e90dae1b5809d0921035e5b5856117ce15b45518b6f08d602741f184e302fe093c096804b00da02ac20b827b065e0d742be80d687c72dac5b782ad08d6027465f817f049e04b42ad806d14650f76577860b03c62c9467889830cea254c3bc879e86b32db430580ed00ed02165b4807716ee0b4c5f3808500ee038c5548b6d0c16078c52f8a4919e22dd2042cb6f16d6175c5b6827d01c60a2c30581e316ce)) (q (ReplayFast.packedGroup 6 0xc34301420f8d5e2dac16480670ad62ddc31c848f134a061c4d58313061a01940538359041d180e0328b0a841f06ec13d820f03f5077e5ba8b69164a1ec44798b430ad6180c0ce86a30c56077c3168607099216520efc89d03be09fc4ac874f0cf918ae5b488f316ea180c3518b6f12b6296c315474f96d22c940ce889d0aea18ea2aecb7515ea1d3c5b489c90aba21ac43689ca8abb2dd45b48b250f6215744ad8b6f12a608dc2e188f3033a2804316860718ce1f6451b882b0fbd272e5aa8c2893932dd45b48b250f6215744ad8b6f046e170c47986050c5a21c444e8a0116d6067435482c9040616ec46589a516ed1d3e5ba8af50e9e2dd45b48b250f6223cc2ae895313962724631860305ee2dac3ba8a3713da17ba3a7cb790e9e12645bb48ed923623b23a7cb4316d21bdc3a7868916d52d2637b874e968f02844d54ac187062b0259dc4e50ef52cce23a846d021d2c76226847d0c852c2e0d58ae383fa07ea56ec86f04ed21d60f385a110e928ce1658a32910f23cc3d886ae85630ac44434ac186160dfa4f1c9e3033d063e0c78b6e8c5318a413c4ab794be294a438cb7516d2318c3d88b250d52170c11b8a008a9b25fc19a8ac10a99169e4388b6e83bf2da43d586af03be169a1bcc05d06f12aa6289850d170525de2708c951e9125967668baf1dce30043b08f370ed21e044b2462996de25dc3144701869e1c0244ac89504f52a861298980953709ec20b805d070129d642781fa94a329fc37b868489271aac2494a3f807208e2510c86b168d0db6280846f06d906ee0e181ba94072ddc2ea8bb293db019c1648948921f243c349413b827612124f5c17d03f51e6655b8fba8c5718ac2ca40d781ae1e624f2cb770baa24f24f1cb6f18ae26ec17580390c5117462e8847093572dac2eb8187048d26965b585d713491b5e47987750dad267e6fe8ac9190d18b62a4862c932f184c3418cc080272ddc2ea8012932304d45cb494988e631e24a3c05d07122a6a0ddc1bb04ed22ce233843e844f37cc6fe822716d121560f18b7890a32c943d486ab11ea2242407c8f50dd21b5a3e7ce2917791cae537872a8f4332f413b47838ffa2b723bcc15f015e34ca3b1c7f1077511560a987af08a9025637280948e8331545f1470d9df61da234cc65f0ce22da22b9cb3b0d3101de03b8b768a4733c462d407796d601dc291886316d1148e5b58b690dea01da15fcba5057e2e4a171cfbd129101de5bc80770a460b8c0cb81e316e2159c2b98b7513720c0c5b58c5b19e22da2291c2e3040601dc5bc89bd16e2065c4d889b90baa167c5ba85d517ce2dac5b48a89051a08040ed42e380ee148c1718b750ae628e44dc89bb147a0c0c62d42e396ea2de403b89b913760c0c291857316d60b8c0f18c5b19e22da2171cb6916e22de403b89b10baa3fd44dc8b6d0e1a2dbc4dd83031e563d542918fcb137a38dc2b98b6b164a2a24678828d18b62cfc5a08741093e188c2d287631e2a0b8a3b1c3d514d91d062ea859f189e08bc11684908e1b01dc5bc8b6d0ae626e44dd870d03c6181c181897518b62dd2386cb7900ee17544dd89b9137a2db42b9852306062dd4579870d17a61ff42cf470d845a08bc16b895b15e60a342f68cb716e11c2e6fe8aca8e0b21445a446f592321fc4364407796f201dc5ba46cf93862f2a274ce0909d22daa1e8c6b109a10e361e8838c8d9323d461043698c460da21ddc3bb16d91a06101859e8ceb16245ea4665842209ea0cfc19f0472146a322c20310690fde7a483f686d303241b440778a4601da321c0cb162918665948ee48c2b33a45c9422b84561d022e2c43314e9168e2538bec8b43308c26840db81b62c5201dcd490076351a2bec6a71412277a2adc1e50c2915463d4855c8a5f1624306452d90c6222c2d342278c32089a259c22b09050cf65b7833d101d1156431888b11350fd63d784b2878b0f141fa428196da218c48c850e82df17645f0407782de2d0c03b4171850205c20b5cacb190d02565378653145901de0b58b77005e2d9c03b8b6b16da08942eb868f01ba0364100859f0e162fcc4228b6880ef05ac0b7807716ee025422a8b6716da28bc52182030a5a14ba22ac455012a05ac5bb802f16ce33443fb8af3154625d457187fd03b1115604a816b02de01dc017845516cd150e60285a088ab29bc5798a43167e2d0422a8a4314de2db44ad8af301c221e42a18b6d01c22da442283a7088e0b4c5b845438bda2da44468aef0cea282443485950f9e1ee44f689eb16ad0b4e1998b14812b05ac0b78b7700ee00bc2a1802f00ee2ddc0b5816f18a602545b38b6d154614b45b682a504d203243318823058e0b4a2a1cc53012a296c5b38aa30a86080c297454396da0a940648af30536264441181b117a61ff421b452f96d22c944468835141221a2296cb69108a2dc428ac63d0752188a04aca5b18a62d0459f8b6d12b62bcc5b38455012a038c06c84eb16e22da4422888d0d56278c3cf8675187a17b448583a9194902565798b3f1682314c52d845516ce1a3c52d8c5312b62bcc5518879058e2da444686ab15de1fb41698ad50fee1fd4375829b13da27ac48589610f7211bc32c8095133d11564ad820316d22c9444686ab106a11bc32c899f1356025447f862e85a72da43f68aef111a2bcc5e98a8b0b2a14ac22a864f13ca) (ReplayFast.packedGroup 6 0x25965b98f170a0625925dec03914952ed65bb8567093218ea5d9c39f0912102a1bdc91f058e24641968b6a804700840118b71066a105c186856706f513562ea84d4825f195409748df96ce197446f4bb1909619ac4204a51968629423f1c0cd05ea0bbc3308db919aa3692068c7db0409010e06880430fc504162fe85d08207041408186730ba12e9e112870b96d237cc38547cd8b2a1f32359cb670fb6211c3594b65804e000c21345ab936216aa58ec2c712320a5a496c54912592c662f183c2925b0cd43ff461f96d63824338861e8f4717541cf892c812310ec3d1408b811602443634ac180b20b9a55fc5890e112ace5bc86230a8513460c484d08c0311dc3004961831225824f1cb7108e60c5c5c8457396de296c2b949b796ea1ec457a823692df25bc13d42ab95ea0aaa312cb6d15da18924dac4e10a063d222a1cb790a861692094c31708e6102a02ac5d901460b2405a812900aa09ea343c3a7089112de5b986e914be23d435584b70d0d265e164806703f5262e5b78b650d991e9e5bb83170f4d0c1e1d28306930b26141f78b668fbb0c5c11147ad8f5a2afc55941e796ea2da459287af0b76079c3ee4947921623d428c42f585ea372c06682ef1b4e36945e78dcc90a321ac42845878b1e161a43ac9e316e521c61998b1c90df21c45b347a186521e820bac9b102e91f8e00887e2901f2ddc5b5817f0492029c468418f831e2d9a395c72b16dd11560ad84548d9f1b3c5b641d598a607523e3c14f131513d608d84f48f7f074443a470795822dc2247c6db091d1bd64078b6c8de7251c5b846bb936a1aea259c4b316f107660ec8b788b43218c37a436b92360daa26bc4d716d90e561ca8b6c83a705640e9417982f22dca269c4a1045226da1e1cb7909a6167a1d5c6f316d508ae1e18b6c819f0eac11540c3811e030a044c3b5045e033c04444b996d6168438344a587661292093c2c7024d034e1a480d288730d2c43741af801e06ba213c4271e7d10d64cb82048863007400c821486e3008c00f82148447178420040a181420d1c5b840b186e22dca050c0a116de0ccc5b840a181622db40508439086a2de42208b7704020d245b840b1887210d45a187f1016211045b487bf101d02860508b43086a005421c800d0f8d028605084b916ed02865b6822305da005400688c1014210c421c843516f21f1c2ec8b75147a16d42058b1907a61ed2058cb43087210d40588b7106921f1e4bf87c7173f0b845ba402d86fe00b41ba44b798be12da2f2c5e30bc91b5e5b687e50dad2e5e36b8b6c85970b2c0134a2796e20d0418b837e860f289c4d542e585ca0c1a44ec90b11f2198a0cec89d03392e1e5bb86c3178e13da4c5cb670c4e2bec4c543e585f20f92213cf4111aa109a5bdc1ab16cd19de33b8b68939b2d9c48189cc93171e944c54b6598261a5233bc6a50ced13d64bc84f516f52d5e17486d8966b152410d4a0f941e2dda1e1c509188a0f0a585c41307d12c1e57a8af316ce01345b74add811a2a02530cb710ae2019c4558b9094bb11d423386848b0f2da42c485870b76233c125422b811a08aa52ac08d07d5018e13b89a700c607ea509cb770402283e1868b8c8f033ce43c0867f0f2218841c686470c2e3f0c7d98a71166e28062818f4c93b7005c00884330bb20ffa4ecc05903f5272e57985b6939333043418204935736e45b38da50d06329a4d2cb9f09e1268e5078a13170926865bb85d714a9214e53288528b27118c09c859287cf0f9c5b7495996e2159c46dc31306e90c261728308919309ec20b830d06f518be5c28abb0c7513e63458adc818b027c062425d89f2095412e8b8283bb2444490862e833b06740ee827e8c07180c5bc48b18bb2276a455cbeb06ed17a65b7895b09972dbc57984ca863f2de42ea82010961077e0ef89a1063d129625285e88e67242c152873280df2db42c08879045e03a202ac06f00aa1012415cb5517d1201e13b84910fc51f9e3fe8b5d187e19d45ba47e3934e2cd21f3cb7314c20f9a3efcdfd1336386446447d992ea2762074cb6d054a03a23aacb691206318239bc6ab14be1cda3a7c6dd11610ef61de8bdc8e0b0e7418a870e8187104c04c813501851b165b8831708ce2e4404f88c28d4f0c5c03546a197be2dd233dc65d160a2042224c4490c85186e436861a8ceb2bd456f463988da0384455457d94de15f20d1c6a703461cda304ce0b0c1118b65b8837717de0df2315c7fd11b515365b989bb0fcd085610a868316cd049e0528755024d05ee5b5817b0cf514b652e8b0689c715244a144938032006c00e8630868b1e7c13c423b89c63f02049c09316f212645bb409396f2024a0efc8a913460c7a049cb6903be0d1419a8b6f068e296c4bf8b430c56292407184930a9a11d42d4809316d623cc5ba87b1164a2c142d3823b0a5918ae5bb81df0ad626c400985d5062e1a2c0ed412f96de2c142b9409396ee019c2b58187025e220416486390bae02dc09a87e3012609ea301c5d7092d164e18686c2812702740dd80928abb1a845d8448f923e201a1c7c65d0b250db61cc838e8127024c04181fa86b3296c4d8850106da19d460e89550e0a2daa107c0c70d89077e5bc87e503be12645bb41df96ea2bd42ae806716ea2da43d888f303be080c4318b6b0592083c5b5856b16ee123c4d281871356))) (q (q (ReplayFast.packedGroup 6 0x1ce5b68b7916062dd4013804796ee2dc418b8b79075217542fe85f517ae09bc0f1828b01ba036453684731626046410083b10826104420683d502d2105c0238b4b06fa01cc10b87db03c106565b8810f062e24c2041cb7716f22db430581e315321754303897516ea0b845f480e30fb211d458185fd0bea2f5c1458027080e2dc45538a6d062e2c4c1e983c907aa04641ff816902162e241a0804b142e01f2023cb77080e2a9c5368317162610341e983c902320ffc2788169021619cc5c48341081e2f82013cb7916da2dbc02381e912ea009c30381e317ae2e7c5b78a990a062ddc5bc85d501c61f6423a8f2b1f962db43768661160629944ba8f550fc6002c6f98e010ea638dc76184c316d23eac7fa84970b122dd47cb8af31396032406e80d9080e347441681950ce208e47048e171c5a332442d8083151a2a2c7aa8df316d203443fa83031bfa2a1c0cb81931596321c4b28fbd13122a4c44f408398b62a8c27d89d516e23b6404184e714da2e945a5811907fe0f540a48377022e3c5c1cc8d3313160b6c54889c905c508e65818bcd16e106565b58b9b014606144d9402796da2de45bb864516de2dd457981e912ea2db43768f55008e2da40718b7716f21fb406480dd01b208040eb8239116e009c7958b0713ee27d410183aa804f009c78b82eb0ca615ca013c15702b217dc5b486a51d8638dc3388b790fc637cc7008b6d16ee08040eb8e091c2e38b4664885b16de2dd4579897514ca20b468e87ed1f2e2c0c005875309863eac7fa8195155a009c24d86530bda30f45b88ed91a661ccc17c89031dca369c102876107de139411384e90ef6321c4b3867f12da302478f8f371e6628047a48b3709c20ff47e581b30db2188c14d419596d222dc35281590ce22de43f18df31c022db410081d71c12385c7168b6f16ea2bcc4ba8a65105a2c0c00587531c6e175428183b1160e2afc101822d0c46228c3aa86fb00021c141028415079a2e9c0ca8f971d862dd45b78a651fea2de438a84cb153e3ef45b883bf0e01065636a8739032a194c544423981c62dbc5ba8af303d225d45328b6916da011c7aa80c9105a1fb43388f970dda3b0c5bc87e31be638047d58b7700163fd471b898904722db45bb8b79008e037406c820116ea2c0c16c4239972609fc5b88ed912ae17b44c5883d04722ab4175857f040a3d047958f171bfa0c842ea831708e63f2c08c862c8c8b2dac11281d70942127c3cd43bf8b463f2a16ccb790baa2c1c55f8644841b385c71641e996da0382023cb6d01c22de45b68b77008e128424f8b12808f2dc40718b6f14ca25d4527847516f228640f18f5516d22ddc5b681d716d638243388bef17e6011c5b78b7916ea2da45b68b771432078c0eb8b6b01c629944ba8a4f15de07a456a830312a227e450841e996da2dbc06e8b7917de2dd42c48a1903c62ddc0f48623160d011e79585d50a062c1c18b8bbf081208b402383d51e2e0b647e585670d16083216ccb6d16f22dbc5ba8af31f2e1f8c6f98e011c2e38b453289750dda002c3a98b6901c638dc76184c31992216c76c8ee50ec22dc43308fab1fea2de45b680c90216045c68e882d1a8e34cc16d89c9174e321c3808ecd141a0b641df420d976a24ec01689d283d3038c5b78af312ea29945b48b6d019220b45bb8b791432078c0eb8b6b15de293c53b8b410002005c54489590ca617b410c8bf504062fb441a8b2b04fe1a9433b8739041a2bac0f44bf5960e2dda5f7cb6d17d22dda5f6c20316d62da4577830316de29944ba8af3151220b43298b630bda086444583ab0d6a09fc43b883510662a5c5e94be996f217541cf84b092b3286456d8b7101c629944ba8a4f08ea2bbc06c8b130d1600044ac806916ea2d8c5444be7956a2ae45c2438f95f60e3a5f1c5950ce929365e08a4d13822d5254cc0e3143231643ec4a2b92ea2f02348c97513950ec65bc839f063d0d56579835483433eec7de8a2b1526068437d420d96d2255c54c83b083af2de41128524831f2dbc532865d03ae063c106452f96ee037406c820116f11016032807108090df65b8837d06ee2a8c297466582362da447a87750d3e1ebc348440f881e285c3324be1809601f25efcb430fb12f76355873c87472de40ec8b070baa2dcc2cf8a5f074613aa4f1c97f13c504660898119177d2f6e0878a5f12fa0bac2754b9b96d617645cd4bd580ee2dca25fcaf5097d2f3e52c84ea8a5f25fc19a8c5a89ab13545bc44b7850e0a442978b690192175425b83a30b3d2c1e5bc85d507851f2e18887ca85d30394073885705d21e821aacb0711c20d545b74bc791c215245e94b9196e20c4c5c848ed91da2d9a4b7c7e518410d5660a83548a4b2de42eb83c287071ff42928c1686f32dc420b857106f225ba178c38305e10d564708b0706a92bae5868aeb17a51a7634e8c350d7d2f065258c5914912ef63d8881094f729945de49a393463d02324cbff0c9229ea24aca6f0929016602c8c0a943325d450c48ed8cba1ab20b0cb4314be23d451688ed0de205843fc882a944328845b4492d8ca62d42467c97d06c1144624c892c827304e4285851113ad15e66e68dcb1c3e38842d688cf0af1285650a8b74968f2dbc2a4833517ed2c2e5b9808f16151f5662586788f772d1c5b5435b8faa1eea0c0cb6b03022fd2178c2f106b5) (ReplayFast.packedGroup 6 0x2f46588c8d12aa02c208ccbe916e502662d08b6880ff04d404c81328083089c5b3826f16da0a2c1378b6d16d22dd41128b6b0fda089c146827d16ce089c5bb826f16da004408c820300fe166c2ce81ff040a07a40af83a51a3a369c17783191b7237046608371086234cc037811f1626010411c8b6916ea08945b587ed051a165c5a584a3155a073c5b8428b96de18f45b8427d96e60bac422426f96ee1fc41138b67040609f424c8b750ffa09ba13ecb6f16862dc431e86f516d109be5a18690848f1f543344239802200345b38b6d03fe2bb426d820502460e940748d1c84672dac70582251be638d44cf417182e2321a113c0bb093e2dda0ffcb6d1c6e2e9c64341e992fe057c1d28d331a3a2dc44a2891716da1fcc26b40bb8406188c05d8b6916da1d8c10241e197962da20e7c885066e2dbc5288e37190e2e9c102811514ca293a05dc623039e2b3a059c0b3017610220e7c7c50e15065e6e08cc0831f2dac70582331c3e2b220b3c69d16e9053e3fe8adf09322dda0a5cb691be6089c643861f044a38d208cc59b00fe2d9c5b68e37190e2e9c102815f074a34cc68e812500dd045e6408b6a822b057c36e8d3282270dcc56f410d937a0ebc2d4410b855e0af45c140e789762db2032cb731362146a029cb6f0cba2d4a023cb6d12361b7a009cb770ae2004a013cb7716f22db401384a1093e2c4a013c06516da2ddc0298b69004e2d9c4818b7511be2dbc0238f551c6e37cc5bc87e31c02369437684350fbe3324762885b0f621f6c57a86af1646179c7cb8f2b00161d4c1918ff517d2162407385950d3e10b43aa85bb04062dac583860704fa3f2c085815913122dbc6d284351f562dc476c838b0d123b943b289ab1df61da41138b9d0851042e5b58b6712062dd43ed85e716ee1754465824b0145039e5bb8be90b122da45ba87b115ea2de41cf823716e2211c18b86a50eaa2dac458406596d2009c5b38b6d16ee2dd43d889030fb62c8c2f38b790baa078c0328b6d16ee2de4250849f162501965f483c303ae16241018b6b085a176c34f888b0b2a26da029cb6d16ee2da40138b6712062de42ea8b7116ea014c46f81e316de0ea403284a1162501965bc83c3045a2c4a029cb7916da2ddc0138b7116d22d9c0708a9916de0ea41cf85d512061f6c5ba89cd16462bd43d880530d5e213c06e80d9176e2c4c1008623130e01945778cf1162101965bb8b6b0bae0614407824d048e01940858113022a105c03e811881a32dbc4ba80d081cb25d45aa8b7116de0adc1d4827681a32d9c5b78afb031d011e5bc80e501ce08045dd8b07045a0ba2013cb6d008e2ddc5bc8027160e128424f8b12804f009c5bb8b7916da08b458983a916e1020e4b1894d0dd501ce59f8a691781011e5bc8073073e2db45ba8027008d01ce5b68b7917ae0a2c0138b7716e20ea406e80d9162608040b48b7716f22db430580d114fe036406e820101923474013807316e20ea45898d3308ea020c61f8aa30fc6002c6f98e010ea638dc0f18a191d8a130c76c838b0eca2dd43768f550c0e3f2c5eb827d05162da4071814b15de33c45e08a5f14d23c5c272810d0cc208144e48af51b822c4408b8db8821b053c0868b710306059c0338a6103f60c340e781fd1b4e050c4c2410d860e351c0a18149021a105c08c414f95462dc47628f9716ea37cc5b48fab16ee3fd45bc87df044e3324643885b1d9a2cc45d78c091e3e1e0423f85d513fa27ec3d389d5122625820a5cb710f4e2daa08cc27b061a0df208bc839151d03460138b7916da182c0398b7116ee0ea40f18bd704fa2da40718a4712f625f408b82b701a209e208bcb6d1625020e5bc8b6d004e2dc45bb83a917ae09f45b48083162603465bb8aef16d6175c0c2824716d6028a041cb790fc6002c6f98e010ea638dc0f18b6d0c1601cc50c8ec509863b640138b7107161d945bb83a916ea1bb47aa86071f9617f42fa8bd704fa0a2c5b480e31f563fd408b814f027e25ec5458a8716222bf462d8b5d1e2e29fc0688da709ca34cc6fe87df0192037406c8b1319923474100885b1dca3bec08c8b31190e089c565876707de175c0c289a10c1e2fc46a48d4704a236e4086814b01ee15c4041411998023e5c5ba8f1f0f023ef44fc8a9d0dd5045e5b6830318b62d5415b8b12810707fc0fd407396ee2de45b68027010601cc06e80d90402032468e860b137e270418189b11e2e31643f1800b1be638043a98e371d8a130c5818f9716ea1bb43308f550c0e3f2c5eb827d03c60a2c5b480e31f563fd45b88ed907520e2c5898765056e13945568a4d16aa29645348c5b15462c3c5868197056e038c08b89330cde1ca438b872102322dac35e89250ed5065e699819716e23b147cb8b751be62da47fa8b790c96194438b87211b4e08146a483ef0fbe089c6648c8710b63b345988baf18123c7c3c08fbd131227dc4f088c50c5d065e1b0866b107236e46e089c90fbe332442d8ee51df630040cb86a50e2226246a48781060e3c7c1138b9c832f37cc6fe8b711a3a2da40718fab16ee065c38d81e11662321c1138acb060e04640858d4683c330047cb8b751fea2de478f87811f7a26243c3862e832f30045b88d1d1f2e2dd45b48ff516f2352439d830711fe089c6438b311e3e1e043178fbc82332de42eb8603030a134c2c48bc9048d)) (q (ReplayFast.packedGroup 6 0xc1c5bc440f8d2630bc2874405989a2de20bbcb6f0cb205dc398419b8cba066a200cdcb1b9a10c442e8a0c87fb21ec0cf43ef96062de21adc2790f4a0d6a1dfc4cd1db21d221ddc44d0c85002623c856d00110ee63f58bac875b2ddc1898b8c873309dc022880686f329dc5e7437583120d8659e89e486b31ba4516435396ee2d3c49e43418ee61ce2190c46d01c20e9c21f431982b6232a185c8c107710c165b38af506090c1e24c852485d33b645b8807b0eca31cc42d42e396d6175c2c1426f81922dac15d82251162028c2ec847306160204137827b026704dc02d813285b32d445b742d596e211b45c842cb8fea25f449742bd96ce0abe6dc8683032d0a9e3ef8cc883cb2bcc4a8854083a307940e888408527269c149429b8b5a2ffc1bc429181422002145c5a5180e125a143c7c509010a16183861c847308e45bb42838eea202213ac5770ba109be5b5809b080a092a11ccb430471090600b801116f2127c21b423985220a1c2978b790baa167c0718b3912fa25ec60d8291050e2c1c25b8b78846725fc47085290b6d089e4e986c2843f0b2c21341e993463cfa0a5c2a70bea156416a40bb8de2297c4154099873e09dc3118adc80f71d8476c8ee4808f230c343400f801e2dda020c2770866320a01fc47301460c444ed4035874a183a007cb71001e01ec0208da705de2d9c0238225045e2bb40d88285034e0a0c13a8b6903fe36e410287f71b82057c1d2828b198234cc68e8dcb1b9a087c08a803f006a10ac0568bd4806b2a8c1b88431062602645b5800114fe2bbc35e80350cde2a245ba40998baa11cc5a5806b16e608540598076807f0e9468e8115044a2dac0af8d33124a00045b4822f007e01a45d0811d136629fc57786bd0ed61c6449987ed16e900fe6e58225115e0dc4189803f062611b44428374807f02640c4818b031a14845ca80bb044a2dac0af8d33124a0e9468e8b6917ae080c212803f09722dcc320888b0bc6245436185af0a3d02ee2ea84730481026618985d509e1011e0078b6916da1fcc10180bd16d900d649285b90ed61c64499400f96d2052c0078b6b044a2db447a815f1a661b6c5b5822516da080c48f86de801f052c0af8d33040600d4023803516e2052c0f483a51a3a057c699800f00822d9c101822d054a032404c846d19a6221405d88710d0e00045c8811516de2dcc37886ab075a126c181848b051609e408f85b90df21d1c113409982960e9468e815f1a66369c1778b67013211cc5b840998466055c0ad8239054a03245af8098847307fc66a8db9053508ce0a58115045e08b45b883a51a3a057c699800f16ce08cc4bf849116de299411c876f0e8e1d3438c858504de2f7c3ec8a4f04322bbc66a89bf158e16e44994239829608bc1168b71046612445b78a650d1625fc08a8035001e08e432c873d0d3e0a2c5a1845f16e908e60a5815f1a6608bc1168b7112fe12445b78a6504de126c11c404796da1b6c023429b810a065a145cda705de2d9c0ff8cd51b7223340cb4233829604541d28d1d01922d9c152822f045a00d45b8815f1a66080c1d6848b023e048c1458b6f046509be0a5815f1a660e9468e8b67054a03245af81e904de047c04c829684df2dc418b85d5029608bc116849116de29944bf811502be34cc0078b6713660ffc5df828d15fe2c0c5b98b43149e131c355855519aa1d6c29a83030b7209e2120c35306ed00d65b8814b074a34740af8d330082369c1778b67121623d438e8b6d03fe3354116822f019236e42458dc1024a047c0918cc1115e2334113828b16de2d9c020814b16e20e9468e871d11ea2db40af8d33121603242458125023e07fc6d382ef19aa36e46e08cc1115e233411383710862048c117822d03d209a43978c19046625fc01a85d5048100d65b98b7d1366175418b8555006a0ffc03b89bd04dd0a2e1d28d1d009a00dc2488a9513660ea42128b7284df0be43694241862e2eca11cc15f1a662d6c57789bf05ae2dd2119c15f1a662d9c48b80bb1366126c0008aef15122dd2113c22f045a07a41d28d1d02be34cc6698885136611f443884490d7a2dbc1ac8b7283d3078c5eb8778839f23d43558b2508a9063e2ea82dd0e1d052e10281ff02962dac48c8098829708140ff8203044a2da43f880bd96861bd2058c6e917f1003e0208da716ce003c5b582250bae2da46f98e35190e02c40078b6b044a2db45b482030fe20eea058c205029608cc6fe85790b5a063c29d860f1b722a8c05b8b7103fa265a007c0411b4e0bbc5b38203001e02c45b681ff045a0894117862317ae08140af83a5063234cc68e8db9124a03241528dc109163304092811f024637344d98241102a207c35e864116562cb405e8b6d15462dc444288da817b2e542f185e5074a34740af8d33022a26b43b5871d0e3e1dc459f807315861a5a058c91901331fc410186c916d1003e007806116e1003e04c80b10022003c6d382ef16ce080c5b681ff044a2f5c589820516d2057c1d283191a6634746dc89250d7a24346e0897f1982372c6e6885f102a207c25c864111722cb45b88cd30dba29fc3b580730ee102c6008800f1546369c1778b6701322db40ff8bd7040a057c1d283191a6634746dc806f1b82049408f8cc1006b0dc42188dcb16d217545b88037062e2dbc1bb8bb307fe100401a8b731606) (ReplayFast.packedGroup 6 0x28c015432d80c20cb21b7cb6f00720dbc13c4025839200922afca6516b5156602d83808773327c49f83b886ff2dc41c2846106fd155e1128b788aab0fbc26a45418f622dd229dcb67160a23b229ac2c705762712060c137158102fe06080be874b0e946608bfd16fe00d2297cb6d0fe218fa294cdf316d22f0c22b86711c1632721f4c48907d113862708b651e91148666088ad02bd04be0978b6e8a3f00e422a41db8baa0c5c0ed42e384520b8a201c70916d216243d884028a37270c47c85ee856b0c5c23982b486cf221c5b3413b886a266a05fc367017e04ea15acb710d16163413b4255856a095404b824a8a1f2de430381d689eb240c46f44e9806a3272195c0670655139e4ad8a5b0d99063e5bc839f031e16cc38444df96d21aac592875489af2dbc32e8a650cf1133670987ce807b2d0c01e415f82be33045fe8b7f06c9132e08a8dc117fa0abc6d3836489772dcc4ad8b250e82211214fc751053d0a9e21284350ea605d415340ad884a10d43a9899b054d004600882f9015a157c2c4831e897328545b744b78b262dda16dc11505b5128e77e8c00892b3bf4604448f9dfa1da203dcb2900f512065948ee688ff216c03d447d90b63b9a22bce2b190d0bd617a8e00886f0bd4701400b85ea002a066c0cd1c0110d60668e02884b03340054421930a18721dcc9851bfd0e961d28612840b0e94330415f82be184a0abc1570409020e041827885270a4c5b6435b90d60ee2143c28716f10c2e006830a864331bc1ad41038c160c8207fc0ff02050eee5b580a3162d0e8619983ba872f05343324247848e2dba05ec0bd16d902c60588b6c86df12545b7434f858a1802194cb2114cd010e19b804286330e8456e41d583aa2db20f2c1e516dd0a2e1458b788297115c0a542bd827e13d20a3c1470f8d0a6e3df8b6a8523219c35d426f82a60c620fdc7b118e900f601e81fb16f223d437487f115063b141378b7911ea1ba43f88a8316d6182c148426f94ca25d45e08a4907de09bc5b841fb8dd207ea102c8470f5620420fdce3511ea081414d8d3302be198406681fb10c61a3214dce35015e07ec06682ef0652369a0fdc1fb0535081647a82050fe2112a102cd3302be198410282af0fae2a0c15e8b6a86531f5c225429f8ea60a7a14dcbb90536332215ec9ed16e10a9e6648bb8853f0a9c5dc429b9c06266a0c0c473086d04560af8660807b00f471a84c308422db406682ef0cc2369c0af87d71a66247c36d88f91686142201ec29b007a0bbc066800b16e20e5c5b48df31c021d4c1a787df086a04545bc417596d63824338820c826b04d40478108822b057c6998115057a0abc0af8d33022a2d0c19487c90fca2dac0c08a7f091e11f4436886b053e05d457e8b730c161a1a15ecb67054a16845b5836f0576089415e441b8b5a10c4430864886df2d0c4d7886d10d62d5457f826f14fe2f0457e82cb8e5a0b2a15ec60b0c6a21c40d681b905790ca65a18b4881771fec05d429b807a0bbc0668e370842130a01ecb71007a0ca46d3829b16f20dbc1998b431b4e1f944bf841b0b422da220dc41b0cc2045457f826f08fa0a7a20dc33512fe0abc5a187e70d110dbe5b585a116d10a6e14d836f1c0607ec1a787df0b4237d214dcb6b05360cd45a1897f05ea36e43f38688865338dc261842500161d4c6f98e00807b369c1948661019a002c20d847f16e236940d3803d16f2181c2888b7688ff0abc7018753069e266c3ef8df510c6369c479891912dd10963f18b788843002c3a98df31c010dbe5a180cd0cc2057c6998b4916d10a7e0af8d33066625fc2128a7f16e623ac0678aad056e124214dce0303f6266c1a741fb8016380c3a9403d88362de401e8b6b0b422da201ec41b1b4e1f946d281a716e208e41948661019a002c15283970572089414f885516d237cc4798e010ea60d3c2d08e0b1c2e38b401e8bff19ba16b421086f7132a21ac4368b550fce155c5bb8b8d141e11740c3829b03fa0dbc0fd4421857208e46d281a7054a089414f85f50bfa2154105806703021ba42108da5019e2ddc5098571030e09ec16081a703fa2762210cb7314be10642108b8f09be158c4eb441b86521984066800b1c6e130c3a98df31c010e761ce87ca86532de420d815f1a662de45a18da70fca04545b883291b4a0a945b4836b16d6288c23e848f0eea21ac436897b15fe11fc137441b8fc6106a23fca7f15f9060613781810865106e71b84c30016106c3a943299b4a0e5c0d38db905ea002c23f8da5035a369c0da80c9051e12042268329162912065bc88f902be34cc48f8c21090221b45b4448196861b6c2198b6906d621ac1378b5514fe2a1457e447f9c6e130c3a98df31c0111f60af8d330cde25f42e64397872e1984066800b08fa0e5c33080cd00160cdc0068e371c6a010c6dc8dc11392380c3a9834f0fbe266c2d08df488fb130c3a9841b9be638021cbc337001a11f40af8d33128a0e5c5b68e351b722d0c26187f10896106a23ecb671b4a0bbc6f980cd0ea238043a984c3069e38d43ef8043055d106e17a8df5001638043a9421381262dea108cc430422084c20d4479979a2dda224c5ff0891115653286e91781112634c8608887f019c654443796d6028c15d8117125510b606482bb132110a60648880867b0be44ad833c884f013c02686ac860f))))) (q (q (q (ReplayFast.packedGroup 6 0xda61c68ac505990d6e6e08bfc868f0fc47da433d94e21e4a194cf391e9d0c2e79b877e85c710943ab400b80161d5a16dc4250ea50b56005875285a33fd431042cf9fea0b42166cff50c8d0b26248839a844f089c5bb4011802a00420b3c5c302cd056e2ba8b7480eb01d45bc400d801a17120abc15b02ad0a6e1e88b6a85070e7c2e34273920618fa136cbd916d900c6139826d135222fc018857e8203247c1ad40d981b20c2a07fc10101fd09561f68b6c82c305845b6402586960092114c25516d5084e1718b6a841f0cc41ce4043801a010a104c4a316e1070e1c78b6683570b6c660418390f623ea069cb77027215c425b817d11a1017e272877c80ab01545bc805f16e2034c2d0818282db2ddc24f83ac81270f7c3014055835601545bb849916f1015602a868916e1015602f80550c0a2de202acb7700aa017c5b881c308da083c0498b67067a178c109834716862de4592849911ce14442a58b6f14b60ca416a820906d225d43668229141205b2114cb6b10c615fc4d487af10f619f456c867516d60a6c48e8be6841f017c5b98b7103870d1c3438b7880bf015422a805e8013173c167800883771e642dc82cd126d06a603381c30696083a02fcb6f00be2de42d08b71035606a40c1c06716d60b245bb8183034b2dac0c383dc8307284c5b58b770306061c2eb8571034a08a40d741ab8fe22d0c5b38af506ce208440e8bd318b62a2c546897d083e0a0a0c1cb7704020eb413b405f96f22dbc02f8b770ad212640c181ab16e2019c2d08b6b030e175c1648a0f075a1f140d7418396ee06ec5b583fd16e2060c303843e8307019c5b5886316ce23cc2b487f115ea0d9c25c81831232103c1608a74897312645b787f116ce2bd41b3809316e60ea45b5886300be09dc215808d087e188c5a68b19014a246440b8640887f14745b343fd83762dac5b381bf0a3906ee5b388f316ee12645b7805f0ad2061c5b88093075a1f5c5b980cf037609dc4cb84d3109e1cfa0b3c1670d710d665b58e090ce21332187ca5f06b1015602a830f16ee12645bc439b873a158a187c30f0d122dc2187c5a116d501fe239806700fd089e13d830f044d00b6345802c87332dbc5ba854d16e6256c5928a5b15e616542a883fc84bf37cc4cf420b978618440a4813d8d76097a089c3ef108901565b88113047201545a185a116d610fc48f89af027a21b45aa87e70d11044e02a8b7116f22ddc1058b6b0d12061c5ba87fd15ea1f945a186e90e6a044c1b5c97b0dad082e02a87e510c602f20bdcaa1082d05863f88b430c1d02ee53c8a57149501565bc805516e60e7c35e8b7116ee2f32057cf2b0d8d015635e8b6716e22de45a180af00aa08e415c822516ee1a2400987bb16ea1ff424f83990d222dba02ac0550dee2d0c29740af80aa1af45b3817b16f22dc4057820b017502be5bc8161015d05ee5a180550dee14ba02cc47508ce043a02acb710d7a27b447a843f0472038c5bc80a3059211cc0338b430e6e01642d0805503aa2ce202ac5d900aa05ec101868c839f2a2c29940af9236218c36487fb168602bc11c813d11ea1bdc5ba86f1164a02ec52f86ab039e0bac5808595104e317c13f8235073612e20b0c6f71686058430580ae81772d0c48d836b027a02ea1cdc46706660e6a363c7b70b0a3cda361cf2b0efe1dec79b85031e2a16322c2c58509291af62d08b6a8d7735243c78d468d5b280c54d46a7851a080234ec7990b722e1234cc4a102d10fb643587f9017904863558a5f02422a1a04dc09b08260fb234ac7f1150519d6477890e84df38841378e1e82a305440a985a88b3b006400d859c89cf139c5b743f396e63c5c28183f28cdf32740a1861087a322dc1e84669966e3fd444746658752158a0d4c1a9006d14b65a188f715e214b2330cb7108ea22ac4a7416d94b601920b2c16d02c915d62ba87d287871ff41e14363813a08020d7c36315c501d603a81ae8a531d7c294465b877e3c7a290cdc10a410f6e04e83db0d8d11565a184548c27382c30943e591160f922eec60b138904f643587f90d9104ae09e812a87cb177413f416782ce16241f2464995e6165456f445592ea1152251c6190945106e5e1841b0a511636766858c8c27327c3094645993e1d7a143c4a1050d1636240858c8c0329bc3004643810e158a29dcb670f6214ea2a8cb75164a26ec17585950aa118fe3d8867a8c6b2de42ea84990e1118be5b8831708e62982316c14904bd187e5bb85d504021b0a28dcb3516dd078610181e08243048409f851a877336e42658611077118761d3844705a513862708f9c89470ce44b584a28c27384c29442f38cb60bca280c9b10a0117fe5b580970bfd183e5b686f70c7d0ad65b885670569171e2e385af096118260ba8df50fbd11f6766847c8c0323d45ee45ff973204b208cc589164a04620ccc73103320eaa2f7c22f13390f2e76783ca82cb059434a45e5937a167a27bcb7709e6301427b42f185e22dba2f1c09301a62d9a2f0cb05167e2c8453189048bb72db406488c68ba3108464e814301d517362c485428b733eec55d8fbc8b5b175435345a997262dbc1c58b708b3b2e945b8459b8b0a123a2cbc3a5055e369a2c9c3170bc211cc5e244cb9b72132a2c6c4a30b0b3b64770458388da22022bbc67516e915b624882010f4d158e02182768057) (q (ReplayFast.packedGroup 6 0x158c5b781fb14b6256c31d87ad033d059e02780090de2034c5bb81e30482175402a8b6d0b6a01d4574858116ea254c14c8af50c4e242c152886e80c72ddc0b3805516da2ddc2ea80d3009e0e7c031860b0c0e078c5ba8af5164a1ec40dc80090de205f43fe8a8d092e248c5aa83d5032905f60278b7515ea2c943d881b900121bc43138b7700aa2db463b85c3002a1d643a18b6f056e2194246897f16e206243798317020a19920b3cb6b030e059c1b98b7082cf2dd402787b100aa2db463b8b6f16e2004c0b68642820b095c27b406380aa2db45ba8b25048201d41e1858115d20a644e88b810525013e5bb819309322dd424f84a10ffa2dcc02a8b6d16e207cc02786430d222dba027c05516da2ddc2ea80d316e60e7c04481f316e215c40c98b7509322bd43d884a1093e16043fe8b6b009e13740828b77032601545b685d501a62dcc1cf808903e62dc418b857116ea2bd43d884a1093e16043fe85890b9a17f40f8805516ee064c3fe849916da128424f8b750f622dc40f985d501a62dcc1cf808909ba17342fe857115ea05f41038411081a15c402a8b6d0b020e7c285895f05ba0ac44188063038202344ba816682fb12243ed8adf12fe25d40be41f187220be435f851312be14340f88b730382269c4ba808d07cd07c64188aa908a611845858a3b017201741bb41058d722ba4289850d05f207c457a840d0562041410380630fb60ab46788ade83e30e442c5829904ea0a8c0f8429385262daa0f8c29d120d05f63798b6e811317d42d985a4809f2ddc5b88571062e13dc0fc8b77032612640f98b6b009e219c4328b550fcd013e02a8b6d16ee064c250849f0b021ff424c8b7515ea2dc40f98571062e13dc044848b031212343ed858115be238c4ba8b55009e2dbc1568806811305f40e089a703e225fc4ba80891716141a0f9c05516da2ddc0c984a1093e16045b980d303c60a4c02a8b6d16ee17545b8857103c609d40c987fd01a62dcc1cf85b515d20be4250849f0b020a6415185a50b5e16cc5ba8af50f621ae45b581f3120e143414e41f396e2078c0698b7700aa0c5c2b884f705862ddc5b88571062e07cc27b42c383f21c92149c08705250a7617681ee84eb0b0c23841ef83de2dca11bc89304c107be16e845307d5064e5ba8b7300aa2db45b8801303de2a3414e800900aa2db40698b73073e2ddc2ea859f03de2a2c546892316e21a245b585710c76280c18b801315ea182c0f1811903260c5c2b88b73073e0b2422c8089011a2e2402e866105ce292a0c9cb6f046e064c2e98c6e8327015471b82751be603340ba8cc91db23b0c5f2800903c62db4305860715162a344918b6f1e2e0b6c19182e909ca2dac7aa8fcb1f2e3eac523831516e6140c78b819313820b7c5588f2b116e22ec15f877b067219fc4538b3710061e54168838d059a185c7e180ab01850c565b780090ba6165214ec97516aa2dbc15682c8846f15c423a8a7f13a616b402e837706da135a0f7cb7116ee15c431d8a030baa004c344805516da034c5b9839f0b3e181c57a85f50bfa182c0f181190f622ba411b86b905f207bc4bf897518fa2dbc2b186f304af022451d41ef96ee14345b5831700262bd45b9839f01a61754004805516da070456f81ef0fd21f84313892318de0ab43328b6f04ae032414e41ef85f22dcc1cf8b6d000225440f7858116de24d4418856305ba2952173c7270ea9034e5ba87db01a50b965518bd281a7034c02a8b6d044a137c5b540d395ea01545b6822f17ae2ddc06987fd0932127c5e989a70bb62084155427585de369426240d380aa2db41128b6b16ee2dd408c80d305ca064c3aa40d380aa2db45b9822d045e2dc41648b6f16ea002413a8a8b01a5095e48382570326222c5238a5d000629fc4e942e5801201545b68225098e2daa13acb7316ee01545b68bd716ea1ec408c8b71045a08bc1648b6f073e175438488e900aa2db45ba8b6f001208945b58275098e064c3aa427580aa2db45ba80d30011067648582a50339098626a80f5043f3f2c30b41fb8ffa07ec5ba41f584b205ea0b3cb6f08b2059a0dfc6dd0fb106e65ba8a8b0e9506a61fd80f481fb248c34240f9941a087c07c40fb9f2e225a07ac2cf075903be3fe857681a7174c16b40c196da06e4116872480ff2bbc2ca400981a62dbc5b88b770ae2002402a84c516ce2db416080c915f6030403f8b750f622c944ad862b0cfa28ec31d40d396e201545b6804316ee15c416080c908e601fc19583170026027c21985630402124417286ac8013002402a8b6d01922dcc16084870c0e228411781bf09162dc434580670ad60aa430381bf058203245d4827508e603ec0d48a95094e0c4429c8283070203bc632401596aa1d62004c055098a2d9c5b682c101922ddc5b88009168a17f42fa85d513c62ea43f380d280132ddc5b8857116e601545b682c101920024060839f0baa0c5c00a8ba909161c9407a80fd055204e406984f30b1e05f41f44015837a06e45bb82c10192175404c8015093e0c541d882610b6607d4173813908ee17f42b741f583e207d427843f195f61aca1f6cfab16ee3f0c7e28fbb1f7a235c7d7851709c10f76065858283fb07f44f5827a80ab01545ba43d1859a0e321c7c2d1071d0eb616683c4873b057c45681aa87371dec453867f0cd10e3e1e286170599) (ReplayFast.packedGroup 6 0x25402e8b7716de2dd45b4802d0136050c0d084bb0c16256c59288f514de1aac2eb83c30dd226c4350897503ce068c151405d96ea256c02e81fa8343182c1d7829909062dda0a1cb6f005a29bc5b486ab03422d9c48181f3187a050a0d0cb69005a068411389b116de25d4552823d96de29bc5ba8b2512b62bcc439829d0afa060a113c09b0b3106865b6802d16de0684303860b12ea2a945b7897516ea2bcc14e85b68343026c2ec8b6f005a2da44ba8b7512b62bcc2f68399073e13fc1ea8a6a8287050c5b7409b81362dd20a1cb67028e197457d836e81d7055c2fb40e39a3a04341dc8c9f1a92351c0a1878b01d5026e5b5809b16d2038c30380b081c700b407181a116d6026c5b784690aaa2dda071cb6b01362da40168b2516de1aac07186e90dce2db430382df0366251c49c87a904fa0e7c26a8b7683432dac04d8605075e13545bb409b96d200b40d08b6f15e625d4273895b0bda18cc59286ab044e2dbc5b4897501360bb2113c10f154a2a1c11e829d0f522194573823f04d622a437d41a196de256c4ba8af30bda1b8c588409b8c160e52016c1a1065600b45b9830716ed00b61958b6f057a06845b98b69180e181c5b686e9179621ac4368a1b0a3e29ec1f784750bb2026c5bb83610ace0c5c0bf8185044e05bc016436d96de2d9c32e805307e10cae5b981a106562db4303839f09aa2dda195cb6b0b422da218ac5af0b920a2a0cccb6b0d4a22dc0cc40d18fb60342058cb6d123202c216fc4f516cd0af60d08b73074e181426a8b7683432dbc0d08b6716d2240c46f8b7483fb2dbc5b3865d120614ec0f28626837f1a7c25e41a196ea2dbc18a897516e60b7c1cf82bd1c6e2db45b482e116ee009c2ea8b07011217f42c98ec31a3a08146f9820709862dbc4ba8b7316ee3e5c06682e102320c5c2ea8fab1eaa140c1cf8f2b1f963c5c0ba8cc908fe13943bd867f03fa3d545b985031e563c5c7618d1d040a37cc10384c3019a05d4664847f09ca1dec33f8b6b16de1a445bb83170baa3eac545897515e629941cf8fcb093613040df86dd12622c4463785ad10a6105434f86b711ca369c1d28dfd02d616344538b37100605b4168838d059a185c7e18989034222220fecd3308e61c3c3d18407081a0854191879105a20e3416686171f86200c59b88a70b1a05ac6fe810d0356069c03382c10ae205240fe4323926e331c159814514390c565ba82bd16de2db4305897505db0b840ec8b7685bf0b7c5ba42e784fe1a9425a42df96de2bcc16f82ed05ce0af45bb8b6d0c162dcc5b7852512ea0b82176ca6512ea2f0456f86e70dc61652173c2df16d22dbc5b582ed057a0b9c5bb42ed94ca25d45778bc10dce1922173cb6d0c162dcc5b7897505c22c1a16fcb6f15e60af45b987f505ce0b7c16142e78fea2dbc5798b6916d625d45778b10858729944ba82c317810b7e5bb8b6d0c1614944ba82e085b7080429242c987ee0b2215ecb7316d22dbc15e839f16ea0a663f8829916d611e215ecb7316de11545b482db16d62dd45bb811b0c1614944ba82e082371fc40e78af311ea0b7c08d86e5057a25e422f88330a110b7e3f888f50eea31b434986cf0dc22a3458f8829197d0b6e3f88b6f16ea0a6647a8a830fda0a6211bc2b9166e2ddc7d587911f2e08da164c9c719b61e54168838d059a185c1f68f9685871b8c58842bf8f3a26d215cc50307c50ac6281877c85472dbc537895b15e621cc2ef898a80af015c5b9429d96de29bc5458a8d04f225cc4964299839e270a149c1e504f109d65b886c50c7109be5b7897515f6135a0b3c8c916e1057e0af8dfd1a3a384c5e1845704de059a0fcc49103f1095e06e832c840f033416d41fb8dd211a20fcc061095907ce371855c83e3038430e41c38fb6240442481c2832b36e40ca41599b7234745b38da7006a05620e0c9c7057e32520dec70d0b360e2c4b4419d989209fa0accc9d127e05620cacb671b4a1a0c2744193829211220accd1d193a22bc21085d102b217da0becaf50fb62b920b6cfab0f29059e2fb8420821b08142cb400980122de2082c4371335034e17a817481832dcc047841307d501ae5b389030385018e57d89730b6d01765798550809f1df44e3867f1f3a1e547d78fc5071d010e2c6839a801301540048b67098900562ce897680271a6c16f4009809e034c5bb805516da002415c818716e21a24009816d06e607ec5ba8b6f0086158c21980150f750026031804f001201545b6805d076a0ecc5b880130ac62dbc4ba8a5b0219017602a8b6b009e0024378806301a62ddc2ea8b6d01821ff42cf860b16ea1ff45bb85d515ea2a345458b550c4e248c22e810f16e211d453f8317140618ec03589d300ba19841bb836d09cd03065b58b75002b013c00486f100c6034c5bb85d500aa2db43d88b2515ea059c30380c118ee06e42e18ae916de189c3ac801505f21d0c4bf82b710ca2dc437986c113ba0624082856282cf2bd459287b100aa2db4120807509aa16040dc85c3136e005414c862710ca0672060c31716e1018e0698b770baa01545b681e30482018c15c80c10e4a06f44d38433080a1eec3fe816680c7034c5bb81e30482175402a8b6d00c61ff42cf83b5134e1c945b881f906e5018e5b58b7502ce0ed402789bd01a62ddc0f1824118a6018c02a8b6d164a2bd45b880130ae2))) (q (q (ReplayFast.packedGroup 6 0x2f2031c04316d216845b54043831e00b45b68b79044a010c5b38b6f16d21f6c035884d120619740e1814716d600b41018a6512ea03440df836d165e1f0c35281990cee07dc398824309fa018c3c48b0f167e2e12021c04316ea2de45b9839f16d200b45b6822516d62bbc116822f16de2ddc01380dd110a03ac1128b6b08e62bbc117820310ee22d441a858902320c7c3fe828d00c22a240938951142227fc1d540eb96d22dbc579897514ca00b410180eb0ca61b9c3fa864f043209fc0f9809a81d72dac5778b6f12ea29945448595010607944a88a110cb227fc08940dd96de2bcc53280dd04020a3403088dd03ca2a22041c7ed0105010e5ba8b7716de2dcc5b6802d16f2063c57981031eaa010c699897508e629941cf85031e563c5c71b8ec31a3a08146f9820709862da411280cd02ea332423f84e51f96080c3d185d5062e16b453683ff1f2e085420a80a501d62dac7de85b90f3202ac35288b70daa1e243c382fb075624243818245170a2d043ec40eb81d616347d5839a81d72da40168b6f1a3a003c0ff865d12061f6c02980eb0355040e5ba8b6d005a2de40c78b6f16e629945b48b7716de0384442897508e60e7c116822f0406175418b8103063e2574258828d00c2237405282e103ca291451e887d05ad010e5b78b6d16f229940218b75005a2da45b7897516e62ddc0708885044a2dac4928473073e08b41178b6f0baa0c5c5ac810312ba105418f80a5023a00ec0d884db046225040f340439eaa2dd45bb8b7316da00b45bc818f044a2dac4928473073e140c7958f171c6e3b0c68e82051be6081c2618b69019a05d4664847f09ca3f2c2ea83170b5a29b41ff8f97082a02947d5803b046202ac0a1804283e727d44fd84ea81af3b0c2d480d68327369c6998d1d1b7205640c98cde831f2da40c7802d16da080c3f880bc81f31e7407c418f96f2063c24c8b76831f2de40168225045a08bc345818f16ea2da45b58aef16de2dcc57980dd96de29943f681f3051a018406e88dd052507ce2158277000231f40f98a888107165404141f385f217b20c7cb6f14ca2da45ba818f16ce197448181bf03f9010e0078042831f2dcc5bc802d044a2dac0d98bd7045a08bc3458b6916ee12642ea8567062e250c2d0853f004e0d3c45e818e80f30d2c03c41e791ba091a03cc0790d1506ee7958503114d01e603c835281eb0b4430b80f510aa0f420afcf2b07e505567058d1d1b4e0e946fe8e1316d62d9c5e1817102be0f1c0aa862c834f2dbc58289510bd503460688b66805b00b45bc41939a6610c40c9414396de1b744298a6512ea050a0d1cd1d041614a20d0c49b151100ee352876d111100b60168b430075066e2a183db05b5060e2ea809f025105de42c81828227026c13f403b96ea2dbc5b4802d03c600ec5bb849909aa2c1c089414396de1974481805305cd028633f823681230804583408996de2dd45798a6505b2256c329855080eb197c2bc835080772da401d8b6f14ca2d9c481865d037e07f45ba403b96ee00ec01681e302ee149424f84a10f3500ee01d8b76809f211c139403b9f2e38dc7618e091a3a08145b48b6b0ce20b8c2618177005a02845a08b3f18a63d5476c8b7103c637cc0668175199211fc0278aef02a23c5c272803b02ee00b40f18b6d048217541cf8075012100ee0868dfd02d6009c766858d10f23b84158867f16da0acc1628b751c6e34742ea839f0112150c2d7839319563c7c15c8237166e16e43cc85cb028600ec16e8c710252197c08f8d330509050e7cb8b750f3a0afc7ce834702da050a0a8c9b10479013e71b8ec31c1234741028b6916d619c417184c302ee028401681e31be603340ba8cc908fe3e5c5ba8f551db22dc47e58f2b0a061754583839f0942150c0cd8f17009e09045b68090809f13940868dfd02d63b342c68ee1009e32ac2ce8151141a3eac1cd404f914e2cdc7cb8f171e3e0bf47998f9d068e3eac027419b87aa29b20bbc02d16d2314c02e40a196de02845b482df16e902865bb8b75005a2da45b68b710342078c1d3854308ce0c5c0ec82410baa128442b8177014222cc1e4840b014505de01681e303b212845b6824110ae21e45b48b710342140c2ea831708ce2dbc5798a65148629145a08b3f147a38dc7618d1d040a37cc10384c3019a0e9c2a185af0b6617347cb8ed916d638240ba8cc908fe2f940cd802d03c607642508b69105a069c0bb8274833704346fe816b1d9a06f477082c505660e4c65585850562040c577823d1e2e3c7c15c83cf1f56066c5768a81013e0f4c094419b96d219c401681e303b212845b6824110ae1ff45b78af3105a37cc2e68f971c6e3b0c0bb89471a66068c3c882611f86200c1fb879d18e2197c0ac87b1136e22640cd8627108e19ea0d1c1bb13121e1c4124103877a076c461810283432dbc51e884482ef2dbc5b4802d03c6076412087fd0942215c4a3882711f61f4c41a892915722ad463787710ca60d020a1c3ed04c100b60168b7081372dac35a88b7075502566f987de81232c4c160887880bb2dbc5328b7516e60e6432985e8805b2dbc0168b690286025402e8b7716de2da404d814316ea068c2eb802d12b6068404a88f514de1aac0bb80910c0a046a0d1c3af05321814241409196ea12ec47a86ab0786079c276809083432dbc0168b690286) (ReplayFast.packedGroup 6 0x1f32011cfab1db200b45b8838b1d8a3474102820709861d942728011019a044c6648be506720ac433f879116ee2de41d48b6b0b26019c6dc810d1bfa050c5988f1f05722cdc4018fc301ea0b3c7e5838d00462d1c166813d07f6336407c406d808a2da45bc81e316da1fc430286e9179608ac4368b7503aa018e5f18c5b10662a3a022cb75005a2dc41c58e3516d22de40f183951a3a08146d383a5086a266c66480ad05d23b645bb8b6b0022164c5b6804508aa3b145f2870d0dd207545e08a5f1e2e0ce415887f1045624444908a5911ea14d40f080731eaa0ea45b3844b1a66382c34e80671b7200d40718e1302e22cc478f82b9166e3eac7cb867f0f22200c7e182cf071a0b346f983fb00c63efc66c8faf057e3e72033cb7116d6175c0d281870ae2019c41b8af7035e008c62d404580222ddc5bc802d16e20ea45b38b6903c60e545b585d716da1fc422588f50c0a17cc2fd849306661ba40f0853516ea03440ea843d18b601b45518167101e05fc2508383049211ac12c827702f60112098caf30585046e0e7869101c22a343e140e194ca28aa019c0eb07c900be7d58f9f1f5e3f1411d81a880232dcc5b486ab16ee00b45b8803316f2038400884a116ea137c5928b670c7a080421981db0306282c607401196ea2da40198011005a2de45bb802f01c22bbc5b989b114be1aac5b884df0fda0524592857b19e22d9c3e1834d13d218f41d18a4f045e08b43d040e196da2464374892680232dd40198b6916ee00b45bc802f026216845b98a5f16e2076c35584df0fda05245928b670f8618f40088b7900662da40178131005a2dc45b984df16ce18f45bb87ed02921f0c59286ab0baa26f44dd85e505d629b420283030406154c61d82f900ae192c33588ce802315ec11a801101c208b40d68ba2805f2da45bb802d16e200cc5b98b7903c60e54305802f16ea137c08d813b16cd00be0198b6916f2078c1ca860b005e046c5ba413b83b618f4100402f96ea00cc5b48b77005a2de40f1839516e6297c30586070d562dc418b84730baa137c3f68149164a1f0c5ed802f13760c0c0ac402f827615ec1a6897f005d058e55289831621046e5b986ab0fda05245928c0f0f8627a420c401184ee004465b402f805e2694383811a82b32ddc2ea89bd1462316c0abcb7716e20c5c2398aa309f605544d28beb13a6016c1be415596ee26945134151833a2dca081c499020505265b98b251372303209dcb7316d22c9452f8a49181a14aa098cb6d10c623d43748a3480af2dcc52f86d100ae287a070ca5f16d21aac49c873718be0fd204bc1db0c7a32da019cb7916ee00b45b585d700662db415d8225012e028c1dd8117044201c60518b7101c211cc03887dc81c32dc45e681db08e6105c0fc8432812f2da45bc803316da2dc45b986ab16ee025c0f1860b161226c452f8b750af6282c07040e79206297c09d409796e6025c0768a5f13622dc4355803316da2de45bb8b750af6282c070cb6b0576175c051812904ae052204bcb7916e62dac0198b6d044a26c45fd80e114be0aec5b3889d01ce06d404b8b7480832ddc24c8b7103b600fc098403380662dcc5b8804116d104c62b387a7056901065bc8b7716d62f344de83af1852314c374813108e6076c05185d711ea075439b8239057608843a6832d008104b64e18b6080672dc4019409796ce2dcc57a8b25027500ce5ba803316ce1f5c47c8b7314be2bd45b480dd164a214421d813a80672d0c5ba8b7916ee00b404b803316e626c4614897d12fe1ba420c8a7d14be2aac1bc87f1025a05445b488f50d561dd42968c210af6244450389e7155e264c30d8cc2825b00cc5b989b1185207545b4403396ea2da40198b7916ee025c01687f1066605445b98a5f164a1aac47a86e913621cdc2968c0f18be28140e9827f0f5e0bdc1cb85bb16aa07ac096403396d22dac5bb8b79012e175c0198b73164a1aac3f886e90a5a303c0ea822b03ba2c3462d41518932138a019c8f5005a2de45bb84990a2200cc37486810d19025e5ba80970dd22dcc4d88b7903c6297c524841916d223d43558b25061e317c2bd81ed02c6294c4f387750f5e0c9444d87ef04f2072c5d54149844210ca04bc09716e9050e7058e1302862daa04bcb7916d22dcc59286ab0c0a1fc430581e30dd214b40ea8c0f012e04b65578c5a812f1fc448888f10bb90116022821a80db2dac04b812d00da093a0a3ca590d3903ae48180ea82772dcc35583270a6211ea093ced90411044e5b58d1d040a04ec09381490225050e0aa8683034504f67058b6b04b609ec337865e81bb2d9c48180dc824f382c68e82050276083409e81aa82370c5c65884170ab209ea089c39d0219040e19a84e281d7212c32b8bbc81bb1fa4591402d805a2dc2068c8550c0a046a044c6a5133101d646a89c680c734cc0ac8db91b4e2d9c68e81930d7601d2021c6b1007500b60318b69008623d401682030dd22d0c3464063808600b45b485a10aae2daa021c02d16da010c1128b78808702240218b6916d6018a044cb7716f22da40218b6f12ea175402e8089073e29b2044cb6f12ea2dd402e8089082a2232035c65d12062bec3ed815680c72dbc4ba8aef02a1010e5b48043005a018c14482030fe202f2031c043005a2db45eb8b788087010c3f88b69005a080c5bc8063044a)) (q (ReplayFast.packedGroup 6 0x4f415c813a803b29fc36e89af0202007206cc50301b100ee590803a82832db45a18b6701ba05043f28a8b172d05065b68b4316ce03741b58c1e8227240c3d88112827b140c02f407396d21a9403e820300e504ee33f810d8f22043207dc0ef0672229c59b83f91932324c79989c719b61e5407180fb078904c666d879501c60e3407dc2cd01f6040a07cc0df0cfe03e2090c2cd07c629cc07a40f99e660484194801b003e2cdc6638803067a03e407a83d082433ccc1948b3710061e54071838d059a03d408188d7196a225a08dc39f0c69044e4db83e4821b038c59b83c5100603d416640759e660ca459b880302da038c1e282cd01ea040c0558075112d041e26581150a41040e7e2821e81f33f0c16740f59f86087a077cecf0901038e7e582d081bf139418540db8e1a1dea06cc48f0ef902be64f84ce81430efc24a408399e2020a045c2db16f100d62fe803480772cfc01d4045808a2db2044c607020501f60448b6880db1264077402d8e5600b2031c28316f100c613880308097078c305810e806b0b1407f402f96e218f41d487a303b629b4239831715da09dc209840d08221a6420b827b042e016c025807d06ee05143394019893217541cf833b080900465ba801900222de45bb802d006a2dc41d4802f16d6175c15d81d7044a0f0c2508b1316d2018c0088b7716f200b45b883a9006a00640178b6b03ae128458982250bae0f0c2c982bb03e218f4347806d08560b6c0cd8b4308aa150c045846b01b2105c26e84ef07a60f7c1ae832f0466041a031cb670fb622743d88305073e1ec45b585430b9a26dc42386a50146161a017cb79005a00d40088b7116ee0ea4017806316ce2bd405082030c462da41468aef120602243ed832719e2179c041827e8143018c5b3802f16f2004400c8b770fb62da457780dd12061ec467883050106211c352839f00e7173449c406396f200b401a801100322dc45bb85150c7a2da42d08027001b0e7c58385430942080400683d3030500be5bc802d006a004400c8b7103e23d5476c8fab16ee34741028f2b0b26140c3178e09021a3e5c5b48df3086a182433885a11bfa38dc0b58359054e01ec30c81bd0ef619fc0318b6705be065426f8ec51662197c76680af05fa336459b8cdb02be1e54017406383b6145431e8090807729a45788696806b00640088b7916ee3474102802d16da38d45b48b711db20e2c3f8803b1eaa2d0c37481d50b4202f40f0822b16d621b4292830712422444031859305c21e0c6d38bc100e63e5c41b881b074a297c52c8db91b9a10d4056899b1e2e1a7401a86130eca3324272820916620ac478f839f014100ee0088b7716f200b41d48b6d11ea0e9c22386e906660b4c14080db01be0a1c5b54023836e144200ccb7516f200441cf8b7116f2078c011860700762da400c80d10fb62dac15d80110bea2f5c053802d16e22ddc02d838908e60c5c1be40cd9206033462d40d18fb62bd448187ed15de148c5aa80cd96221b9c3288a8f103e2ef201dc02d16e20e2c76c801915ea2de4011860b1eaa181c7e585fd0bea2f5c5b481e300223eac5bb8d1d040a164c2ea839f0c5e11cc18b8b6b14da36e40868f97080e2efc2d0840d082a1f6c34184350c12029471b802701d6332415382e900762ddc5b8839f004e1754536841103b60ea431e8aed008a0ec410082dd07920f340ab854f0f0a316a01dcda505be00d47628c9f17ca05ac3868b310d863b34057867f166e200c3ca82d1071a0b3430b8fc3131200ec191401996ea2de4008839f003100764368afc80332de4011801117ae17d45b8801d05760064053cb770bae11cc18b80a308162ecc206841102fe094412980a70ce613ca036cb770bae02041b1880e80cf175c23983170146045c5d9401996e200b41c4805b0046007415d8b7916ee175c0088bd70bea17f45b383a903c611cc18b801901460df41bb840b04421fdc3f885611626011416e401d805a2dc41c58ed916d234741028da7074a2ddc5bc801100462f5c2fa85fd16ce182c5b585a11c6e0a9c3b2843502ea33240f1860700ce00747628be50e1a009c57787ed07523d547e58fab0c5e0064036860b16aa078c4d88ad3130627e41a2406d9b723e5c78b8df3006a0ce46fe806d1f2e140c5b585a11c6e19c47048ed916e23d547e587f715da046c0c18a811d8a12241eb8df317ca0dc478b8dfd193a1c3419c816b0cbe0ac45988cd90cfe3c7c3ce82b9059101b6158816b008a19fc598806d08e6172c663893705ba11440a0406d8f223c7c16882b906d1007607086e7026100665b88b77062e11cc5bc80230c162da40338aef005a00445eb85f50bfa2d9c3f68b550b42009c31e860703c6006400d801d0096016c1c485b106ee0df42b087f70fea01140988aad0b2a0b745698233030627e418f86eb0b5e0be45c1845106bd019e011802d16ce2dc431e801116ee2de41d485f517ae2da42c981db0baa0e7c239831716d62bb413b831f14da101c2d086990b5e10342448027082e016c022867306ed011615084a880472dd40368b7903c62db43748b7716d20e545b5801116e2164c0ea8bc114b2095402281211e2e1fc41368911124202f443688f50a6a078403984551eaa112c69985d71c6a2bd434e80eb029e203c03386831be63e5c011406795ea1fc406e83671036) (ReplayFast.packedGroup 6 0xd9464e865f01ad00b62d48ec319263b6446c401596de2dd45798009005a1ebc0198ec3001236e45b586711c12002c5a18e370986004c6d382ef005a22bc0cb84370c12332423f8b750f5e054c5bc8b67037a3d5402781b316ee3eac2ea80150ffa0f0c08c82031069013e5a18e37001236e40098da705de00b44578197086e18246648b6b0f722dd45bc8b6f0ce238245b382a5037a3b0c7aa8b77004e2c7428c8203009e1ebc5688adb15ae126442181190ab5013e0278f17164a1aac3e8403396e62c9452d895b0bd22dcc5b78975073231dc33e87f502ba2b340e8402d96d62dd43f68b6f15e625d40168b73164a296c4ad819f0bda0baa016cf2b1d8600246dc8b6b0ce238240058b431c6e130c0098b67037a3d54281802d1e2e00cc0d981b116ee3eac7cb8df305ea05d4664847f167619fc0298ec30b1a06ec59b88030f2a038c1e282cd01ea3ef40288b70806700b478b8b431c6e2dac0048b750ce238240098b67054a06f47618f551b7200cc5bb8df305ea05d4664804e80a72de400780910189013e7cb85031e56002c71b84c308fe2cec33f8b790baa37cc1cf8da716ce3eac0138519052e003c2c681bb166e200c3ca80e3078a0b3407a81031f7610042e58897138e3ccc0b5865f193a0d946998125023e22f416284d9095616cc5f4403396f20e7c0048b6b1686004c5b382a5037a2b4456d8b770236175426a822d045e009c58e8b7100620f34536403186ea168c3458c41107500b65ba801316ce06f401681b116ee2dc45bc85d5073e00cc24f8ab3006100ce5bc85d5073e12c420283d50e0900b65a08b3f16de2dac4ba8af309ce077c5b3895b16860a940de80270a32080c355802d05f500c61ea8a6c80532dbc52d895b02ed004e009806b16dd00565b78ed91d863cac2818f9718ee3c5c6f98b3b110619fc5e1801480272dc45b78b750f6206f4009802900622dd45a18013037a2ddc09e8b6f16f208940eb849f010e189416f403196e631da014cb6f12ea1ff45468b7703ae00a2009c7db16de2dd458280eb16de00cc5ba897516d61fb40148013037a00c45b78b750f622ddc4ba8b6b0fda00a40de814d027e254450888e9010609fc5bc839f13fe06942a1403180620a3409e8b7716d62de40068203045e080408c811280632bbc190401591b2049c453801480532dbc5828b73164a296c4ad887480273b0c5a18e37001236e45b586711c12002c26180291a66041c2658609199211fc795803316ea1ec40de8b6f1eaa140c018803316d62de45a18b6f16ea06f4009858902362dda018cb771f563e5c63b8df31e2e220c59d8bc30cfe049c02881bb1f7a0432009c0c90fb62c1457489b705f2254425281ab00620c846378013036a10e414a401384fe222c0094031960a0a3432a8623164d00a65ba8b6b0fda2dbc4ba8b050ba6014c5b780090ba63cac0198ec3168638dc6dc8b6b0ce2382400584c30fb62d0459f8b750f6206f47aa850300522bac7d58ed91f2e31dc6f98f1705ea05d4664847f17ca2cec33f81a7064231bc0e08b1b00620ce40dd8b37100605b407183c5059a03d47dd8fbd157a240c03e804e83832dbc3ed8b0501d6044a029cb73164a296c4ad82eb033d00c635b89251dda3bbc2d4878d00621a6c3bb86d511fa0712028cb6f1db2140c7958ec3024e23640dd8b37100605b407183c5059a03d40818fbb112e145c0e0402996d600244928b6f0ba62de43ed81bd15a20dd4014884b00a2255c4a8827f18de0a6a028cb790f62014408d8b7680673b0c5a18e37001236e45b586711c12002c2618b750fda2dbc58281bd15ae2a2c0e58b7516ee2a2c3fe8b6b16de174c6378b6b16de1f6c4ba8b050f620464532890300a600ca0e5cd330192132c0838609199211fc0f281d316e62c944ad89b1039507967d58b770ffa2dbc4ba8b051d863d547cb81e716f200d423985d51e562c1c2818be9073e07fc2d98a6d0b5a0f5420683231e2e2cec2c681e483cf2dcc1cc86550ae5074e5b58aef16ea2a2c5668b6b00121f6c5b78b051512074c0f38a970bd9079e5b78b7515162dac54487fd0fda1f6c5a08b3f12ea1ec40de8a6504de240c02987c3100a09cc0ef804f07ca204c40c86b504062c6437741d390962ec4335883e8397074c0e541e58cfe06ec08641e3854a06cc3a28b1d10ed077652d850083a72dbc52d85a714820a4401c41cb96de296c23781bf0c51070e5b78b730a9a05e452d895b147d06fe52d86a313bd034e71b8cc91be6034a0dec1e316f106de20e8364835f06bc26541b585e62d9a0d7c55f1a6506ae0e481c7013106a62658db916ce3694341836519090696101809a8077242401d407787c201da0d1c1d51851067621b82d4820f041c21b419b94be26c427541318a063cac46c82090261036e795850316e20e2c06d412d955a1ba45b981490d56297c5928419114a04b20ccc6e90d3e270430d41958576095a0b8c171059900be2ea8b7102960e7c28a8035005d064e6f98644826306ec6498130809f1f6c027418f914e061e3c88b371006038c07a82cd03070f145a2838c82632cdc79983f9138e04c20b8c0f5037629ca0b5c3cb0cb5057e3d8830482b308040ec4145964a2dd20a1caf904a104f611c8026802b2cdc401879501c60f1416680f50206283400a889680eb289403a413b9926)))) (q (q (q (ReplayFast.packedGroup 6 0x1fb400180c90292248c544830316e2012c1468c5b062e076c55182010cc2055c09183b301d100065b88b73001e1bc45ba87ed0006018c5b38b7916ee17540ed80490002005c12083b312662a2404b820314da0be45b98b25106a1aac3258056801f3cac5ba80631b4e0bbc5b386711e2a005471b8b7900063d540048db91a66132c08383651f2e2ddc2ea8fab16e23b641c5863d006a076c10080791c1205d41538cc90eca003c0de85f500362dcc592897515e601f43fa8ae102ae0fbc027401b9d8a2f9419c80df00a219fc64988d91786020c642400f9db22dc41c5876516f22d9c0ed80791c1218f410084730baa3cac78a8b731c6e3d54024824107660cc40078a6d0b5a0c246f982090b62085406f801b193a19fc663865f008632647a08c9300e9020e6e584010422063a03ecaf30a9a2c4203cc0c9057600fc07440439eaa1d9410480df114e010a03bc1dd16e501ae7aa805f07c6010a015cb730cda3c547aa8473005601ac6638ec50f2223640718c930242060a035cb73136205e44f485aa80c72dd426f8b7280bb04dc01840539eaa01ec59d867f0f22038c0c182cd01ea200c59b88a71db20822028cf2b1e2a03e45b9404f8d561ed2024c0c90c7a1b2a021c67f030d00565bc801509322dda019c0b5112900c60248389085d00b65b989b101cd00565bc860700062dc400a820f16ee2c1c00c85ef006d00560018b7116f200b45b98b790c0e00540e481c7086611045b584df16e900b65b3808916ed00560018b71066a2de43038b77176a159c3ff83170a8a14f400a8b7509be2dca00acb6b044a183439280f106fe042a001cb6f000625d402e401381920602003cb6f12ea2dcc52d8b75025e0e62001cb6f00061154003400b94fe03f2001cb7116ee2dd4003800316de004c005869115162a3400a4025873e11cc01580a680272dd4003800316de2dac00986910fda2a2c00ac7c301c1004e5bb856716f212643038009004e0e7c2ea8361176a046c26a8063140616cc116822f00f2062c0c6826708e600d409c8013087206cc45e89430b460054012801f16d22dac45d8264804b2da45b588bb04c500562a383cd07b2030c05c848480272dbc16f8b74800f2dc40038b770b25002e5bc84990a1d001e5b88b6b0b422dd45bb8b79073e11cc0648ec3001236e45b586711c12002c71b84c316de25d42818f2b00063d5418b84070baa1e8c01a870f042a3e5c20a840d00260b842588fab0b660f546f98f1705ea05d4664847f167619fc01285031e5636e45b586711c12002c26182f502ea332423f8b3b12ea272c7d58a8b0fda3d5449180bb000e369c1778043032e3b6430a888300290096699832309961e4444180e317860e342c68170802b2f0c098401396f217541cf83170e1e076c23980c90ace181c24c87090b3e0f3411685a3004a280c5a5400792ea272c54582e116d624942e985e10fb62f8c6378c5b0d6e2c3458789d511521342001c01300062d0c5b381bd16f20a94134400396ea2dbc00a84bb16de06f45ba801316ce2d0c5bc80151f562ddc76180091b722dac3388e09001638dc2618da705de00b41ad84370c12332423f8af31eaa000c46b88af0f5e32145e1847d000e37cc64e865f0796028406c8f970cfe1e4407183c5059a03d44018b37057205ac78b8b71164a256c315880b17d201dc31d400796f22dac01381e2800706f400a801316ce00c40d681b116ea2ddc0018b79000e000404c402d92ea36e41b2802d1a6626fc2af402d9b720142003cb6b16f21fb4027809b040602440624003968638dc0048db900262d9c0188b7516de2bcc0d98df305ea05d46648fab002a2dac3f689750ce238240018f97000e000c5ba806b0029001e78b807d1786220c0d785ed1559000e0048db916d619c47048b431c6e06f40098b67006206b40d88b7516de06cc5bb8df305ea05d466480271f562d0459f82f912ae256c13f80851f2e2dc47618db9001638dc261847f00063c5c5bc842b16de2bcc4ba8b67054a369c7aa85031be6014c016858d057200cc02f8b370cc601bc07f867f100608bc24f87950762018c07185b3078a0b3407a85b90b96331c04780c103de1ef4003831d0cb219e2018c01516d62d0c5ba87ed00262d9c15281bd16de009c58e8519040600c4041887f13fe013c5458a10810700c47cb8b4316f206f40098b6700122dd41528015004e14640078db916d619c470480d3163a3eac0418b7916de2bcc4ba8ad115b62b5c5b88b7709322dbc5da83750232056c0b2883a810701f40358f1680fb3b0c6dc800b168638dc261847f16de2bcc4ba81bd0b1a01f4532885880fb16a47618f55131204ec76c88d880d72dbc4ba8b2514b626c443486ab13bd00a65b78af312ea2c9401440319f2e2d0c5bc81bd00262d9c0048b6f16ea0a9400a80271be6146400782031d8636e45b586711c12002c71b84c301a611fc14b8b1d1f562ddc3f68da712ae256c4a88f170b1a01ac00981bd16862d9c15280270a322dac58e8b7915b62b4417c822f045a00240188b7080d701ac027887e80d73c5c6dc827f010a000c5b8802d006501461b28d3315de0682027cb6f12ea27ec4fa8a650f86293a019cf5505722cdc4018f1716f20e7c28185d500be19fc3ca80e3078a0b3407a8103198e225c20982bf006634cc08f81288067) (ReplayFast.packedGroup 6 0x2c5b3808916ea316c4be897b0eea26ba005cb730002001437b8b43131a21b45aa801a800b00245bc8b770bae00043f8822500060aec0028b6700162a8c5b8863d16ea003c15b886b0fda2eac0c4846b040209dc18984f0801f2dcc000800f13622dd40128c288017000c0028b67009a2dcc00789b10016002415d8b7916ee175c00087f1168608945ba8b2518b62dc44bf897512fa25ec216863d0eea00943f68a8d17562f1c0c4846b0402203c20b863706ae0be43de80a8804b25ec4be8775168604b2002c0050f4a000443588f316e62dd459286ab112100165bc8b7700021fc45a18b73000a00540364005800223cc5b9800f1362002c0048b7916ee175c3f88b43044a000c5ba8b2515ea1ec45b881b9085a28dc34a880f082e005462d8a4916662a8c214816704f60cc419b8005061a02dc1be8b87030a01a451d82770cfa0ab404e89cf17c6203458b864d119616ea00acb7515ea2c943d881b911e625f45aa87750e260644448400f80122de45bb8b7101460aec2eb822503b60c5c0ca84730402088c4d98429134206140a1400b80122de45e88b67001600045bb849916e6089430385d7088a23cc3558a20801700040048b7917a22d9c479822516ee175c24c8b730c0e11143f88b4300062dd457a87b106ce06e44278a3716e21a5419a8567085a0174407816680132dac2d0800180062de4000800916d6009c00581bd16ee1a3c5b3822516ea2dc441182690556213c02e8066801700ac5b3800900162dd43ed82ab109e000c5b88b7716f22dac112800100ba019a005c003002a003c5ba802b16ce1f6c012800b14fe2dc457a87b100122dac5bc8b770bae0004013822508b2240c06e89cd02be1b7438c872d084e213c3a78aab1782293409a89c112fe2a3465f82f1067e207c40d876b014a02040188166804b00245b88b790002009c5b58225005e0aa4012402f80122dac5b88b790002009c11282690bea0092015c00916d62de45bb8001004e000c015402d8782024a005c975039e1a44546800b124627045e0898f126500ae15d80cf01d20ea45b8400f80122dac0008b7716e2164a004c00300022dd40048b6716f200540168aef16e22ddc28a83a9001e00bc0de852315462de45bb85150752003c2fe81bd0c7a1164064804d054a04d40a5802b08e60c5c1d880990c3e2bb42d78699008a260405f8a2906f900be5bc801516ea1fb40168003000200245b38b7115de2ddc28a83a9001e06f467884590fea2ab42ca8b1115a60d5417c89f90dd5003e064804d054a1164007402d8012000c0008b6716f200bc5bb402b845e0312007c0490096023418d81110211002600a800916ea003c0de80d0801f00545ba8b7716f200045b883170baa009c57a87db0006003c00a8b7516ee00045bc800316e2002457a831707521f6c116822f0c4612441468591154601fc5e9402585760092007c00d07860cdc172859080130024000801516ea2ddc33880031c6e36e47cb800f1b4a0bbc1578437005600b40de8b71006a3c5c5bb81bd16e20c5c5bc85d50a060e7c7958fab0fb622c423984071c1205d41538bbf199204741be8389198e097c029402d801200ac0078001002a2dd45bb802715ea1ec40018e3716e20e2c0168f1716ee2de41cf8b71062e36e46d282ef055e10dc6f9829f012a33242ea867111621c3c704841311062f0c0194035862e2de42ea839f15ea1ec43ed87ed164a06e4378892319e20164036840907aa2fa2019cb7716f20e7c7cb85031e563eac3d8890300e63b640558042805b2de41d487ed164a06e43788279051a188c006402b801236e40078da505de0abc0ce8437000200545ba8b771f2e2de42ea8503073e3cac0138fab15ea1f6c34186711c6e000c6998365015e33245dc802d037a2f5c2fe85f506322dc418b8bcd14da11cc7048413081a32141918bc300a63c5c1ea8be9063e1ff419b802a805b38dc0048db9001e369417782af033a1a0c21b8d3306ca02bc6648bb916f200545ba8b770002140c1cf8f2b1f5619c40018f55032637cc5e1807b16e20e2c5e68e09193a197c07780db09be3c5c76c80fa80570cfc2c8400f800600045bb8b79005d000600a8b7916e600045ba802b001e03b45bc800116d6089400185d916ee2e6c08b83bb030a01c200dc6dd150a2a1a007cb73164a2dac71b8003001236e469980c90576132c00d868f054a00cc0de848b13621fdc5b8842d001e2dc45b989b11a66006c0268b2515ea073452f84bb140a058c075834d02a225fc519400f9b4e06dc0078612805700ac5b3803516e62dd459287db15ea00b2015cb79054a00045b5802b037a09a2015cb73006a03b40018b73006a19b45ba8b2500022dac78a80151c6e3d540048db91a66032415d81150996041c4cd80ad199201ec5b88ed9071610b4104805f1f2e19fc7d5802a80971c940d6806e806b2de40008b6b0bb2089400182bb0146045c1258b77044201c2019c0c900662dc2018c463006100ce5b585d9044a0aec051811708e601e41258133076a00ca00dce0b16d636e45b38da503520d9420d401396d6176411281950866004a000cb7316ea2c943f6800100362dcc35587c3181e27a40cd401b96e626c44bd879f12a627bc3cb400f915e233455b4001802a2dd40318b6716f2003c0008b770baa06f45b986f119e2)) (q (ReplayFast.packedGroup 5 0x15941e6825c80072de42f885f916ee12642eb8b6f16ae0cd4293853715ea00dc21387c50436000c40789810452105a002cb7716f212642eb8b7316e22dbc5ab800116da12cc340802316ea2d9c3d88af511e6100c39184ae80030004002860b16f100160008b79075e2ddc5bc800916e6001c4d885d500022dc4233831707fe110c5b78a39000a2d0c3f880d516ea0e64579828d029e101404f8017068622cc2278018800f00140068b6b10c62ddc0048b73000e2de45b8800116ea2c943f68013001620bc579844308ce0c5c2ea81c307fe22d43dc8ce080272de45b8800108862dba006c00516861fc45bc8b71000208940068a39076e053c5ba844308b500365bb800916e62de4112814516e200045ba8443001a2dbc4178028801300045b88b79001225d40028b430fe22dd4579814f16ee004c44281d88027000410e8b70801300045b88b7908862dba003cb7900022dc40038005123e334c48c8b6b054a288c0d68871002600240678046800b00045bc83af16e2110c5b7897508ce03545ba800504060894116822f110a0874459839916e6113c0b9828d164a256c43986230622006c5b5807700ca22d44f889f30755006e00c8b76800b2dc45bc800108ce001c06a874519a206c45bb83170baa0564659800116f20ebc5b88b7508862dbc4ba8b77001a272c51785cd15e600145bc80c4800b2dcc4ad800480331754656840901660bfc180831f0b8203cc2de4005800a05da006c7fd03b100260048b6e801712ec5ba400989762dd2003cb7100022ddc5bc844300122d9c00340098002035410e888506920032002cb730d5228242df4003862a2de2000c0011686000c37b800514fe002a002c00516ee2dc400485928017040400e82cb1499002600085a116d5000e001800500022de40648b7716e20ea45a187f100122dd40058b6b044a0aec067842d0bae164c00c800516e22ddc0058b6b0b262de406782bb16ea002400080030fe22d0c1d48af500360a3c01b8277042602940cc80e50199006e57a87b111e62de42eb80cf044a1fc45a181d70116108c1e1806d051a1abc25f897b0eea206c40a8505083e1f0200ccb67029618f42118aed040209dc2fe818502d2084c12680a50332039462d8aa3134202dc07b827b110201742328216801716840004009800600145bb8b7116f2181c00c80610eb900160008005168604040008005168600244be897b0eea26ba004c00316e600040028b7116ee2de40058aa30dee00242eb8b43021e11d453f831702de006c57f8a870d4e055200dc3370ad9003e1098276801700040028b4302020004002800316e22ddc3f88b4316f2) (ReplayFast.packedGroup 4 0x2db43f880bc802700045b689b10345003e0008b6d019618c44c886e90a69002e0008b6d0fe202f2004cb7516da2d9c004886b10da0054005400d96e22ddc5e6800116da000c4d88b6f16e22de40d186050741002e5b687f11686316c5b38af517c60d9c37f881b0455001e0008b6d12320b1c0518005001d000e0008b6d16de00f45b8838b00aa000c5a18b73000e2dd476c87651f2e01345bc81611a66132c3f88f171d8a36e471a8b771f562f34006800b16f22ddc5b78b7116e60ea40008b6d00062d0c5ba80cf0fe20024435886d16aa316c0368be315460a343d382768017369c1b288f50dd202c40f081d50076142429a810518b62444490881b19922c340f48dcd17ca184c19c88d91926002c5e0814700d500365bc8b7716e200045b68b4316e6033c3f888f50dd2078428480050115002e5bb85d700022db43f88b6f08b20ccc2fd80cb07ba17cc17885ff04f605fc407894b070609640bd821a80132db44798b430fe21ecc2648c670dfa2f8c2ca841f02fa20a4282400796ea00040018b6d0dd20502002c00116da0184063837a80072dc45bb8b7316de2d5c19a845916f2175c24c80050bf217c40038b7316e22dd4002800116da1f5c479851d0a82000a003cb67009a15244b8851b070a0e1c067843909f21f1424e828b005a))) (q (q (ReplayFast.packedGroup 3 0x159c24c800596ee175c0008b6d123e0b1c0018a0308e6028c0028949062e1e9c219805b11a62ecc5b989b1164a05e2001cb7900022db4004800307de068c001839f16e500261d7800380022db43f8800316d6218c05e400396ee000c5b8800116da2f344d88b6f00120ccc0d1400996de00045b68003001a2ddc5bc85d7001201345b88b430fe205845e680150016080c431886b10da31140098b55089a0e842f985fb07060d5c333800f003e05fc0fa8248802b00045b68003001a2ddc5bc85d716de2dc45a187f116ea05845e680150406218c435886d188a1a044078b5518b62a8c00983dd001e00840b340158002) (ReplayFast.packedGroup 2 0x32002cb73000a0e7c5b88bcd16ed00160008b6d00122d0c00189750fe22dd44e582e118b6073c5468b71154628dc002822a801300045b687f100022db40048b430dd208aa006c00300022db43748c6d16c6194c034812b0c01002e52d89b112b62c945e0868500721c4c4f381be801301045ba8b7716e2)) (q (ReplayFast.packedGroup 1 0xc4ba87f116ee164c0ed800704561bfc03e8b74800b2dd4002800116da000c0048b4302c225d43f889cb039e2a345b88a3700162ccc11580cb058e) (ReplayFast.packedGroup 0 0x2da45bc801100022db400185a116d5000e0008b6d001200145b8803f1686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008004000000080002000000000000010008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008004000000080002000000000000010008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008004000000080002000000000000010008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 100, 157, 175, 206, 219, 230, 235, 242] 0x4084008004000000080002000000000000010008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
