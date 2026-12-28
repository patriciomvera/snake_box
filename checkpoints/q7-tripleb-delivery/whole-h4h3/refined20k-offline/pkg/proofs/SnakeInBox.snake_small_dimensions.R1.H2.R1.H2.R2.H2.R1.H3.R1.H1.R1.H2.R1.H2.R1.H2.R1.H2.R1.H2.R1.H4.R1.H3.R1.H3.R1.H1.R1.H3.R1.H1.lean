import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c619c32863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a432849) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x2022043f841) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0xea19422825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b432863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb1d5c2b6)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd1d9c244)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b724c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6584b)) (.fork (leaf 0xd619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5b036)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e42c839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc4782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b124a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda19426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x13e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1101df)) (.fork (leaf 0x1e61d439833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xe619431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac668cb)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be35c63897)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4e01c)) (.fork (leaf 0x1822844f891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a869) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x340580a012223846010) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e27c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc5588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x123816)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea354698c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b9370)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xe61ac31843) (leaf 0x129822))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10f19b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de3ac738e3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e234466891)) (.fork (leaf 0xea1b432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb7d68236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x124818)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe35bf37c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e22c457831) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d21e434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcad8e240)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x1c22844f899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd9dac248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b2354698c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3ac728e3)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xdcdb224a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1a432825) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6d66234)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2c4568a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f42e83d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3182b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x14227c48821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdbdb024a)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1a432825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x13e25c4781f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc29833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a3144684d)) (.fork (leaf 0xea1a432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f89b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb0d5a2b2)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c434851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12689c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1b432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x12223c46889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a432849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120810)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c457891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe3dc037e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac32863) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc48831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xca58d240)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x85)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb255d2b8)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c69853)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1d439853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1d239c728e3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xce595242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635469893)) (.fork (leaf 0xde19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbf57723a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1de2c45782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdc5b1360)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1a432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xee1cc33857) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb6565234)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d63346588b)) (.fork (leaf 0xe619431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2c45788f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x123896)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1e9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba24c)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3346284d)) (.fork (leaf 0xe61ac31823) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x122894)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdd5b3364)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e234466851)) (.fork (leaf 0x1ca1d436865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc778df)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb8569236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac5786f)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x124898)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x2022043f87d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc8589310)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe3dc024e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c668cb)) (.fork (leaf 0xd619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c668cb)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x87)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1de2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a22c448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12581a)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432825) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c71867)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235469895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b452825) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61d439853) (leaf 0x13583a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc05792f0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb2362)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c234466851)) (.fork (leaf 0xea1b432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11b806)) (leaf 0x1ea2f45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xde19c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd65a5348)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13225c4a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61b43582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5a034)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434839) (leaf 0x128649276))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2c45782f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16625449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3544a855)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12789e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xd219431845) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239462865)) (.fork (leaf 0xf21d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb155b2b4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b45588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd159b244)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb956b236)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043f861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120890)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe45c124e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ba03ac07300ea27d452c45a5949a16b437886c28b470a1c38f86590ca5168652e871f0b3f27d44ef459d8e0e1c2c2bf459b850e196434e86528b33085c55382108b2f0e041be826e8b2b27bc4d58a348b271e6c3ce8a688b2327d44fc833c8b1f244c48a825a8b1b294c2b781b3030208322c5c3fb0a25162620685350a0d161e47188e714d115fe44c857e8b0b235c4688a688b07296c50487e712ae25022c0c24110ea15fe44e82708afb25bc371407580ea1d122bdc6e915d61b8a2bac113022a09ba2b1ca510a6e155e04781cc8aa728044fa850e8aa314dc283454f8a0e1536191832104ad152e52881d71536074a120ca5910e2090443a4549862e0c5412b453985d60bc413744f99dea3c121acc3591a6d13c61ac8d3489cb0d6469944df86b234c226ec3591a5d03ee07d8c4e89b703ec62644d981f6312a269c0fb1891133e07d8c4685530aa462044c1855230fa253c2a91879125e1548c3a89270aa461c42bd857a3092247c2bd1845120e15e8c2089030af460f4451857a307221ec357178510ee1ab8bc0886b0d5c5df442f86ae2ef2215c2fd17410c9e1938b9088430c9c5c7432986522e0a1b0c32917010b3e5b98361059e2d921fac36116c10fce525809107e30f9c08243eb863a095a1efc66f0dcd0f4e52b84c705020b721e1c6ed0cbe1b021b5c0070f361dcc3e54369850a177442685d686cf042452543659a963534141c28314ad0d6669580011a590cd66138665185100c652581050062042a189c2851096218c52c807300d90bfe48b891904b50be652a82c300a60b2a04ac09514a10af660c828718350aa661a8c3702bb19f4528815d14b50a5e6288c53052b1a6452640fb98860a2c62240f597da03d45f7400b80162ffc5f68bef052a002c1aa835717fe03ec5d98bc317aa002c6008bdd17cd0a565e38a93179103ee5f78bed17522a245d5400b86ca03ec1ab8bc506aa2edc19a8ba7064e2e5c1548297057a0be417f829500163c0c7808b268017002c59a4295852a2d0a17fc2ff16990be617c8b5a857b0af45b54297852e2dea154c313171103ee1ab835505fa0c9c1948bd917b62f1c5e48bc317662ed45d48bab17462e445c180fb059e0aa45b18b6516be2d4c0e08b5081f72dcc5b68b6f01f60d621b2cbdd17d50d861b08b4f04e62d421b0c2a916a50d663138a4a86af2ee41448bba86ab0bf419a8ba485fb0d541ab82fd059e0aa45ba8b7716de2d8c5b28b5f16a606fc5a8435786522e121aac32717250cd619a832906262e1a19ac32717290ca65be800316fd0c9e5c5828517190c4e14b82fd16f10a5e15e829716d10af617c82bd16b10be617f82f916950bfe17f83131e023bfc592431380162cca17fc29516810bf614b82cf16cd0a5e15e829716ad0af617c82bd16910be617c82fd1dfe3bf459142fd80162cc217cc295167d0b3e14b82a916a90a5e15e8297168d0af615e82cf1dfa3bec59042cf80162cba15ec29516790aa614b8b4505520af477c8ef716390af60058b2a85530a5459c4297852e0aa477d8ef9163d0aa60058b2c852f2cec14aca45166d002e5208b288013002456b800a8527002456a800a85230024569800a851f0024568800a851b0024563800a800f0024556800a800b001453c80068517001453b80068513001453a8006800700145398006800300045388002850f00045378002850b0004536800284e70004535800284e3291c5218a6484df29145208a6284b7290c5238a6084af29045228a5e84ab28cc00542539462002a128c8f70015093e479800a84971ffc00342498ffa001a123c7fb000d09163fc800684831fdc003423d8fea001a11cc7f1000d08de3f78006845b1fb400342298f92002a101c687000d07de340800683eb180400341ef8bfa001a0e5c5d5000507262e78002838f173400141c58b96000a0e1c5a5000507062d08002837f167c00141bd800e167400241b7800e166c002419d800e165c002419b800e16540024197800e164c00241958006164400041938006163c000418f8006162c000418b8006162400041718006161c000416f80121614005416d8012160c005416b801216040054169801215fc0054167801215f40054165801215ec00541638aea00220b0c5510011057e2a7800882af1534004414d8a9200220a3c2970009050614a8004827f0a4c002413d8522001209dc28f000904e61468004826f0a24002413584ae0002099c255000104861298000823f09240044103848e0022080c245001103f60b8800481ef05b400240a982d60012053c169000902960b280048147058c00240a182c2001204fc15f000902760a08000813704f400040998272000204bc1350001024e099800080ff02a4002406b814e0012034c0a50009019e051800480cb02840024061813e001202fc09d0009017604d800480b702640024059812e001202bc0610009015602f800480a70174002405180b60012023c059000900f602b80048063014c002402f80a20012016c031000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x294a241c78714a511e6004857888eb11d423c8a66886b293434b899f0d7d00ee01d8a550b5e2932194c483086a30346078c0518062f74524811b14962fb45f98be106522f1c3078bc8886b10d45f687c114922f745f08329178e02d45e447f78462086233fcdef0cfe37c23faca530f122bd43c647f3855e0ad412b40c794b614fc52d815b06a9030e06380c304ad1fc64628b0711951fbe64086f519051fb620382568fc700242b485788217042c52547d18dda0f7a0fbc57b03ee1bc413847cd915222c453442e194ae0b7417082750f97015c13747c9936a1f1e4c58b0913051d563aa8b70886b10d45fb451d8a3a3b223e1c51d1d8d1f0621a8bf88e871d0c5ce473d8e7a2eb23dfc9ad13151ef65288091047e1d023dccea31d4a1ee426b8a5a8f77134425f8a668f733a8c4db8ea48f6f367c1798da08f6337bc44f8df087db08d41f687af8c6e041a09cca55058604e416247ad90220ac446347a9800a09ba3d3cd11046a343a3d2cce1198a32f23d0c8ab14d10b1e1638a548efb236446a8a55053e0b0a3bac7b30f0d1dc630687868edf1e5c3c4476d8502119a3b5ca550ed30b2c3b3ca7b058d1d961348a588ec729440ea874108ca0174128476194b2165c52c8305076e0d123afc15914a11d762c288ca8eb7226c44b8a688eb30994237844a8bc317843abca4901e229ec07646dd84d2146c223461b94a202442d3c53f0e81118634e86a304b508d63db8a53046a294221dc1b50366095a1cac395113e2962171c2e314ad10ae20184b1088d0d5e2308a5a86ab135436e42fd84e6169a15ec6ad0d4e096a154c09d026a095a087c84d1092096a07dca4b06ce2a1c08740f586fe0dec53340f39b3e0c046d040cf91922c2c462400b8eae1d6407d82a9064e30cc15e843b0856002c17e835506ae30546018c17178e2f740798bc718062e640678a4881e72e845da80f517922f1c6028c0317522eac079861b149503d65e18bb117822f5c5f380f517f510ae2158bd117ba2f9221dcbdd08762f9c5fe800b182d1d6614b8c5c8eaf317c637448f852e316a193c48f0eae10d45fe832708762fa23abcc13086a2fdc5f68bef1822301454a8c02886b0c9c5ee8be486530b3c5e64327859e10ac5e942cf886a1d5c3ac832706521d5416747598e862e7a3abc73d175d1d563aa8a4b16de16dc5b6475596da013c5b747539a3a001c68f47519ab200146ad474f9ace20446b4474d9c520fa471545ed9d3212e474d451d8bda3b1428e8ec28bdb17b452e474b9dca0a4c773443d9dda0024777443b88562f5c21e873d06aa2eca215c43b0e961d0c215474b8e7a2ec23a1cb99149e2e6c2d88a488e830734528473f949e27cc33187448e7b2ea404a8baa8e730a24137473784f60abc12c47318cde1b92395c00105461caa397c99d13091cae12f82588e531d2c527447f9cf211fc73d472782ba02540e641f78dbe07dc37141e194a207540e6808904de07840ed8a668e4b0224137472399a2334c3bd8a4e8e2b37bc6f88383116629621f5c31907d5075e0eb8a508e27261457b898c8a1b143452e471194ae14e413780430b7d1c3e52e8a1512162772386c36d026e0dca36ec28108b91b6e481890504b51af635e8a4c8db3295c1f386d580920b720a0ca5505960be42278447028202a413744b3895a12cc533425582b20732128c46f08e209ba114c2510452095453446d3816e02e412b46d194ae0fa417346cf906620f41384161800a05840af82988d9714e4162420f841e086455587908d9321c452c46b38a36100c28946b1933e268c13482c28d3339e44a98e7a8d1f22bc45a82708d1b14e417244018d1a10044c1468d9306244452d468b932e20144c244b98972268452a44ed89da139c10646898502295a2ffc3090bfd013e0278a5683d333440f48cd28b8321842e04035806a2922343c80304b51a0e42f86828d0b3b2c2a28ecc8d07200c46345ed9d863b142f689f714b11a063738adb0dc919fe45388a304e119f64028917130919ee487890d04b519e61708a568cd723ac3354677990e326a086c10d149519ce43c8a588c470fec3114671841e294a242c48514cd19b626a82e28cb7196c329466b8f8a28f2333cead051e3aba330caa3041d0e0e6f783831be1195e73c8e7b12ba257c138464b821e292a324c2710fb621e2084ca4b150a0422322c6971311190e6e18dd68c8338dc1468e388c733b3c31c463f9582143a31ec4030a1117ae2f58ed88c7317ac76b4341868229621f4c3e914ad18b634886750b45189e5078a0314d118963d987c70ba62942311c51b0a2118664a28a5a8c2f18f456d863e8c031a844c545ff8a36142a2fec7170ca50d061a08ab3068517ee34987a30bf31bbc37345f78dde1bcc53445f3851e17ca2face7908e639ea2f9c4ab08d612ec27045f1949a1b2c36a86bc8bdb3b0c2918ec48bd73b4c1488ed48bcf131c52d45d58e5e1cb412d45cf90ba173a2e9ca53035608322e8c697131d173e42d825a8b9b1b7c57786e08b9728145088a6883bf33440ef8cd28b8f294c350878e8423084452945818b022962106c20d14a517162318ab908c9170e3d9878a8b83217c12d45bf94ae0b9455b82e08b7b201c4c342e585ca295a10bc21714a516ee2858a5c8b730a8414d82568b6301e42f08a588b53111c22780a908de) (ReplayFast.packedGroup 6 0x3792442cdcb1bc9220e6e58dde90fb36946dd48799af6363a3a9cd7b1b29134e3a984d28e9f1d4c3a7487799ae33b243accd719e517b62f68cc090e732ac660476f9956331a267c4cf19350a5e14b8c7a8e97319463d4667852e31d232ecc6518e9137625388a31bed129e217889f1bc110be217889b1b9910be1b288891b790d961b288871b4d0d961b288851b210d961b2842f094e13746a0436586ca35f2217c65d085e220c682465d8bfa21f467745fd8bfa21e466c45fd8bda21dc66145ed8bda21d465645ed899e21cc64e44cf8926133c6444493852e124c63b429788a20a5c633417f82f2294c0bf876f149900ce007800d04e601242dc803280db0a1405b8073035201b22a3c6a511fe0a1c33a865d0bf90fd63ce829311be26ac4fe8a3480fb151c03e42cf859e2fcc1fa874b1815114616784510cce2fd228ec5ed0a39229e453851c915b17b44564953914e22b24a6ce771d11252e73a8e88929339dc74349479cea3a1a4a2ce531cc9250e7298e629283385439e493f9bda380a498cdeb1c0524ae6f68e00923f37ac70048f99b86376247bcd9b1b6123d66ce8db291e7137c6c3435999f20d62478ccfb06b123be6668ce291a7333c67244db994632da005c00b19250b3e26d82cf179d136e5e58be2887b3b7421e44c19db610f2247cedd1dc1108676d8ee0864f0c9c63e400b864e002c63f4329884231a2193c8d3091e136c2608329064e30c2469c42118d922c62108c6a887b3b7c21e45eb9da217aa28ecec10a3922b675f851c8f873af43e148a99d761f0a2f6ce970bd9229e74a85ec8eab3a4c3aa474d9d221d523a1ce8d0e851cf6713873c89e3389427846419c4619043a68e308c83190471f48a39bba227e6e4889b9b7222266d188879b1a22161b28d7889bf352426f44d99a8e1362269cd4509a51d466a184d28e9f34fc253436589ba1d3c3a88d3d06ca353a3a8c7511ab91d3e3a78d6a86b334341ac44979a16125a240cd0909011e9e68384808ea7340c21744dd910613743a98d010f4e344a3a9c7531a41220e675887d99aa21e665f8877995221d664c8873990a133e6398493852e318a228cc0907e90a5e3a58297099e124c6158c0708a10a5e14b8c548e972fc4333cbcb17bd0d865af836089f32d741b0443d89f210f43a58eea887b10f477944f989f2199c3a58ee88ccf10f477845ed8cce3aac2f68ea08ccf199c75a47558eaa3aa42f68e9e8eab199c75947438e863a9c2f68e9c8e87199c758473d8e7a1d3471a473d8c82390a278c4f10e9a38ca278c6411c811396272874d1c5d13963208e3c89bf137c27283651aad13963a88d6489bf1d3c6b944d989b2137c1b28d5489bf1d446b144d98e9e35c2269c4d309b20d946a944d98ea23582269c74f1add129e25384d306ca3542269c7511abd129e3a78d6c86b30d6425387a71a35129e3a98d28892f13c424b87a71a31125e3a98d268903139424087a71a2d12063a98d24885f137c21787a71a2910be3a98d228843108426c8329185e129a210c29718b10fd61fa84d3092e120461643f5852e315a1b0c42f0e7a1d0c210836107ea1d52438c03b149121be484865d0e3e194a434ce1b1c3221a470c83c91c3521a646c8a588a9f2974299854e8f43297429b854e8bb737bc6f887150f410f461e38a5907a220fc43a45d7850a176c2eb47318dda1cc23b8ca530f661dc23b2c9f313f227d43b2844e8edb296c299876c90cf262c26b8a568e6f000439b45ff850a02b4045806c8a232974184851b0bfe2a9c28848658bfe2972344ca51142a286c12a8a5a88cf26d452d89bb0d12119a32dc2870cb519ae142808f00d90966000825f07fa096222dc28500e60c2c0364009801228f222cc0090cd50f0e1e18a4c839b294422c845b03990c9652e83250aa116262c48a5c90c7184438c836890bb016c035837090b70ddc54383708ce3231c57288cc8427294c3388a9d0425142e52e8511154e142a084c109021918b648a862c81570a24055450f8a1e2972283c50714b9211e2888a5c88bb117452d47498e92293a3a3c747149d20f63618a4c867b0cf452c47cf80021f3a147c28f138920ee4a08a5a906f252452d48359286296a419c291145520060028800906324fc52d482f928e296a2bbc2930aed03b60768a488f1b1e3452947898f12294a301c2890c0520b643b8a58905721cc52c482980020962413c87514b1172600185c887ef20b452a4143850e050a19dc33b14b10cfe19f8a58868b0d1452c428d851a0fda1a1c34314b12096142806c81cf039c52440f181e22922074c0e9149103ae0758a4881df03bc52442c385862952411c27300650b061608a548533001414c445f88be296a40ec46714b511962328a5a88c7118c52d44e1851e1382031c00300c5194e143865283a3074452841d383a629420e7c1cf14a10936003824c83ab075452842df85be295a165c2cb14a90b261648a54858b0b1452a46bf8d7e293235cc6b914991b063608a4c8d771aec526481b904a295240cc29314690b9e1738a5685bb0b7452b47ff93c629723fec00914791fee4ee8a5c8f1f1e3c52947458e8a293a3fcc9e514b91f064f08a5c8f17277c52e4107820e292a082c105149514262848a5c8f0f084c5294215842a294a2ccc59914a518ee14285d68b5f18ec52545798f16))) (q (q (ReplayFast.packedGroup 6 0x124a228c33506c21142167c33506c20b3a240ca1b14321ee4434848089b7002c26d442f866a28641b0842e92a71ee44a9451d8f721472456c7b911591d563dc87548e9b1ee43a64945943625124a1ca1b128513c643484f08e7b21a470b873c8acf286c72744c594363942136c26b04da29621f1c53b098a0f8c121856708f12c860ac8142963f181c43088c4963b09fc1b64b1782e605dc12b47758eea294a580ca5904b62c043ea86c8962706040c182568ef31e946528cae8eef1de43bb8270961b0fa44748a5705020db2585ca4b07ce042c1b3808d0092095a584cadf051a299a583c7b30d561e42581c82b1606209a580c85110a6096a57fc38d027609ba57cca59060a165c1a0498193021e2257bca55006e25ba1c6c385071a299a578ca5505e200e4164486790ce262c577c9b514b50d462d88a4e869f0d3c1a8874095db294c0bc822f04292ba6529823101621e1a572c361066a124c3f7867695c30b1456fc2ed05de299a56bc53904ee0b9a56ac80915a723544634ad18f6e364c6ba8d7e958f36a46d587b71aea21e2562c5eb115218e455c49e5933e2792557c3e905b928863cb8a4e80170cd462f8aaf0015286e72284171c8d0cd65268335149d1ee63dc8a5686c30d845244a199432288452c4869949221a450d8a5495733b8c21e4aaf86520c9a4e7c9cf14b127864f0869714992ab626384a89557182c2da89109553296c140803f898e117201ac03f006a208a1aac35514b5188e52e85330c4519b652b82810cd926b651e89ad04dd2a9e12d82bd1533182c2da82fc952f301408d8c02838f0ee41d841c1838e070412d40bf817e02f44634a9585020f6c1bb4a938c0e182c12d4a0d94b2283452a4a89949a1bc421ac69708692a1e48089e6848f29cc52b423d848e08f44154a7d933e174253cc4b9149a11844c34a7784c229ca53aca4d0d2e29ba101c74504061d22539c27d10511b86376866f0dc1171612885c493f3020c4fc45258a4a29c628a851285ef0bdc1374a6f949a1bb432f83c315b220f2040c08113f129b603985fe94d712ac53349f794a608bc4fb4a6593ea1d22531c6ed04e1298637786e294bf3a0c74285f51cce39b2523c7d30f9d29167368e7e82a3296c0a884710b89282e6e78de31bf11d1e527874715ce1d22167cbdd059d13e65058a4e86c313e401d8360948736a442ecd7f1b25011e07680e910ba011c1374a3f81da011c0744a3d94b201dc1c08340947737bc1c88df0947314fc140836d158a0de251bc9f5149d150e2a185350f81119652d8357156e119251ace5b1cd928ce4f186be93c3087c4f04a3188421302381cc810e06320a517c115149528a648b8a288d1f37bc3478df0945b267c4c24a2b84fe1172514c7d50f9d289e10f8a4d133e0f0a512c2b3055a095a511c1a70352095a055c08501551bee64086fb1905288669c826d1a75150e50a854314b5287e0008256943738641e68e1a943334e41358d3a93b711b44ed4a1799a21ddc6694a13843a086c53346558caa194a506c7db07ee091c3394a0b8cc62932504cc051806049c096826e940f194c12d4a019bce37f24fcc06f104927de0bc820c8d7329344f186b914a5174e11885d293df26544ce8a6893cb11844c24435886a278e57386bc93c329342d6899f0de21af24efc39504dd27764dc87fc93b711ac53349d7933e1a5c4da898693a332bc66246b98d721afc10f82950b31192614c826e8b0329642c0857f0bbe19224e7c57f04e21f6c41649cd8bde18ea4e5c4bd0951272634b8a4c844f294c10d82270b312716529821b044a1e1a4e1ca4b019208c408245239402148c52c41ef8e8a07bc39449c18a0e14dc52849bf80d2019407749bb83a22a5c0e949b784b6268c17e49b38f2e1a4c3c849678a36259a4d6ca5904ce0df41a249ab898e295a4d2c18103060faa098c131025e299a3c6c48315e21e324d1c6a90d4a096a4d0c3dd01660ec24c4c69f0d36096a48dc57b0de61bbc31349118b560bf21ffc3ff07fa095a20bc91b14ba105c4888a5a92df0b1455882c892d729642ee89ff12d525b634d865a92d729643ef88da92a31f5c3e741f58f2e1a843c8405594b2177c3a481f5104d0146028805501dd068e29b85450ff5067e0cf81a30b2d253e4a7895104e125a64f9878a89d713ac4b3407980f229223b0ca5904d2111c22780a90ec1075e52881d51516075a4b3c5230f1523be3508999131d02ee15380bb11dd1fb620287ec92cb097441446238c4629724b1c789035629424b0ca5d0a6e141c4acc1b1035e095a4abc2611051241e0aa8142882b1054209825691ff146c28948ef806e05f441148e18c0a18ea1e6c3cd11c2296246ec9071212096a3f0c80f11890f263f088d9079229623f0c8dd14a909ae13587e114a9237e6fe8dff0706378c6e28dce91b7296446a86c88b2b294c34987970f1d14a652d846d0a522072149c8db05261e742ca40f1949203c454180ea9147296c29f84d382b21172240c87311de337443b835919e212043a788f31992134c6c0887911ee337c3a98dab10fa190c67a8dbf1ba2125c26c8d831b2e36b46e08dd3125637a44a08dfd128638444a384f112a639442f58e5f091e39c421e8e830c721d34454489f80ee03b244dce571cdd222672b8e6a89cb392c70f84e4910f37d4704442f885e) (ReplayFast.packedGroup 6 0x8320d6c1ab035a1fea517c85711d21fc233cca5705c62ad433c46178c2e292a4ecc27b060e255a4d3c84b15a5229e12b86d31045170e528853f04a912162e18a5288ff39e473d847f0909216e668877719a520de52a84b100f119963328a4c88e7023441240ad815a02bc12b40fb88e6121c52d826f12ba03ea41ac3c514cd173e4fa85ce9037131472f47eb8f32269c40c461b82b21192264ca5b09921172017c02f0c3629323ebc6130c22096a3c6ca5904ce0cfa30dc9d90ade13fc5278a530c3618445a84767820a2a34083432f94a6184c197461b94a61e5c3fa86930c26163c52d875f0c351b2e04a863a805f00bc2b78a5309ea13f4365860d1496295c3eb84fd09ea00bc2b78a53050e1b2c59b860d1496184c308825b09f613a43b38a5709fe1e3440687ce8faf1da40488a508f1b1e343f480930132296c5908a508f1b1e343f587e90bcd1e36141885a8ecf184c143861104b62924136833f0fb21f5409b814514ae2954258829f0a721d9c0a0476986e62ad41b846cb8ade29345a88a4e8c2b09d4137433f94b20d14541833e827b04f413745f384ce09ba2e7ca5904d229641e38344865f063c0b8832f14a50fde1e488c687db296c41b8aeb106900be2b7802f149a2d44527435b808604221a8c35114910d4e021826e865f1e5c4c4878886071c6c4fa89e68603000c15bc38b04dd09ae01c807994aa0a7c365402f805e29642b78a5309ea13fc27e86150c1a184c3088a49056e163c03c8a4e826f1f54135842b14a901e6525828714a61c6c4fa85cf14a2024403c8741046a16545264079949602440a58a57149601e41f3813704de15d415cc04302190ade27d84f5056e296c3af42b79552295a0b7c9f50e8904060488a5081f7000c138407996622942029c13b027e1da2017c56f0aaa158427a84ff005e014c5298079169a2cf4517810102de293c38d80fb1499040607a84bd14ad01e6529860d14962934527871b02061652029c56f149e2d44526405194aa09a40a040478fd21f3a017c10100f215b42b785550ac213a427d84f509fe13f418183ed149a2cfc2cb83031022294c01782b9056e254442588d516aa231a017c303149a2cfc1a9859710220a1c52983f7166e184c308825b065e18345258a490b2e28bc30886130c2a0df44d487d7114e0a0c1808051008e03bc01d802f00a6206c59d88d509c210cc4a8432f8f1a0cbc136860d149628bc30886130c2a014451f80ef005e014c59d85f314b6163c3e78a5705060d6a3c6ca53149a111c0498a4f0e362d2c2ca43f7949a2d4452743ed94aa0a7c52b435b87ce0b7a180c3c907320fdc52b804306020b7a1a9c59706fa2044529885706b629241f6835b06a618543068a2f149604340218a5687db231452b88e9149615d402183ed0f1a1c6c5274b558c2a28bc5aa47eb8fd21faa542ca5103aa2a140e84b3f949e294c38d8b3f169616525aaca4900720f1c07747eb8fd611725a9c3c716592d2646287e116910c0e1818a4d14a62d4c3cb8a4e96a7294c35087890e36293a5a8ca530e361e5c3fa4b4f936a2ce25a4c80d0ba92ce64038a7c8607294c5a483030e36293a181ca4f012602645a68b3914b629345298613050e184412d880d122e18345258a4906fa1a8459f85970aea03ec18189b5169d2d265268a5316922d2c52986a10f1e1c6c5274b4f933e263a5a6ca53149e1e5c526430394aa0c0c1e380390589040e11a810296931e5c52741018ade294c2aa856109ea13fc526810116922d2c2ca8a4e969708d43d98a4b0207040c5284b498e36293a080ca4f149a2cfc2cb8a530f2e1c6c52484ab02012d1e34985c2968b00e41374b418b82279a028c61500a12cfe0a58a50967b165c5a2410381221d0203cc49100f1040607a81290fea03ee52986150c1a03d407d8a53005e03c408181010d2629440d7853703a6024452587b30c1a1e4207dc0fb046a165239fc60d149501e619880790ade294c27484fb167a1cfc2b78a53167e28845264b3f94a62cf459f8a2f0fe92cfe5268b41167e293a39fca4d14421cfc223844f028a2c9a5a2c14b14a12d0e47e8a1513cd28be3068a2f14912cfe52987f50c2a2cfa5a0ca530d26170c525804314ad2cfe52986930b86165411a80fa967b1c6c5274b3b81f6040407a436786ce016c0824b39801e004c3af841502852cde30985c08c1f2ccc018870d04dd02d605a860f1495173e50a85cf13cd273630389cc966b06b45284b339496044c043810a81d303a403080ea94c31eac53049cb8956272a2a8ca5d035615420e3c305017a0f6c0e34b3187ce2cbe048836c8b2309a42c84b2d94aa09a425882c29657045c08c8a6696530c1c13f8964964f051c1374b258f6626ca50dc08f08b518f652e851b0c7911461678451152e2fb24a8ca5906762afc19e439987920fa41cc88cc8c371e3c3c482350c1a186c52545c38c1a170a4a0c28b04e1229e46e89508f731ee4453486990d22502272ca1b10d213923a1c7b90e851906434864091630cd4458474f94321d3a3a8ca190ea117f619a83610bfa33ca26cca1909b123ce50c88f286530cd4194429786c20cd414b4327866a0c9a2f6c33506c217b2253c36114320cd4253436586c20cd450c83651b75199e1b083350ccd2c8e1b083350bfa33b2267c33506c2133a249c33506c2)) (q (ReplayFast.packedGroup 6 0x33c2614c30704ad026e04d8740984f0db455f836e983f307c3fd410780ae041a612c33d00ce0d123a8c9450ea11d3e4a2874e892f251424b48f1928a23c21acc94506b10d964a28364890325142404c238502295a364ca5913ea1b22610c3a3074e0db260fcafd0ff110ee59a843b0b3e293a60ec5c3034e294260dc53f01120dc24a0c94104dd30661a8863b0e42293a60bc6ab0f661b8a08dca4b0162046c0854c1594b60a043b680a508b9304e529856f15d930462a685ba981f292c5abc09116ad0c36186884f14b11a9652986a50ee111a60ad8468981b0ddc02f836c981714cc2a087fe876f0edc18283b09813170414389d88b3f2974425859e9573297442b87fa91bf373c6f4893f16ea251c4a985eb157218e4454874d1d0639c440d8b931bfa237c603c7b11bb530061e483bd078e231c4258a5897ff1ddc5274aed94a62bb454789f6942f285c5274bfd99ba329443946999cfe3a0434c8e5511110bde5498a2e81f739e473d895f01f503ce6cf8da101e60bda56cc83d15b21b02332c665149d2fee52785dd0e421d125fcc6ef0de6161a5fbc71b16492fd6528823103a6028c3a0403f94b600fc2638bf3814a20725f8cadf0ed52fae21584b1015302a42274be984621d0201fc03f14b52f9e37686be921301a40e9465b9212196a264ca5b02b613225f2c6650f361bbc3614be3810a192a5ebc80f17ad2f8640388d50ce12f7e0ae859a8bcb1c841b445d78bca175a433c4c710cd29fe52b82e714fe0b8a3c9c7930f461e3a5edc71f0e42096a367cd9f0d9e368241ac3cf10692f6640389a697af182c5dc448b89ae122c4c54bd581220f741b6494599fe1e7c67e4327928a0c9c5508c78864f0c9c6474aa19902320c5508c708bcf09cc15a84a90cf6179a5e9cdb71b6a0c344278a5881f739e407d8e7a8c9b237450346478c8e19341384bd187720fda5e7c3b1077e0ed4533471d900e23ec4da8997131d182638e8a4e8c0b1814304825a95e726345798982979b292c1ee803086ab296c1aa84d505022f2e564845e978b10ec5be81428cc3374c7418de71ce237f45c9881a8423294c33082109787296446c88268ba7174c5294bc18faa043c3e74bbf816a17044624bbd857a1b7a5ddcdf91bf61ec46ed88828b6f26d42e6404f8b6e013c52543bb861a212c52c41a58776299a0d0c1a1034a165a5dcc85711d223125dbc9b50ba1234e4698cc919792ed65be851b0a152ece18683050fe12ec646a884b119d2ebe4078984975b06ac5744bab8022005c1f5827b07b60db25d4c6050c120bfa570c0bd128702d43c4486994aa12cc57047638ec6296a107c20f0f11131643484c48e7b1cf426247a78e7a250a3a8c7a70ea125161938c90898b13144a244f1898a398226fc4f11bea383a26cc4d91432137c6c4464189b236122b3c4d91b0513c63208566819b384c27840cb81960332361c8710d851bf61c18a590d1e1c0437e85da89af135c4da8a5a89af135c52b479f949a1e7c5274b89802a2e22555c18f02e2203c5a640ab804202aa53cc9b5121629f24ecc7f304ae1fb44ec4a77896229e202ac055149d273641f85dd13990c3e156830f14ed1a564258302801326e400441378fb204da2e7c5230b9d13e634a8aaa843f087c27c86c0974f26d452d8a570502135c22e4b2987fa29da514c8051451270638d8a5d0e3a2702470c7190bba23824abc3fd04fe255a539c2af14e5014e0298a5495a7104c56942a5854a103c594485990b2273207dc48901f52e96202830704c21cda10ac21514a52c0e5818a58948306a4065831d0cd51a6e1fe831904fe1caa329c7170cb21a6c329496f92de295203dc351148201ea3a5c8b10e95227e44f8a489747292c042810a96db201c52a8b9d16d9206640c8a5097431c8438f8b9f901e203412d4a91942a1fe2083ca4b021a2a440834b9d896e12d45334b9b93ea1f02208c40f0822095a5ccc71b0f152e5e52e856f0a112e562658a1294e7103c5394b939c2213c22d0ca5d123216825c8c04b10452e3e511854a971b292401b80ee97170bfc3fd4b89882a29ca5c3c95704ad2e1643880ee819b033412b4b8395be0b2a40cc2310a9519a64fe88188cab19a432a4b818892113c33284b90d752dfe0778a8f01cd2df6204840b04ad2dee1f083b096f3292c11880c907c2042a060c0c1018a095a05ac0b514912dde36d871296eb21a44a14b738d32296a325ca4b021629fc3254b719bf22cf62b38e0d0c811eb614f8b3d0f5926ee4dd8a5091332264531c6f114c52dbe02482e496db295440882cb15be295a5b5c021003e282452442fb9b42367c17d8a56910f221c2724b6986ba376a5b2c84f16c92d9e0678b65861229625b1c579046a074a343c8090d0d2d8634c8e6d1caa396a5afca5d0a122b0c2874b5d8c26184433d45238a46293a5adca5b08e2054c2324b5990aa096c40688c496af292c118810a969b26d415e89828257276c092812b04a12d2e09f826e967f331466d445194922f742284b3d91aa295259dc2ff101a1f3a004c7c50011077e0f481df14cd02ae2ba80aa95d715842aa8ade90ab215442c825a95a70c5412e829b14e5229e0c1800d055600dc4534ab5806e0b0a23ac117023211d42ba4a8d8c1a28ba535c4af14d52a0e06e80e1027215d251fc3090a6e1aca10ac215151e) (ReplayFast.packedGroup 6 0x8c4064820c97d32fa452847e58fca291a4d0c31b077a26823d2c7d104e216cc0fb444f889e112c29187a49077257441d4c018ee629a21d9ca5b0cde257c1d94bd394a61a843c448ef91f623ba5e3c60903561e22400c95d1001290e6c58a5714aa35dc3db8a42977b1d543114ac798ce09ba518ca3b04de28666f7838b1be1256e6c58a571b02364c56343019bde37c451d83010d1d255638f8721160125162938a7091bf37bc1c38df0915325544ad8a688e6f153439b469994b6399c73686988ef322b473f85eb0eaa28c4342c8a90c7113962658ade89bb297428a85270a1d0d8634288de866b2f4c5e38779128a139450c8361066a13747044ae58ef22f1c572487d97a621f22fecbc70ef217f247ccbd311f1190e5e98642852f2f1c14b45ed978e1de42f644a797a61de45e38945094d199e5e3866696472f1c3bc8b22899f2f1c3bc84ce89272f1c24942cf978e0b3a240c68517a6120233bc7790ced136e3bc84da80171de40058ca3197110be5e98779178e251421745eb8d0a17aa31cc6850c712e0e5e98dbe96431de46504ac58ef2327a559cbd31b812a9602781088a1329744238aa50a1127963d985b5177906960d28b8290eb18240d587f48f4b19943a2411d845604745d146498296050a0a6c447029a112a1b2c77917a62f1c6c583648c471a144568ac48bab1d7c08144c9800e299a21cc59714b1035629f84c881a3295c05e80b101a20f2405a80d5061a231c406880f1496293c52688091649075e03f8c7481ab02f405880b70172034452580b50416081406a8a5507fe1e942838c01101e20342ea8b07149a1e5c52740d587920ffc525880718da19c452c830d0c461a0c43080d50316246460489e51499035652583ff100e31b452c830d0c46170427c8a4c81a3034406a80b701720ffc0588a4b017a08141058209016a075c21c80b1149602d45278bf7149910e652e854f16be14cc28d8a59087231cc16182c114aa2aec52b41f392161f220ebca4f016a08241058205017202c452580b707fe075c5fb8a4c83af153c5af844116422942068c0b701720ffc102820b0412075c3248875017a02dc05c83ff01a208140fe81f3041202d45ec8a5504be099436980e714a2170c01c8c7c90eb153c5af844116422942324c1d7016e02e41ff80b11496081410580b514b22acc5278b5f17ee29320ebc2050172082c05b81d70162292c05a83ff0a9e293c5fb8a4c869721d43a841d7949e075c05b80b907fe08140fe820b069602d40588a4b0e362c94526434b94ba14cc283834b0b8510e61ff8b5f08722c8452841d78162292c05a8c7f016a082410580b1017a02dc05c83ff03ae292c10281fd14ae0a0463b8c6d14aa31ec55d85b9058200e452886490b8531ee05a820b040a02f40588a4b016e02e41ff820903ae295c63b8c6d14aa033c14082cb15e20bac63d87a518ea293c38d854f18fa294263dc0b50162292c63d8a4e98ff29641a08309149e29745fb8a4c8c9302245908251028a192263ecb21011205141374c6d97b229742998c6c98f72c945264c77816a02c4525880f101a293463b87b31366293a63bc809149d075e05b80b907fe0814105820903ae10e463b80b1149602d45278bf7149931de2a78b2114a1075e05b80b907fe02c45258205041602d45af8a4d17ee293a069ca5d13e62e62068c0d301a202c452580bd017202dc10281fd0416082405a81d714ba14cc20a85070a1e153c1848a5914ae31cc52a85c300b6294459084390882051429c82c098eb0fa4474836e83af02d40588a4b149a2fdc52740a7814e075a639c80718d92d2e0a380fd04dd015e0358057169531be1f2847898db23544d3867116ca141a635c5ad04e11f7e3ef861898d329744258b9a8f4b14fc52846858d0a2942344cccb0f49150652583e10462270c024825714461a220d0c15d0a8224f4232419f833e068407a49678a362974291896716361f02633c1e714a11de664a8609192d072e65e8cc90ef107260e581c91055319652e831b0a6e20ba620ca530af23104632482f94ba20bc28343cd879a2952632c7b31495318e40d8e7098bb29742018c5b94ba14dc4324c5990e20b0a620c10317d215e255ac3c715691cce527873318812cfe6528b3e98af00dc3584645933e191262ac6ab0f910fb61e383ec885709a42154c5390ee1d3a628ca5504de00e441b4c4d84d23132627c08f061601b2626c51b089d312e201832104be1cda624c2570da615343354c47853e2b7c53384bd05cd311605280fd03ad2a2e13482ca87db00e416643759106221a124c37515160dda11bc23704920fb2621ccd103c6334a620cca519a62cfe6578b3e849708e412583ec987f294c2b98aec987b301460186510c9e29a24eec8eb13b92ff65e38a4b17de2a5c2494bc984b621543e7445188a22f1e5e380b517912cd66588cc517f90916116824507d9182659a860914a530ee29b8309176930e646a8c37821e19c25f4c09117d130d62b38d968c7b146c201863d154a211a405c8051016096a618c257160b023c1b6482f959a1432404c7170e32096a30cca5911aa19ca27cc80909f10ece30c8b05105d06961d981a492830e2c4578940965f14fc59745f38be6165c618826e98670a0429f8b309863094414c4c2f94a61c6c3fa4c2d8122309a615c75119b6)))) (q (q (q (ReplayFast.packedGroup 6 0x34bc2668a4f0f2e0c6c4e0860d148a0f6c2558a4915c6258c570817f041e086c0f685250a5e2f3a697ca4906922942522c4a902f22f4a311c6230eaa296c73485f514891dce474860d15c6033c38b8b9e8aff16042bf8772817705f405d4c1594b614cc60a4d2d8c2618443eb810f173e1f3a1a4ca4b009a08fc6914347868e0d2416e452f8a5e31ba695ca510a6a056c3a04d298f2e20243c44d278e961fbc6454c118a6e30425f1ca4b02262f8a692c0ad06b5348e52583e70ecd34860228d1f85e219e205dc17504ad012e02580ba9a3b0f6c1d84d1b8e361e5c5714d198f822c6c3c54ba39496044c5d14ae38f122b8c3c749438416250a68bc4171305268622889a097fb29245ee8bfc9a2b36b447c49a18e96322a264c56f10962972156c2ad10510a9e15389a0871f37c41c784c89a2703cc14486ce876b0ed44ed448f931a261c35682fe887b123c21e4d11900e261a46dc7d511b5343e3068c8e9a0f021c0864d03885a39e267bc6090e36141a2feccbd0bf9336e24b84d898ff177c63f4cd39bf203325bdc0b316f533363d98d02960b19046cb4a079bf603322ffc1b10bfd268e4d18a068983294429b81af1999108621084c08df314dc5824647980a191c60146f78dee1be45344c9f809e1b92646c2cf0cb931266d68ac4826330140988c0298831f5430c4147828e09d41b74bc58086018a416cde91bf9186646a86190ee72b74416476f91d2183446544818ede1202391ccd119a61c8c3b985868cc336b4330874c8dc716cc3714bc1994a0d9259dc01700262f124f2c18f02e22792559c803032a2f02478c18f03262cea453c011001e229a26cc8f109b10d661ac84d891e723c447945eb86b223ca247c5eb091d10862f5842091f32acc47c4b2195663752562cab31ba50c9e1938b20892f33dc24b4a65991a2b122a2c54514a1120626d84808b633104528445b949e209422d85b114ca2962623cc4714ad015e02b8a5a976b288c62446058c0a294a4aacafd12a9179e20b85e6975b2ed452e4aa7973e2a9a4b1c60912c519463288a588fb71f6c52c47758eea294a55acab514a9035606a8a5a8c7b18f452e4b898c1a2fda514cbad14a527761c0853f060a0f6c044828106f11b0e0088b888157007c05544eb882e13aa110c79f044100ce05780328d231f144ee46558d221952245c4b909150ff633286c2861f0ff4187485190a228a24abc30712ad2d2e03f8b4a8e9f341c3a7435b949604541ad4ac7980a300c5638a08915322a473d4b2396461d3a50ecc9f1cf107563a0805d03a91ff650e87fc8697336c1a5411d823a292a3a8ccbd1669198655986608bfb17f43a84d0d8a362d7a647c8e9191d342e33a886e98033344669872318010b6e16c82db0209342633b876e9a0f32945914d0591aa201c4664d038b6a1b7a46fc8e91526232a2edc5ef0c2d132646f84c90bb52e0e6d58b82959b15c45664d0194ba0bfc5cc4cff84a21192672c41707f62e62670c611173d31de527824112aa080c63b4ca185023282632cc0518063384504408d87ce02323edc7db115e186239cc41718a919462ef88b5160507e60fc84828c9f3014601864f0ca2189a32bcce51495122673c8e7b0cae12242438738958f001432347678ece292a0f1ccd119a6078c563418983121d02154ca5d063631944b081b1055133f652e81ab0ae220ba0f3ccd119a6216c0f381e30f51326e6688cd303ce078c29c4c3189e239c2566c3db053a326a222c44b159a11125d5cd7714aa295c6c587b710f9015e29f8a5716b6292c04883dd0a7e295c1408bab1862030c02482b300ae042267dc4b9130d33e63eb8bd899eb235440388c6870f37bc6f88387071e299a094c129025533ce67a849692830e444a04b1d8a66095c2a68b1c9917322c5624b15930e2c544c14c3187d630c2046c323011933c6043839106dd2c161918b0499df15345c4825699db36a45c14ceb94ba27d4390878a99cb08fc1f94ce3816a2f62670c28b0c8d0fde49183f70585336632e867699af017403f876899ab23543384ccf85d60a62046c08d06d933360aa87bc993f327c73d4ccb8cee32c2663c67710e50dde2cb83768f8712e44c347439bde37c451d89408c731d0c3e18638998736046c94941916a2502660cda91706373a4adc95b1705015e172805706dd32fe52b827505d60b92656c81b1d7232b2392cde316e10dde1bb837304ea1c924f8c9f113cd0d865218360997733c43a84cb98cee32c46624cb781222fd2656ce711d061d343114cab8972262a654ca5d17b6167a653ca510a6e0782651c9eb0ff120a613d8828834b295414e81a49943303429c4a4394862e0a64fc487091209ba39bc73704ad327600087d6806700dc0194c9b86360ef405e83b08ecf02443b34c9983ba074a64bc97f16ba231a64ac5750c95324e30481f5149d17c62d585f11221324633a8652991f235440388ce93fb27f44fd8a688c0b18143ba4c898bde23823bac7b30eea2bec2bc4c878f6e35d2642c90b142a0c0a43ec87910f908e63ea8046845b08e4116867298ff2274581492394aa0ef416147dd8fba248a5ccca5d13ea2e6243bc74f10ee31f66688c6719a531ee33a859a9077296c3f3883a8ffb1ed43fe4c7780aa09c2253ca530d421c6c3c44335866a129c6ed87b1110d31b650187f88193) (ReplayFast.packedGroup 6 0x17dc3404d199a52294a650ca5719420a041734d0f89ae262a540c53905cb295c1728a8105cd336668c8a5c9537294c3cb80b5185d030e1f080c293bf39fc75b8bbc88c7296c40e8a9b08c5256e4418a2090ef37c451d89de825728ec48f8b75128e37f45c9881b1ce23a0c45684210d0a1d5473f8e6d1cb62cf46fc8de31b9e21dc4ad41298562295a091c12b0252048c128489f8226227a539c2311446083212ec25d14e5311e41f8d0e95f701fc02f81d8890715e457d848296332c644c3422393322932110c3e907b61fc203ec22100fa088a5f9c0730bfd2a2e52a84b11515096613e825896df297418d8cfc87a7295c1ed83d2945b1a845164943802e00442a6853706d9229652b83e90da22a0417248a197ea09ba39dc9970e251cde64587ef1499186e6388a4d18be1fbc66c44ff97e61172278cdf11bde1e6c3ce847391422294534445b94b614d430d43d791f634f2107ce6909e239c4107417f949604641eb810a805f29342b78a53005e292c3068a4f0f2e129a017c56f14a600bc38d8a4e827f26d44858b3880eb296c0bf826e805f15bc5298a4d0d2629243b88a5709fa13d427f85550ac22b3c1f38a4f0f2e0cbc5a88d53128629443088235020602441ad8be30216074c0178119022e028c137827506f204fc1c4837d08e6116c6238a5906a201d439d8a5511aa1964580413f94ae1fcc1f38275027604fc5b787368b5309bc13285a89aa7294c38d85949aa3292401c811501d5353e13f8cba82df1e5c0b74a219bf62cf23a2c35114421d126a6ca530e36165411a81d29a9709a45f5416f82de293a279c84b14b2099c2794d4984de14e413b8a7e9a8f294c35587709a0f292c0898d06828330940a04d4593e6215c5a14d43846a30323dac7a30f6a1d6a4d1c675134507860f08a5c9a831e5c5264b318a6e2cc216fcabb05bd16f62de8b199632261269fc03b0b560fda69ec9b5131530de5cf8c369a73105c57989b507f6296a66bcb17172130360ae874096a7007c00c80870b2e0dca078ca49142603c2597c53f06f10d9e1f58b2e8187292c12b80c300920d9a207c3db0502303213fc451116231e4645875081ab296c13f840f01a92b8e526869314dd2b861dc8b7a957b26644c24ab997ba1d3a1c7c38f1bdd1d262ef8748948b32f459148a9915239e24b5ca4b17de2a5c333496394ae0b7c55e82e492c32964426896a87830f0452447bd94ba17043c547738fde2932318c0950c620412387ca51029e1ef234fc54514a202443864623861a0c1433845a794ba215c387452594ba285455c44f387760df419f40f78b2e0cfa050c0a101ee073a1fbcb5314a9083e7348e5d1cda3a1431140bb949e02ec20b84031a5d02ee527820f086e02ec14f82b114aa292440888d507ee19c41a48a50886f29744258b6287ef02ec158829f14aa293c5248797055e0ad4427884b109221344c48a5106922584306856f0af234a40c58436841f031c52841e18a6a16ea05dc0bb149e078420b8d2e83c302ec52e8a4f03c2212c5b141e1818e29420bfc25104ee20720baca5102b6169a05dca4901760d2452840bb82ea05fc304840301761334107884f0c1a0c6c52787970e2e1c64528844514aa12b425886a10ed612a45cf82ed05e20bac2b0856f0aaa13cc1fb8579006e08d42a6815503c1111646a86870ce1083e0bf8609080602ec52787970e2e1c642988a510c1a27042b6856f0aaa083c3438c390d3e1112107ca55095a12c4350876b0ee615e417682f105d608d429b81e1029e14e40448cd703a505d60ba817d0a9a258c1078a55017612c43b582eb05e20a540ba817902fa05fc30484030c1a293c3cb8579046a14940bc817f052a293c38c8a4502fe293c201856d138129163cb87728a4b149439b496386922942298ca510ac214c467b420f82ea05f42a6829502f205fc107844506922942222c4030c1a15e452787170e3210dc2b689c0841f1e5c527417f949205fa052c0a5013e11120bfc17f06922942054c0a9088d05fe306817f0ade293c3cb8bd282ff05fc3068403099a1a845278797148a258c52884b114aa34e467a417f8c1a100c266856d0d420c6c527879702fe2b8457189630f22272c528820f046a251410d852f07b62f3a156c319055934ae0478d2a9a670bac6994d3b8c86247a69cc84b064912b62568d3785de1daa69ac7970cc61b02699c27505cd0bd617a84e09a631bc435f4b9b93ea1602259cadf09660b2a05dc0bb1736105c5278d2f94ba1c6c2cf48ef973e23ba29ec53d18dd2e6e05d8a5d14a2031c4258a4f16c7297438d8b3b93ea3462234c53f050211a2488c1790ae612a2319ca5d0e362e6a05dc6a10176204414f82b10806293c52a8a4911aa1e5c52883490c1a18cc304871b0e2e1c643388437064a15bc2bc463385621834201829f14aa2354408867115c6269c42784c90aa105260a28149167502ee05d8a510692292205dc6a1017615bc5278797090914965288537011e158c5b1814f0957335c13744378d0e033c61c8633122107b60ee8ade8323076c56f418d84de14e402282e88177100c05d412194a206c40c681910ac502ee25584cd03da293c29286090e3627045af8121064610dc05d84a88a4b18343508797148a2ac421b8a5519ea2f645e98963109e2e5a255ca49069229420f6c4030d42)) (q (ReplayFast.packedGroup 6 0x292c0588a4883e707f40f988110416081405a89a70f5a0c9452841f38416081405a8d0d040a082c63d81f317ed343652c8ce319ea0c945284c7b9a1a2972639c797149d319e4cf8d6497ef296c4f2c0d1149107f60fe8a4b01622922394c4b115590e8652a826905962a2c1d0451f897212c44c541fd83fa296410582050a3e297428d8b5e814f053c05340e7824e01dc073451f949e293405a8bf6872f296428f83970675138e633872884c3098415641fd83fa2922168c717121e31ea0fec20b040a07f4427884b105e297429b8a5083fb02f452b81fd097202dc05c80b519ea29542588a4d05a2138c0688d6714b60a1c5278d630c931c645cf44e3816a02c45258a4d164a293a168ca4d0162292c52e8b89149d07f60fe8a4f14ba212c5b180d114b507f60fe80b11496082c1028a4d16be2e2452741fd949a02f452780b11496082c52b8205017202dc32480b503fa23a43c980cf173e0a1c6b341fd816a02c4525820b041202f45278a510f2e31cc4278cf509c6146428a8a57040a02e432481fd0a9a0344143847b14b60b443b5826d0882241c0a1815d0f6626d458385b713ca1c6402788090cf62e7c3e780cf15e60a0c1f4896285a3294429c808903a6077403f8adf0a7a0f94168836e98e7293c0588a4b041629345c4855114a1192605a8a5517b22974639853714a111ee0a2864888ef203c17e447588ea11dc23d8b2a9af3296428d89ac9a5734ac5284a2b9456296a4c4c6631311254652c852304d225426b9c797149914962928a5a873b0e741e48670907331f441c4d7194a61aac3b844bb94b612ec23584629adf2a4c34388c89adb02cc05a88c49ad70c242cb83789ad31ecc11a83f314a1359e5be82570a9a20a612f88288b1714cc2c54c6b8042008c52b829f0a7209dc2638a7e81a7297447e80d29073216c5288003188609ba2d9c5b30de215ea380ca4d18d628ca04ec8390e020272301c5df0c0508e648682389acb201c6b140df81be035c4a84b11817200dc5884d638d422c624c6c98d08c2358c4078b18931b2434406898c9ac7118433d898a8a5f15942974d6190ae10026afc80d101e32a26aec697121626d44c54d5b930a356658f82fe82d705ac0b487bb0a5d353e34b89b513151f2e07487cb12dd15de10e8576914324044504a33949a1a5c5318a3288bb19fc001845c95f329641dc8af89a6708c43b34d27907e341246ec8dd01a534862c7852496a705745f448a193e623c234fc5450d3e2d4c45045c594b60fe42e24d1b94ba146c1fd81e0992b292c1188c9499fb296c29a83fb16b52b5e56b826e843f266410f4afd936a1f423fdc4b909622c62200ca1508022bf43fd4a1b9436276266bcb3d191f0e0c6fc49f1908624044f84c8985020f9c1bc43d78d2e0f5a4c4ca4d13121aea642c2ff14592b8605d8a4c8cb30c44570463b8a6e068c2e08a5c8bc7148c28d87bc8bb317642f1863a87a7296c14088a285670a0c14082b30cb104a609483d298ff114430d4ae595ca293262cc2810749304626b84c715e52fce5e1826d058526de12d85b5136d2ec652a829f18b129ce1938c5f065112ce14f84b29347062c4d1457f8afe2962061c0c31495133e5398a5284ff133c13f4b118022335a586ca5b14a2054c54280fd08c92bbe2678d4e9593304452e4ab3907e323a322c403082e0fec57786448d3f285434f446989aa11a2548cd3314ad12b668d8a5282930a7c256400f801e05224decd2114ad210663f8a588ffb26f43fe4239908208e251bc84319091f7e3ef8a588c7f297431f850691e329743ff8b110f15120e2418a5290ef0c5c5f94259853609620dac323036a02dc4fc4631846a18c23c9c845191119660c78ab28c33217c478445d90ee37ba21ccd27149910065488a5c874b14fc1b743a189722c62159c91314b505be32c816e8553186452c41358f26294a00ac0150562295a036c27902a615d200ac01514aa0a7452b401590220aa41d2806d14a604d400a8a4d1216296c20b88110376295c26b828111462892154c713133e29320ddc99f0d2e261a09aca5d0a6e33f2036c01507560e9409a806d14ba14dc28381af144a295a036c6ab002a07cc52d8a57050201b426b8d11133e2932036ca2505621aac14e8a55056601b420b83ff1aad01b60f988a2802b295c20083a5002a0eac00682a90d5607cc52d853f011e0e841d6828103760db4036871b149d06ee1d280150756003415483a1075a1aac09a81f314b60a0452d853f16b6023c40881bb165e18345868bb1087106ee525808f165e14fc40881bb09ae0b6c4c182350462245c48c87d70906293a0ddcb5b002a004c03a845d00ce01ac33581bb1615100651b8ac90802295a564c015001a0eac1544a37802a00341d083ab074a0aa45298a4106a2023c5648a5b0a7e0db442b8a4914ae313c51c8a59146e2c0a564c9c903e510061408a5b139207ca09ac6ab07420eac1d283ad1022105c09a840118aa135c52b8a5b05660ffc1fd8ac90a7e0a04154808f08be0db41bc815310ae3564036871b149d35662cb8a591732293a036c08f0d563564623877100da29226acc35b149101b60368a589aaf315452d403d85ce00f416e4bcd949602445e649b19202034a17cc4b105f102764d8828e8137027404d4d5594a61e5c4e087889a53294c3508d289a7b) (ReplayFast.packedGroup 6 0x293c525809113aa151425884810a5609d4029836e85672954240809105d2296446a87d5056619cc1b78cf1056d12062a28c7b149a12046a980a3020514ae64a826f17c608d42ca8a4c827709d409d836e8903294404880651a990e7e37386e5009e35a2192ca4d1496354c6a682350206028c307430f94a2292c048823118f6183a164c60d14960f9c52b42a394a2293c099860d149602d43eb800112b2295c123c1ab047f01245268d691aa505be09986110c262d1a099ca4d0c5a293a093c16f149d01065288091047e1c3c02e8575008209ba032ca51046204040e9405b90960c9202cca4914a2245c48c8247057a181417f8bd7017a2a9c4748a9310ae2e7c46783c10076293413985b509f2295402d8b8500ee29644fa806f00b201944858a5b0266288c12b815910ae0744295853b0a86295c05e829d077a03a410d821d149e293456f8bdb09f225ba02dc8e91232245c549890b14b6049c02d8069022616bc528823502662e3a123c45111620c9c390885906a227346e38a5911d2215c480890b14b617d472a8919122e2a4c7348c7d1476007c00c841715f238144628a2f0d0625fc52b8d8b14aa35dc51e8e8b0f6e293462f8309194a2e2421c8eb714a232f46598ce9195e031c24041339216296c5278d8f122e246454988e910ae242c52d8a4f12ae097c48b89191526242c52d8417149e0ef405e82a3061e29646c68ab3101e248c1648247096a12dc099839f074e05c453b80e909ae295c23182ed08da284c1df8d9092472f5c491830c92af2f5c4628d8d1022255c52c4d918a7611e26c7c871061a363452c830f1232245c1868d8d14b22a4c4748857118a20444ab430f861e295a240c61b0901363648b82ff17b627326c4ca4b016208c45f149238076248a647c99514ba172c3fc869113d627ba5c1c97f1abd2dee52580b106b503de52c830901ed2c8e01d86ba8b170c6c2c54a178b5a1af2102cc531646285c1024b659b8e29644428c8e947f297417f859e932300bc51f487996ca0eec52e45059706362c43c4503877a2dea27bc60914a206ac5298a4f09ee29343cb8bd2813b02744c844f7949a294452481ab14a618345258611038602d452781af0a0a13dc28186090f2e201c5cf82ff0b8e166c52a823502ba18b452d846516b6096423785751615020e04183709b0f0c9c22888b08bb7176c5254c6994ba34bc58d8c689b0b163c52e435794b6054c23883568823296c2088aa89b0715cc0e34d7d8f3e1e5c3c34d7b915a1d54342843c8217292c1ee810a9adf37bc4558df088af115c3a04a999b16295c47a88f7190e159a512ca25007918de132826e8c6b18d431b86de84ab294429a825494d302c4528823103562cc4048853707ce09d45fa805d0d5a09ba020c04102211ab608a80430221104e4f58a68861b1ab44078a9884930c344258413049132066408a529acb31c43f7841e94172cf45218a0a8a1b143456785ba8ef339542fa8a5f11361de22ecc8610bb1358e27c8c3898ff31fc43940a7814e2942209c37d14b1075e528808903ae074a174c53705d10176528808900ba074a174c30906ed041e35589b5131d005e08382e88023005c0088a5d0826153a686c94312b1337e3f48bc8841308246f74cc98d42293265bca5b04ee11bc2314cab90ae0eec61948f591ea362c6cb4659944a19624a1c3e7012209ec4a1465d88a219725eac31b17a9021e08980870221320e4da86ab195532063558770883f31e4645433f883e39e207aca5901ea0cfa63dccb714a12d1e5cf867b028523f65a38a528bf31eac2fc42ab94aa0aac55a47ff93e614fc52d88fd0ffd082e52b80210046082a3e5c84f063619c2131c023003a098a09cc0eb02721f2a5fbca5d0ade06ac0c0818309421e825b3c90b18a92d5e50a884313cd0efe112823314cd0ed61df83b4961f0e245974abb94960f745ab42f985f22952548c78111892a0652e853307f61442394c29f0e5127b66648cde8f8b1b6c55e47058f561f145344373900e1cea02ec05d00fe0dca37fcc8119061bfc3828a688d070f1c1e48a5511961a0c4308d6e93cb0f6c548420b87b6082a4dbc80f0f79269e1e38a590792212c46549918c4e29a44f489e692cb294429b8be88c03266430042638b2e098c66748e184f625923ffc5450a6e1ffa200c40114b922864da88ee8f8305740ea47a9935e26444c545fd94ae362c07988f688e7232458788c6888332942fe43ad91422972104c4731be1034606882090812102c3698a488413082452e871b149d082e52b829d150108261048a4b01622922104ca4d149e02d4592420598862b1a0fecc430f52216a068c0d1149602c452441f393da28143e041438d5626d44c140d183e607f40a18a5701a2293452a829f121620444da8af281a3296c0688a488287295c05a8205041607f40f98a55075a2974408829f149a269c5b38b6518f627945278a5914b626d4579890d02861c64470862f03e9050e10481f314aa02d4102820b03fa0eb452480b70b72293414f86a1102229744d389e514b62c645278a5109722d7c5b288c707920a1c55d825b17ee1dfc0a180b510e226da0a1c2c10882050c483815d0b6a16da5fbc797160d269e2a88a50875b0eb40fe41f383fa0eb452b86ab134e293c102820b03e6296463d871b016a29343cb8b06934f))) (q (q (ReplayFast.packedGroup 6 0x290c5ee8d771b1628ec5b5892b0e9e21f46e88de91bfa2f745248a57136a296c2fa851914363adc6528dc518e239a45b58a3b1aee38145c9873d128e293462f87ef06ca22146c58df9066a2cf410740798a7201e43b58039027907b652b82ed07aa0b9a0ebc4d714a225e420889b514ae296c140853f125225ec10b84a5094231bc40e803f03da075c05a8787043a29220ebca570502294429f80cf14920fa410e8ae9007a19dc0eb8a4a83db07b41f483d5019e292405a89c513b510ee52d8a5d081a15bc45187a0842f295c52d828114a214fc4bc8411125225ec26b8a49042a127c2b4855d103a00fc0f683e907aa033c05a82170436276a0f6ca570502294429f803d05ce19dc04481d302be07b206ac0d5136a296a208c6090356167c52740d594ae25e44da8a5102b614fc11780d5082210ec2ab4929853e295a491c8d9077a19c247cc6650cc6146c21541f98c1208d40fc445188a2322c5328aa10cb923d6652870f197a331a470c09d185d1f76138894f0fb9236e29c86e7807225ba147c6f30dce0a3a464cc5f059d22c64cf8d5c9157295c14e89e48dcf24a449786e6913f296c2638462809b013436f487396962a12046c5330502023212ac1af04a91aa63548ccc8a5729344d4852a90b30a041f386d4908b34d452648298a9a30ca3e6c7cd14c5207e35981ca8dab295c3f986d504ad206611581dd010a074a402c65d198d14ae2d5852a87e301341f8480392b229422f7c0950bde292c528823103561d023f5c265199d11362268ab108911f6662680a9164d0d561aa8a5a8f7f212c68242cf859e322c5328aa119191e562408c7914ca35946308c8c8d3f293462f87ef1341138e34f86b311a6072c2714135826a292a3c6cdaf15891d466d78b208e9736bc47c47379b5a2c82320c64111e91cce3208d988acf159c47a472d8ace366224bccdd092d1c3e66e8cba8d7729cc65946b594e632d2005ca7300150c9e1938cb28d670c9c65a469f864e002a34acae510e51a1e5728cb088a311443a5468388a222c2167c2cf0e9512ce2598a54888315cc4d28d1c84ff09fc220467795ae295a0b5cd2114b905960b2816a8ceb16e46b346738d261e8c3ca8790824f1cb409346578562360a30dca5101222062124c8570491140e14e85028c1f264462e45d98c0e1762302c9f512a1180614d88288baf0ef44d345af913e29222d2c9010c0114ee6998a4a8a1b0a8458844859ac2297223cc9b114b90b2640882c885770aec5294473908a175a21ccb7f14910db660f8a5c86b3143452e426384ea098a11cc805047107f60a48a54801f05cc007412d97ba1144458832718be10e41b681fd14ae29341e68d770f2e121465e845118be10e4458832706da32d40e58cdb0e660d643c184db14ba14ec30487190e2e1e142d78acd025907f65258bef152e2b9423c875119b504b65ee845118be10e465e8b3514a208bc52687970d0e295c4648473118e0fa443c853714d201745f68ae5180a300c2d2812d03fa2cfa2d7c821103e1aea242ca4d0f6618344d9435997ba0a5c52687970d26121214bcce708a222c419382970e6e0d622a1ca5909f2043c46d825a8a771144458832718e231e439b836d0c3611e466d8b3519790d661b68358854f15b4153452b949a1e5c4c4450198f21dcc645449b903e1c4a1acc359093633ca271ccf306b1136e5268ca509c6136c6748d871966234c1ac8cf30396317c228843889c7329426d8b8917de0b3c45883271966234c3f78c5f0872072c26c84970ea22ff433b44a78d2e267c4038984893732d40e5430f87ce0c3a240c2cf116111e665a8cb10d110f3662f8329064e002c6528cb311a623cc0e5845108710d560ad8354871709943b5437d84f62aba1b6c00b196a234a14bca4b17de2a5c14b4307860e2382192c7170e322d1a174ca5b07f232da170c90b15550b4e5cf898e8593135c24d898685771e5c25342b795b22932159ca490eae0f3407642a39596091c3f640478c221f5c5cf8046848f29541348ab4847f0fbc2658478838726543df41ad8b0a161c466409d813a1834525416f94b20df43c64137910a2eea09aca5707ce095c3f980491a0e0b84086409d94ae1834528809d016a04cc09a81370c22184c42b858f02de184c308858f013a1a54527416f94b2293c4c88ba5035a08fc4ac4135816a02743098611149204d438d8a4e826b163c09a83bb0612279c52c89f5149d04de4858143038626d4355898b016a18445a3880d0e5a268c33a839f0d6a293209aca6914a20f9c0488537149e0c944a1824712b1027604e8a488267292c0268656813b0b24151816f149e04cc50a8a510c1a292c4e989c70a8a02d43eb8a5706b60acc5258a5114ae0d6c04e802f0a8a04d43ea8a5906121aca09ac26d053e2854528802f149e292c04889d5138e15140a48135142a29441ad8a4b01221514184869f064904d652c87d9080612c43b582eb026a13bc09b8beb149a199429c8c950f2e138c6a64135949602441b68a710a260b4c28c8d23021a090c595409d856e295c5278a1514a202444e989d5138e2c6c507854510061f3c141892d1662309c1b7850109de296415486ab11aa33c44558941071609bc63d8135013a295c15d8d7312c61e3c02481030296153204ecbeb132e1fac04e42b794ae0a7c50a8a5106b6) (ReplayFast.packedGroup 6 0xa7c52a87f3011e0ad4511843b005e2924627831317c2296201fc5df18ed00be52583e704620304018402594b60a041fc889f0002094426383d3004a292c1f3803d14960abc6928a48804b294c30686ab0eea293a003c1ab0c1d000600382b30002292c01280b3149100960008a5b14960f8c012806b07b6005404483f9098e0a0429483d309760474086838d0092156c1f58bcf14910096000808907b6296c140853f06f20c641fc83a7098e0c741d483d307d631640038a53004a0d5c0178a49188e04d2017ca550e5200a4094400780020f6c0448a5b0502001c520831d00ce2cba003c00114b6131c1fc83d30502227c2b98015000e12a421282ad01961ca452a853f149a1a5c5b783db01aa0094044802f0002296c26383f907a60a0444f8573002a001c2548425055a032c526853f16de0224035838516f2292452d853f098e0a041fc85290976293c1078b89042100be62c802f11aa212c6238a490422293c51389e1173500be52582310185001e012800114b614fc5b7884b07b6035404484c707f20f4c14089a503062cbc51c80671482095c39582ad14aa09b41548a4e800300941448a5b0a7e0fe4554815d06aa131c000883f1492020c0178d89149e2f8402c8a55053e12c409e883f17c229542588bd711d234bc2d08b8319d632a41b688cd1246223c46888d71792291c136800717621abc0c18a4d146600fc2fc8c8e800f0a7c258876b05da0524254856f000e2e0c52740078ae623a42b78a5d17ae13242ae85690ce22c7c1ce88d711a21df417f8bb1149a1a5c03786970446323c0038a67029a2f94527406f8ba226e44d7806f149a1bbc35f86bd15ce293a037c5cb19461612017c083004a000441f8a5300de00bc038888b0c66293a038c001004a20fc041806f14a600bc03886110c2634045274071907e23145c18a4e80df294c35588e900e21dc2017ca49004a000441f80d50112296c26383f907a60a0452583e7022601bc2a68b2f147200ba041ca49004a000441f80d50112296c26383f907a60a0452e808314ba20fc1fc8d8917ee15bc47487291a0a2952041c2b314960f9c089806f0a9a2cbc51c802f80ce293c2ff87f30cea33bc52a826d05510006000802f1b122922017ca5b098e0fe41e980890002292c1f38c5900d600bc52e8a49149a020c5f18a9b149d020e11a8d53149d01be52583e7009204240578a48805f292c4148049021202bc524400194b614fc14083f9113e131c1e982dd00de019c035838514b6131c1fc853f06aa00944258be114aa0a7c0fd8aa902ba0a0429483d3097629240008a5514b6131c1fc83d3005e312c39481b914a6075c6a34001949e16845c189230872083c01d80ed149a0c3405a86d3177e00041be8ca904b62f6c027897906d218bc2e6406f804a212c5f08a5509620a7c6ed80d51b8a022452d853f07f20d5426382810a52227c1e984bb1cd2316463a83d507ca0f9c5f68a490106284c09e8a49149e212c5f08d7714aa0f34638879509022f747028b6b0bea3adc2d08b830732231458f80b50c16183454982ff01d233a40008037197a207c5268c5f04ae00fc67987ef04fe01bc2e885670e9e17b46bf87571332190c3a98733024639543c6855d1bce04aa16eca5d05662fdc2b781ab0f42143c15a842300f10ace52986ab0f6618342418a4e842f29745fb8078841f087450983bf07ca1f8a0fdca531a8e075e38d8a4e8373060c5da413d836a312c589807881ab0094044801914b60fe429f828106ae165c4ee81b914b627741fc853f05020d5c00c8597174a009404484c707a620fc09e80190b2e131c14083e701a904f65258c75149204f410741b998b20dc41f483e7061221e45258a5d149204f65d28a5b098e0fe41e987bf14aa0a7c258824704ae313c041ca531a8e01c63068b48804b022400c8a5b098e0fe41e9853f05020d5c52c8ba50b2e0acc0388a5b14b227741fc853f05020d5c00c8597174a02242638529113e0f4c25d897b027a292c01283d507ca075c006830b010607ec0dc40258032165c044813d149635ac613837914ba188c1858bb90792095c3f980b50c1a292416e8a5300ee009421c80e9024a087450983bf0fc501c652d8a5913ba0fe429f828106ae00642cb8ba50112131c1e98c7500e2095c3f98273041e085c2588a55149a201c6ac8b38842f09cc10b8b1f05fe29241238a7d14990ace52583e701a9085e40382471491083e1fc8865150218246a34071811231d452c800d00e20c2c0418341079207ec465876f016a294c0d4882483f7215c52e880310c9075e29f808918ea29641fc825704e6075c43c8623118a02d43068a4914a601dc5098b13056608442ae812283af0dc40dc885710aa219454086090d4906e61cc8a3d149104f61f380d586f20c2c36a40798ade100c254403f9252135c52889b514b6295c29f828103ae08cc11281ed007e127c2ae89db103900fe06a89b514b6075c67483f914ae26d452d872914a2295c4da8a5b0a7e2aa40dc8cd1050200fc26b881d114624a40f687b71b1608c45f6848118e21e5427188f712f2104421d884b14962f846bb881f19e630d468a897b0ce2292446c8225046632f424a81fb149a317c3f78c8d199633146158d7f1486364c3a889db0aee01e44258be118e21e5452687ef18be32346658cc51856)) (q (ReplayFast.packedGroup 6 0x4e2034c79701a2292c1f3809104622fd408280310c9630340e9804f00d20e7c36f826f0de21dfc0028bff0e92298a012c06514b203440124035949200d41398a4f00ca296469784030a6e154c000807d006a05c40c58a4f007e019452c8d2f01061aac201805b0a6e034400081f1149a01bc3d68ad5136a203c16988c704a6265403d88d109ba1c6c18186730c4d01f603e81810a9a1e845268cf716ae2e245348a4a80fb1aac06887f70432292c11a822f0b6a15ec0c78171031626d41698aa70d6e293203dca5504360874060816907aa2b7c1e2896f10e203741868aa508ed01be3d689ca806b293c0328a591a5e100c29b855301a2000401a871b00fa2d5c524806f17122932037ca4b00de36241f380910462250c5348bf504de05fc191827516260dbc4e587f70712030201aca4f00ca29646978083080603442a8832106462c4c04e8a4b0c4a02ec04e8a4b149e00fc0328a591a5e100c2a8832106462c4c041805b01a2000438c871710121eb422289b5004a29542588079173e30dc3f288d9149201ec02c87a108f629346288289006903065ca820e817707d4526409d949e00fc0328a591a5e100c04186ab00b614dc068800107ce02441188c0d013a1dfc38c871717ea1eb44da80250dbe013c1f98111088a29545248cbf0ae90276527806514b234bc0418a49149a2c94527803f00ca296469784030aa20c841918b1301a21fdc118809107ce020c02d81050c96362402480dd01c21e8423d8cf5106d020e29b80d1000218343c08a4b026629241f38091046214ec6068a4d009e16da032ca4f01a2000462e80070e36020c30686110c262924525858f02d629340378091046218b4325863b00c9020e0008c5d010604fc52640838106292c1f3823101a20244082804f0c9600c45278a55053e0274526406587ce019204ec6ab18ba1c6c00380010b4e242c04883e70c5a027423b8d3f1491027631d806580ca2fd461380690c29020e5268a4f1712317203ec71b109631a404e87ac80df292c1f38b7a80b32954175838a807f00fc526404b811214b40f281d2807f292401f83bd14aa005c09f8000807f016401f806f0096317c1948d650d660ac400b85730106296442580bd19d21fbc6388dc50002110468e890b136a12a455689cb042204fc208831b06321a5c2658e67043a086c52a8d7700f6083475b8a4f194a0e1c3db83cd099e0fac11a8b83080232bc0e58a4b17da11ec3e88cbd0ba2376c6628cf3191a2b1c4cc88f50ace331c72a8d7f0c861ccc48f8c491bce37f43d3807d02da07a423f8c53128e1d4c6768dcf1bc637e4066881b1ce23a0c6bd8e7f1cda396c26f888317ba0d9203eca550436087426583db0562284c0d284e504ca25bc62880dd070a0a32025c08314b2005c2b982b100020344425804b1a3a242c18d8b99149d012e0258a4880c329541758265058d012e00b8001077a04fc52a403f8106296401f80171096100c20b8a4f1732296201fc08314b2101420380cb0096290458987ed00c201f405d82350ae608443cf82b1000226d41e08273002e212c52483bd01ca29544118a4f009e18b4370803f14b227d411682410bba214412d403f93c2296452789f5007e09c205dc061080a101c065804b14822c4c2b982110f3e020c52c87ed078209cc00b884b000208343048a4f13ea18b402a80bb0bba292412d83bd14aa29d4060822d10a103064f082708177005c2b98405080e032c0258a4116260834304808314b2212c52789f500c20f04108879f00aa0904101827114920ef44f08a5480fb15cc1588b91017608440728a4880c310140258a411626101c0658417010629642b98061045e02ec208820c80c3000400b813f14aa012c52087ed00c2013c4538a4880c3020c52c84170822000400b808314b2101420380cb00c2012c5208b130ae60ac44da884b00b200bc2e68a4914aa1fb41398403082e296401b82c304da293c1b68ca91276186203dca5500e32bdc16a88a68097018400b808314b20ac42b98405080e032c4258403082e000403884411a3a0fac03d88b911aa234446b8a551492229c025804f136a1a5c20885d114c200bc4ca891b08b2104c3fc407b880e15cc1588405019601c468e83eb04e60d4400b808314b2212c02c8a4f0d9209b403d895514aa0b0c01b8a4880f729645278403082e167a038ca49077a295400b813f0001018620284070196100c20b808314b215cc1ed82b114962aec038823114461fb41f58a410762036c0308a4f1a5e1e1c08f816300fa01ea041c657149101c61ed8a4b012201244e1406f856213344884059800229342588a55027e005a01ac7b30d261e92017c2350f660832012cae113ed005e52e853716dd000652d8281098e00bc1fc889f00020944012801700b200d41ed803c80b300bc0128a5b05020fe444f84c70a7e29742b781ab0a1e108c10b401794960f9c0218091002d00d60178a5b05020fe4000853f1552057426382e906ae00d402c8a48806b295429c8a4918a200d41e48a590da2293442586710bae1a5c4bf897b12ea181c52785a305a5016601a8a5910962f8201ac02f004a296c14083f9113e000412884c707a62e9462786d3162600d44ec402f94b6131c1fc83d3004a1fcc01780b7149100be52d8281098e0fe41e9889f0002094401282af0562) (ReplayFast.packedGroup 6 0xd862ae83608417082c52b439f873e294a1e5c81914a1095612a8a5087831c842ec430785360c1a1dbc00d0a19099e1338a56855f2fbc62f82cf17ba2ff415743b18f32266c33443758c8624aa111c67f0e0e088a1a2c60d016a2f8a023c61310aa011a09bca5d062204da155ca5504d20aaa01fc307007d0836106834514a2009452b4361895e14841e585768697002c4698ca50d750d1652b8a51149a1e5c52488fd06910c4e1f88a4a841b0d1452b8a4d0626292452e83b114ba2f7434186a11d723a2c4da8c6714aa35dc3db812d159a38145288cbd0a6e0d2411781ab0c1a1ecc59287170e32362c5cf898d168e23bc47b8d3906ea050c4ca8273061a16d472a86b718b6317c34f86eb14b2371440f815d126624dc492866f019e190c5f485630d22399c73d88e517da19d4600800f158e329434384930d2a3314106834b00f60d821d8ca510692031c3068b251a721c5c3244313949a295c524879711fa0c4a1d4c2850ac62f7c5cf438d871a399a0c8c1910a710e7e355816c871b0944234438b87d20f6c067438792061a2a1bec3db053a0eda1b8c7151ade0dc2010c0210e9d0dd6350899d16310dc637b86fc86ab02241c08768868b29343cb871b14a2295c52483490c1a2c1a1a0c50d14b20f1c1848675001e35e2105c27504150cfe52d8177162e0ffc51541bd94b60fec3b640e594b20ee41828a3d01950086072802118c906de425833d1195008e1428b9e8043008c01080d481cb06dc0de80e48037006400d80d4867b27d40148a030b090c4e1a48a50861729646e3838306e906264318b9e81cf039c5244187830e062216fca5707d20b7c557430381d214e2102cbdd0cba2924663820484430f9c39f822085eb14146e742e99cf20cfc50e841d18490b7638d8a5c83ff32f40ff40c194aa0a7417880c085ab1e0c4c142c78e363512161c90d101106e666581b8856b158429e42b399da1d420b4ca59108605a2158c0b501a21e22157c2530d0e33120dcccbd198a06e424b4223844619fa156c2690a363092154c03f051b29641e380730199099e582820684a71dcc47a41a9997a06a203dcd7f00f507fe66581fe845b332c68442238e12082210cca5b0a7e0d5210bc40904c101ee399807a8423197c15b41a9994a27440d4420d997a331424b87730373329466341a98ee623d20becc4f007d043652c82690a360d12066ca5904d2146c19e406f81a202d45e9402d83562fd2015c4b1097233244c240299096279a013c295149e060c0b68a4b005200ac5268a57005a08340138a53042229540378a5909620b0c13681b9093a35a436c84830b2a0a0c5ae87171a5901be0c18a4d02fa317c1948d65052a31c432e820319ce1acc0e58cf3041a35dc6bf873314aa295c3db8a430e6e002c46984d90ace01bc0168027005206a45298a4f0f2e29440b682111b8a373c6f4893f14b2362c0dc820f1d722fbc5258cbd194a39543f78a49152e0ef47028b7517ba04d45d58885021a37fc0668b3d1036396c24e84a51ce6297c4a68bbd042e0cd464d8678842f1de434c421187ee2922106ca4f030629340dc827314a61e5c5a7820d16ba1c644c0420f91c2294a106c67b169d081e6248ad10f19080e3f78ccb0fde339c65e81ff998a23d20fdc665056d07c62d68a8883d320fc2c041b994a2000452b41a98306294c0158029052a06a40dc878f1ad2295a0f2c3e906b5075e52583dd0ecd06e652e818314a61c6c52741a98306294c5268797149d069e20b83f90a4906963d88ddb1bc505b6529860d0ee905a65cd8a5882c708d40e9414d91ba29720a4ca57098e216209ecd7f0e5904de28d8508809b013c02641359492292c54b8bdd17de339c52687ef18be1d3c65e4133846a2424325404b94a214e40258ade82570944137827908c504a6526879715c5047e3b9874e823b36043a94111909e212c283410d826e2d92082c30b185103ce4b48a5c81cb1b3c52a87b714ad03560798a5680df01bc3a540cb94aa09bc29c80c08177296c23880ba818711446b28c6081830ef437340bb82a6117a04ec2810a7e0f9c61640838122322203ecc710f2901ee3c6806f9b16364a034ca4b07c20d6a032c5b9082a0f4a01fc50d04ad009600080250ade00fc52c84c916c6293a018ca4b012200c201fc025040e07fc068803f006a01a401f8a4b012200941038a9f01a2101c23d806514aa0a7c2588a4900b23252034ca1b1491019652680250ade2a7c103803f14960f9c04880d100ca101c23d8a5d0002292464a827500d209244b34069804a2a7c103840708f6034401f8a4b012215bc52e81ff00ca293c3498a49192a099c325811702fe0004639855d0ad213cc06980690cca024c15b8be90dea14b45958a6b097a11f417a406980de14b43ff806880df074c223844902be29aa034ca6b088d0196012856f14ba1c6c527403f804a15bc52e803f0e36293a01fc60d149a31cc583402581a2000452780250c12069c55181a9035629746348a5913b200d45c48a4c806b292c02483f2804b293c000806514b200943c2808318d1009601a8417000200940c0818312161e82012ca4d004a00fc0328a59006a105c02d87ad000226d40378a4f16c614dc2a986ab01a201a45c48b2509ba1c6438b844514aa12c42f38c970cf6243455387a111b221c4524847b00f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc52e8a5902ee09840a8813f02fa0304105826f028a2944511890682a3296c14084d502a20634237826282ef29641828a3c82e705cc52e4009942200220bac99f10161c4a0b9c85706d9056e0018a5d02b6242c52880c714ad056e0b9800314ba212c1068a5302f229342cf8d5f06da1824579854509ae26d45288a9d14b605d40ad808f067d05ce1068a5302e605dc52a8a5902fb08345298a57060e05f4528418592020eb45d08abc82f7297442b890b080105de1068a5302f605e4526899f100e2c6452b80c714a104865498ab280c72a4c5dc4045949a13c410482110e16285a020c4250879000e0018a4c801f14642bb40038006003c4038a54801f0834529800314a2295c5668e050f6e362c4038d77079a23dc1db880f101a204465e81ab18263a2c29b822f055216f42db852b19d232940bb85650ab201145298a57076e14dc0d5822f1332010433a8b7d02e60554007890703aa14e409040459caa018c143817302aa102c007890709822e7c549810f18be07543a0853917da02541678369103e32bc6798cc501b609bc0228039137a19b44b784c31cce23641e288df1196077c6ed88a518560d7c3908537035606146e286430992340c2dd406394a6295c1db8537035608bc2a68675016e06d4335808f0ac601040a784b90a7201641378045007226f44b7818700c505de1068a530006294452b83b7101e20340d5822f0b7a06cc288867512162f6c1d440db94ae09d4132805905ca109c1a7829880c7036c0314121888610fa020ca5714a606ac6098537045e0a1405b81b5011e158c4c689bb029e135c29c89bd0cf209bc090827504ca058402c822703da2e72001c20d14a629440d58c13045e0aa42de852b008216f41068a5314a206ac6098003121626d4579404194aa267c2ad82150ae2084a00ec6070bc9000e1068a510a5616f41548a530356304c0bb857114ae329410983b70a6e08bc0c28dc50682007400181a91cf239ec50e8487147631f40ea8155008106a6295801d033a066c3238003041a294c2de82a914a206ac60981770ae2295c1db83411caa06146e287b71b16084c6bb83cd11ee190c6528e05197a3a2c29b822f0b6e33a40d481550816130462f81d517da0b3c40f8caf19e63314160860707190b0606788e917ba376c2498253058106a652981ab182615c452b83b70426381433a81a914a60a140d58c130c1619ec4da8af28353033c1c588e9035100761068a530b7a0aa452881ab182605dc295857114ae0edc1a081851b8a32941098537003a39e473d848912ba257c243885b0d1e01040b9840b120e109c21684310a16137c46c87ca803b083452985bd055229440d58c1302ee14ac2b88a57076e0d0472a81851b8a1edc6c582131aee0f3447b8643194a381465e8e8b0a6e08bc2db8ce9003a14ac2de820d14a629440d58c130c0e182c33d89b515e50076067838b11d2376c0d481550816003c2608c5f03aa2fb4167881f195e33cc66283d7003a01145048bdd0926094c2648e6709aa0a0416f43d794ae079c61582c0808339547028a570f6e362c6bb83cd11ee190c6748cbd0b6e0c9c4f68cf3186a31244958b7514a60edc745854d0cea0a1405b8c5f071a033c1c588e90082376c5f68a01059e2e4c657847d198a161472d438d8c1619ec4da8af285830e3426441a99bb6294c52b83b7030a37143db8d8b1aee0f3447b86430356304c7458537045e16dc674854d0cea29a4695808f0ac62fb4733870d029e317c50482cf103e33cc26481a917ba124a109c3d70d3a14820c2c5370612313c5d64177841a294452981ab045e0aa42de852b042a06cc0bb854d0ab6267c25c85111096248c52b8675016e06d4090866b0ac6084c06c80e3029e061429c82c100c618da288c53714a606ac11781b30a9a20ba1ebc5210d4630e21a0c99907ad0aa61068a5314ae0d042058409055229544038644868308345298a5914a2313c0d58c130a6e16f4288890b14ae0d044da85bc86832bcc408880714aa0d041e3826915e1172e1f380910d5916f6528821914ad16de62f832888a3317c228458f9d161d322c2cc2b1415137e26f8a54899335dc03d84c88a03140440f455b82f205ec58c453b819e181c29d40ff81fe1c422abc60b0fc114f654987f08a7711843e2452d97ae0bfa295ca57069229420d9ca5302e606cc10a443f887e1daa292c8d70f3a19a2290c99f100e16f228ec9f512162f6c5ab450f9332267c25c814088fb395423e44c994861322286c51b00a101a652580b300d10aa61db8a590a920aa225dc4b10ec911f623e8a5f0e9a104c25d843c89e7104c21e44c99b9e11946f18b7508d2132226fc03905e20b0226ccc5f059d13264a38b93195912f611a878e8447252c11144bb8a3a12be4a5847f095317d473344a59cb611f2111c43b1d0610843a684248423293433f8223042112866fc84de892f2224740447f9036252223ec81b1ce511a66f48dfe88cb379c49844419bce37fa005c00b11a510ee75b895288733adc45644259d6e1a12211ceb912a5107675c88ac88273ae4342424f918a093c46343f187d208d43d7403f8b7200fa099c7b302650f9666f825a813f11c4226809f08c90ab61568a58856b132c15a402d805a29420d3c403034d0f8e0b8852a81930324529416787f21ca20b2c16702c9) (q (ReplayFast.packedGroup 6 0xe742528e67095e17d4020427b9cce0f5c2fa804a83bf077c615409b87ce29440488231101a124c3168bdb173e178c31d8285184e09ec511825717d2024c04d84468927105c4858a5d0356316a243c9b511f6053a21cc90b10be218445f8b4c884710e4243439d9862252c1ce843d084a0f8c5b0842285d30ba452e4491823a0bd2243ce550859102620483210c010a6614c8cc087170dcc603838a88fb39fc254849688ef318c23f804088cb242c00b4313949602441898c9f07e511565c98b71085b129425783a908aa10f207dc0fb0859118672a842080830e741f1804088bf29744858a0f0ff1115e4c58987101e19ea210c4a5095e0ea4210845588260f8c21185f51cce28d2225c73115b61f420eccb4b03b110ee268843a887f124c26c81ff04fe33a41068c7083eb1ecc40481f4887708cc29742e794ae12fc17782e6818f295c4428bab018e31c43a7424b9726092c6318a351cfe252c211843e87db0acc660843b04920fb2221c38306e510fe1db838d087910ee1c1837487db2dd45c983ec887330c44a583a9087a104c0a283e287db318c23f83ed07c613ca218c2e3172510b61f18412842726d41098a5a884f3a1421c441d9d0a1072211ce850b1d1006742875487db3a0c20e43e39d06163a1efce5d1cd90f5e72d889a878b360439943b79d1618e21d4ce8b08450e76745843a871b3a2c3dc438b8e9611921c0c64308c90de668a891e86ef345449543738e9624aa1b8cccb0d110da6282875086cf14146e8435f99da374219fcb03067d011e5ae8046813f027c52d4227844e31420b2c56502c906ce0d98a5c801323b4004423b933a14920c7c18f07c5059611d816482a727a450289e681fb296c29a83e7050202441bc8d6b06f60dfc0a981d903b603f43dd845e869f296c27f8ca0818b024452b80c507ce01fc62c40c594ae30cc04683e70a7203142a6427798fa20e412882770fd505261e9814883e707cc52e402b8d56147c01586d70ca62e7a1a4cbdb0ca90d0e5898166867f2fcc415432798f609ba172c231006a0b92185c6ef0de61f32174c85319d50b961ee8a51012208c460e8366806b00d452542e39bb60e0c50042cf8c521e92165c90106e50b066ed830a85530e0c669429b8a7e02241c08c1b18ea2eca14cc1ff10b909f63538d0a84f329643ad8278847308e415e820a84f327f441342618a2e149c1ac424b910a335a124c383105909162ce875a814f378c053423794ae09f414d82e2845f352452b401b9bc6006c660421184ea0922062c5b9042100d60628034844f2954258829f04ca0bac165422387f6355a10cc04f03ed084e26b8bcb174d084602485be841719ec3e441cf8496091452d87e7046e20020d9c9eb18d906a63dd84e0833f08d4026416f98e205ba0ccc68f06e20f7a0c6c6ab132626bc688417d82b233fa0b7ca4d18be1fbc402415b90fa256a0aac94106dd029e7338e5518c6296c3a1848916e23a0c72d8e5514b6399c24480a680973a0c0254151933217420a7c9990d2e262a0a2c5f516e5030e34180c2825f054413741058d6a072a053ce6d009711fc4ef403f94b201dc1c083428007000c1068a53149a00fc20b804b014e29446af8411020a26d45794105893e2bb207cc45508ad029e01f800314ba08345298a59014e295c403880f101a29545ed83b704d20f1c528822f069203e4528880d14b2105c43c8abf020a13ac0d1833b050e026c1a88a930d962e7a07ccc5f0652029c1068a5300062974526804b14b2295c4038a55194a0c9c1db803f101e294462783ff1cce1fb4745817b1bb60e0c6e384db1b161edc47b8643123e20441e3826915e232f44068bdb1aee33a4174814514ae000c025820d14a6297452c80a7101e29441a4822f1022201c52a83c704d22bc44068bdb02f600fc20b88bf117a230c1ed81c719b2068c1bb855f0ad6173c0a7837f06f6067c5b6821b03b609340e780f9025e025430b41459c0a051431685c0828b29641c18dc7082e297407984eb1caa05bc5ba81e3128e27b421d8cf3087a30d43308424814f296401f820d14a6295c5288c4f014e29541db87ed149a00fc0258417136a2bca053c00314ba293453c804b94ae0864528403f82b629340018a5d041a294c0a2818d121600fc425859f1abe0db43048a510a8a08bc10a8a5706922f841ce8a55076e0554266855d0ad2128c2488059136a012c528814f08f61d042e8808f1332095c12f80a68097314404481d503a6077402581990cf1055652e890b1abe29344da8af2807f000c52e818d1216293452b803f02aa2d3c52a403f8006063452e890b149a00fc5a78a5482ab000c52e886110be118452c820d14a60edc0aa829f14a20d246278c091a7e16d4305847682ab000c52e8a59121605f41438aab0b81036e17883ec807f08345298a59031a000c52e890b06da29446278a57045e15140ad8a4d076e0c1c1e38269007e288c0aa890708f6075406d890b169e293206dc0db10220a7c4da8af281b714e457880db04dd029e0538c450895063652b80c714a1061e4808abc828b29340018a5d028a295409f8a57018e29420bcce8b044505de2b98af2828b000c52e81451216295c0638a5082a309e42f94145841a294c0ad8a4d0006295c0a28a51018e357c2088c3f136a2bca0a2c29d041a294c1db83db077a) (ReplayFast.packedGroup 6 0xbee4038bd90c2618446428a4c859714fc2ae406d94b609441fc85c500da118a0efc1df14990a4e52e8a5b0a6a0fec0d58a4b1b1208c41f38091006a303c5bd817f0f422b2408b855d0ab214543dd41df94a229741498a5b07f6295c67e811101a2077c3558a55001629644cf8d1109ae32dc15e8a4b046215d4048864a857b1e5c40388d50c1a19c427c8b0710922022149c1df14aa201c4eb8a4c83bf295c52880250223002c52c811114ba212c5288a5503be044452e8a5114aa295c000813f1499077e6828ce317c20fa45258c0f022a044c0ef880713ae29320efca5b0a7e09445268169900e129c0dd841708cd044652885370016296452a8111100e05a44258ce30f7e2f841f48a4b181e04540898a5703e629320b4ca55022229440b485370356376c674800b1b8a29646ba8003052621e4424884d105e0af42b2855914ae362c65e834b0bd60a540ef880713ae29320efca5b1cd20fec6198ca517da1aec03e81cb13a233cc2b38c35149a17d44038e0507ea267c27c898716ee26bc4dc84671caa11ac1c78d3b16ea251c1d4843d08260f8c6318b931402312403d82fb03bd0a5652580b1061e292a149ca550222201c52885370016296446a8d05017e19c41f48a4b181e04540898a57149a07ce34b899f0c8a275c1658986822329340018a55001629640b48a5103e614dc0d584030ade154c08888d50526295c00080d90c5a13ac22284ff0c0e00742ee87f10c5e188431586c916060904475881510260c2c2bd85c912fa1b8413841f3880606ac29b856f02222354417832106462c4c10a82311496201c338419f833e292a0b4c16902f605a452a81f3100e275c526427994b21c0c37f89fb0b0107ce528800b14b229540b48a4d08060fd40d5856f107e2354403852f1a4e1a5c4cf80bf0ce2092c5258231052a174c6be85810afe125429189fb04da111c5fc81fa82d329540058a5903e629740b481f314a2297452a800b14b2295c52d84c7107e1efc5f083e91b120fe45bd853f0ab905a63df8bd911c6239c44581731232245c52a880714b220fc4fa884111aa2934149899f037607c450689af02d228cc53a81c183821e6c13c424b949a16b437889e3097d07ce52d8a550016296452b883f11aa29340f988071a4e1a5c4cf83fb0ce20fa44c384d714a214d46c482f683e7295c0008a5080170fcc295800b0e36092c42b8a55149a0a4c0f98a5714a2009400541f3831a201c0f985210f46161c54843f38016295429583f316ce001c52843f394b6092c52a852b00162a345258a4d14a214d41fd83f3000e29421f9c80714ae06ec6c484d707ce0bde5bd855c8017002c2958a55027e2932005cce90a86002a165c4d70ab901162218cc10945002e6ba800318e22954125852b100e030c00585eb0d6a296c1658e551c0a293462f87ef0376129c1498697133e135c4d789b9082e245c48c8a571b16011417b8bdd14962fbc5fe8a9715de0dc40dc885d0ace15dc52a824b0a56201c52684a7122e246417b8a4b016206ec52b841709ae29446c48cb7046233f4137804307e515de5288d8901aa371c3df83e916f614fc2aecb5b00e9035652d85f51cd201ec1ba8b7508ee2e4c4168cc10a7e2d6c06a44a38492128a2a1ca510002295a25fc4bf149914ae2ae8a510a8614ac52a455d9502296a2adca4d031e21143cb88090d9a1e422a1ca510a86092c52a8a4d100e29740d5851b13ae19145a7856f172e24344878879062a0c5c29e8b13149608c410a453d91d214f22a1ca8114b514be4e4871c81fb292c18483e7006203f2295ca5d0356001c39c8c5a8a4f30ec52e424b849629542938a5d027e2932293ca51000e2954125880713ae2932292cc650e9d0a6e5ed8b408497295c5288a550a4a000c2938d7514b617d404e8a4b100e13ac6e38bed050214fc7348a4d0fde1a5c4cf81bb094e19f426b841712322a4c05d8cb70536282406a82cb1caa31c41a584cd00fa072c4798cbd0706376c7028a4d18be2e246468d8b0bfa2f7467481b903fe34ec3a7807b16ea21f424882e30495149e5408a5a8a4b295c0008a508a4326cc25385178c22184c17f4511886211da285cc53194a331a1a4c34904b512fe2d68d3083d323540f44295825202c414a413194b6282409884bf196d141634b89b508950a5611881ab0ba635f414a8a6e86af308c1ab44ff93ea177c1e0854281b3292c01a80b1046228a44a1858d161603645da419f9a0e067c59941f183e22932279cddb07061c92267ca4b016200d426744f180fa31c45268c5f0fde323465c41a5905a0694234420597da292c3b9820489d7212c66a44e194ba212c59d44979042205c466447d93b6118a200c41308fa1002213c3cb15bd0f7e52e81710e421ef213dc9b50d2e297431689f313322edc1698721136d0516252827b07be252c2138145087911665078458884b29745ed87bc828b10942008e7f028a125a26cca570086347a0a2c1451ca9002e35a800a89ab114435a44cd91921ad2116c22d11e913266ed838314ae1edc1bc42a9910a092415444239726108a261c8e70ff90b566488b468047345c0118b7c85870b0c16a44238e7a108a260cb7d0b7215245c34035846200d2254c8110ff50e764a38b9307390ece1d981cf04e1128e5ba849f972611da1cecc6307520f8c209843c8083))) (q (q (ReplayFast.packedGroup 6 0x1a5c4ff8903123a1b6c29d89cd12ee0724340889d113107a655e8d0f102214a403a842714fd077e5f681310e9d06a652b828114a2297429a81ab197a33a40018c71105e32941b1835d02c20812098cc030262282409183890fd5047e6748c5f0652000c6388a4d0fde107c27186b50396031402d8a590cba32f40dc8641017227fc5ee83411cd21ec46e2800b14962fbc54b811f14ae362c3db826719860dd4660882d030329643d88dc51c0a108c5b8888506962eaa062cce918be0ca40018c71149a1fbc20f84e30d6a072c679864100b602e41a08e69018a376c65e8a511b8a296452e800b1c0a05bc52b8d8b1aee1edc67e826710ba0e046608de308d2108c5b88a211bde37c450c8a31110622bc6328bab17ba1d3c5f680b1030105be40384f907a9031652e8a510a6e02e40d5805b0016292c118809118f6074c526834114b6307406240b9949a000c3f78ce918e202e406181ff18be19720b0ca570646294429b81ab016208c463d80990a9a16e402480870d19056e4cf81f103d1026610a80990e8102e605c815b11d2016c52c8ce918be0ca40018d6509c631c435a81cb0fde197465e81b90c821ec472a8a511b8a002c7028d271aee01ec1ba8b7514ae1edc6c5885d198220b45c9842d16e222145d581610162016c05c815b11d229646938dc50016000c6748a5d14a206ac72a87b118e2317c32e83291aca138c35a81cb0fde32f40dc86411aee01ec52b87b71b1621746608e0506ea2dd44168b93085a2dc44428bab01f626d434b8965046202441f3815d0d5a1a0437881e718a632940b74161994a08120adca5d14a214dc5258231035602440e9896502ba31ec0588ce918be0ca40018d6509c631c435a81cb0fde02e402d8a590cba06e432086970f6239546e2800b14ae1edc01a8d891a46192c0f285390086045c2ba8d77143a09d4132807b02c2362c42e8cc101f60e744da8e6707f610ec0ac854f0ab206a207dca5b1cd217d41ce40b9949a000c67480b90fde31c462f83291aca19740ff40b987ea297452885371bb639540d58cbd1b8a296402d8ce9001638140018c7117ba1a0c06184d509c6072c679864101722a3c10e8a4d18be1fbc11d8a571b161edc133838116ea03ec2b281eb02b61a5c52e8807133e19141c7898682b735dc20c885d17da33040488c7b07ce378c35684691462115207dce551c0a376c6e28ce90006030c34184e318e213540e58cf30c82362c133838116ea002c52b87b70172317c5478a5d14a214dc0d58cbd14b2016c07d8003194a05bc526869718be2a3c6ed8e5518e2267c0f88a270d1e28045c9842116e2378c6608cc318a608140c081e681f735dc42e815b19822594118809118f6174c07d81d3013203120c0c2310b9502e6674800317ba030c34184e309aa072c679864107ea376c65e8dc514b2016c005818101622fb405c80b71caa29747028c7114ae362c3db8675149a099c14387ef07022dd462f8419100e358a0c0ce551c0a376c6e28ce900062f74061868309c631c426a81cb19e619046c5826707022dd40058a570f6e016c1fa818117da29745288537035632f452c8a4d18be1fbc34b823b0832201c4cf864513ae261c20d8a5b1cd226bc4dc84670aca15640ef441b94ba14dc72a8e05105e1f2c65288d5040a35dc248887d1bc6220c2348a07144210820adce551c0a21746608de308d22e4c6528421040a056a20ccd8b1caa35dc42e8cc11bc611a45c9842d16e228846f78df11432220c457852517550e3e72a8dc514b226d44d789b908ce296c73481df88d617d41c781de830333a4061868309c613540e58cf30c82297452885371bb639540d58dc514b22594118809118f605740e985990d5e026452b8d8b018a1edc1f3826714b6399c35689b505f6060431a8cc110f221746828d7684a732f46388c5f09e2323412943f58016297452b829594a214dc0d58a4b18f60244118896501620f9c14a864b07e615d420580990126051c276844c87e7292c5288537035600d42a6829487ab265c4b08b7683bf381447b8267070228040ef41e983d2296207dce6714b639547028de308d22e4c07d8460878b13340e5439d9c0a0dd441681de8697296441f87df10fe349a0f2c8071a4e07940f94293822a04920b2ca5d14b60fec058840902ca004c14941a99b122b7c11880b107ce02440188313181e05fc12886f516562e740d4430f9c0a0f14624837516ea251c1d4843d08260f8c6318b93105a33046c58cc282cb296c0b283e7016200d4607825708ea116a17dcde31b8a2964702838108d22dd45c9842301f7318c5b8894b1bde37c451d83a9116a03ec21e42c59caa17d46ed8dc51c0a099c42e83810036077e5ba839c8037376c6e28a591402110400d874280b72974201805a8307294429b81ab0832106c369856f1496133c514823118f612345418b0a83031c34255412580720bc45e24111997a32944e8405b80b629742b78183030215342a88a5080b7002c52b829f00b629742b784b1139601e42658a51035613745af82150a3208941df84e5106a0f543b582c515ee00e43d0847b044e2bfc0928b08817f293432f8be680b7201c02d8a5914a2001c52e405b94ba100c46a856f14a206ac02d8671017e292c2e9818303021e82005c11103be002c52c8a5505f60444528802514ad) (ReplayFast.packedGroup 6 0x2a6425381731aee197461a81ff10ba0acc0228dc710da223c3e7418397de094c3208d8b160a060c20b82ff04e606b20c1cd8b0d2e061472a87ef02f639a47028c71094e35dc42e82b308862dd423b8b93049206541af417f9b1623dc0bf8a4d0d2e061472a8c7118be0ca43f7841f0d6a05ec73488571c0a073448b89190a5a14f44e68d771b8e19741b88cf3186a3124022818310b907365268697030a39546388c5f06521fbc20f817b1cd23814253859f1aee04146e38cf3186a3124022885d0cba07fa0bfcbef02fe105c67480030016295c3db801109b6062c0bd81b514b507166248044836b0c1c01a8a23035b08c462783070122170c12b419595722eaa0c5ca4d0d2e061472a8c7118be0ca43f7841f0d6a05ec73488571c0a292c5f68c8d06e233cc0c58a4d0fde31c462f8329083e1ad45f68c8d06e233cc525800911d22f5c34b81851caa05ec7348e050e3e1c8465e8253173e14b43208bdd0e5e356c2538173132a35dc5028d8b187a30d442e874f0566110c5d58b7506ce092424f418b9b162a640bf8917123214b429e89cd1aee371c61a8c49008a21740c1cca5045905fe52687ef18e2317c194841f0d6a32341b88cf30d2e061472a817b1cd2129c2cf8d7704a6371c61a885d04ce01120b7ca5702f600020b2cc4318fa09ac0f1415794b6131c1528c4f07a6095a095c60500ee014208dc09102fd03a631685c119b1038630e85c881bb296c0da812a80b715bc5258a29043a02c40d589c5046216341f380910a6e0ad42a68183181e05fc0e9851301c203740ab88688023016c540801080b7016c00880e914b60594526811b14a209cc627852682cb016c0748011149a1ecc3068c9318ba294207cc25108b503a652b801102de2942068c29f078e09a428d84b11a96014429c899f16460b32008c05b01f200440c5860d032a07d4526401180222932032c2a100c900c612a82568023000c0b289b909ae016c52c80f914ae03443d9860d0022294452e80310a6a1aac005823b164a1c645cf83fb019e0fa447488e508760a045d38c1507a60b7c37c815d009e16e4374834f0da207b417385f70a9a1f2c29c8291006e0f2450980e882cb03e402d8165031618340ca81f514990596526805b01f218345928719173e297452c805b01f2295c52880310c1a033c474843b17ba000c35583fb057a35dc0b28bed00fa31c408287b303521fbc6c5800b025a1edc47b80111cd2003c67e8025018a2c5433381b9058a317c21f416580b603e43068165031606540fa8a4c82cb296402d80f914a229740188535000606ac526860d0d562c9438c8b9f019e2d4c31a40f98016294400880f8828f16e416b84d281f329740078a4b02ca295a016ca4b012208c429a81ab011a0a0401a83e7082a0e9458e8b7b08b605640ec401180b6296407c883f002207a43cb8a4c802329340018a4b14a2016c52c86ab002203e4261883f136a00c452e81ab0476043c16881ad00b62944525823114b203e452b8d8901a2297401885350356002c1428863012a17bc3af864b005a07342dc8146835b115c5a38b9f132a2aac1278935124e24dc2fd81ad0eb627f4419877b0c35051e08a822e821f184c3088b5d05a903e6001805b002203e401889b5021e293408dc60d136a2c940fa880d0585043e55589370d5103e60188a5d14a206ac52582310122293407c8a5114ba004402d8a590276295a008c03114a229740d5856f0b12002c00883231626059c52b4031949a296c4da805b0d56297452c800b0476295c0688031082e32442018d1719062aac0e18811101a33845cf81f5021e102c011880910c6071452583f3006e01244d98673098618c43da83e9067e27ec3ae403180b61e5c0018a5b136a1aac0f5811b14ba296c0f5805b14ae296452880310275046e525860d160e1c5c38c8457168e0c342da86b7182d00c602d800314a229740d5879714ae034452d823114b220fc0f48d890d56051c3c0877f098608ec4da853707ce024463d8d23006230340e9811b04de013c18980050e621bc4379824504e21ddc3018473111a224c4488457152225c4418414794b626d43558a5d009b14dc0488d23181a013209dc23100060d043cb89b50d5606ac29b8091181a04ec3068b070d520c9209dc23101a20f9c04886ad0a6e06ac0e98c7b12ca36241f98d23062609bc049804d0de21bb4002813b028e1dfc13887770892177c291874683d7294452b802500b507a63068b0711d21e4c38b855716b1003e1e784b70ab2003a0efc4df0b5104965258231149a1a5c0058807133e295c6c481f3022a0d6c09283e90dea125c35c41c98a3601441238b7c81732bc425484de80b702e402d8a8114b5016e02d80b914a2002c62783c70a4e124c01b8a57054229343588d4e83531bc4371416f9496297418481ab14da00d42934131900e275a05ccce9000602e4061811f98e2293462f87ef0cba07fa062ca5b050204c205cc05b000602e4526834114ba295c5288cfd14b60fec140843b14b203143d88dc519d2317c1948c710fde107c27186b50396197465e81b90c82362c133837500161edc08f89ff17ba39a40b78d7710ba33044168181035215640ef80030682295c5288cfd14b60fec140843b0a6a266434b81ab001602c4118896501220f9c0ae86ad03d223a452c883f0aae)) (q (ReplayFast.packedGroup 6 0x251c62f8bdd1aee362c7348e050e9e2eac1b3882d1726318c1f1838d087a0edc73f8a3516e23294217415794b606f421d812281cf017c0058a5700221a5c525814502de2f5c4748a5b003629641e3851b04d201fc6ad881115e203dc52d83fb0a66027a03fca5904d2146c1e383fb0972137c05480f680bf292c008800917ae23a4005814502de215c34b801b14b60fec0078a57120227cc4cc8663157a1ea44338a511022203427b853516b62f6c0a98a8700fe21bc3268a9311be27342ed85d714b2017c1148269151e2c8c57880e700e901fe5288a5b02ba0684236846b085210cc3b582f105da0efc3b1405f94b60fec528853516b613dc408800f14b20f1c28d826915e201d41568077072e13f419d89c500fe017c1c9854b04662db20a2ca5700022942022c32104be1b0a020ca5915a615bc1a183170519006e0088a4d0082051400d890b136a357c579401b8006002c0088ce9008a006c5258bef14ae01040a281b31b8a381426d807d0f6e29346388c5f191a13343f7837119e6055c4808e5514b60f9c528825316f6362429f864104a205a46c58d77035906ce52d809d14a1055e52d86971abe129c55e8d8b153235dc72a8a51035a02746e241458082006c52686970016295c5258045002229641348145121626d4555827b0a3e2bcc52880350135051652d809d14a1029e061815712023952020ca4d0036292c52b83e70022002c14f84b10082212c053813f1216138402c836d14a218242a28b7b1b120c9a020c00b14ae33a40018c7100362fbc62f8c8d00fa133452687ef06e233cc0228a4b0f6e2a5c6ed801109b6381452c8dc70706329411686411a76010409f890b04f635dc72a807b16ea0b8c5c98d8b10ba3304279814505822eac5ee8a44814f000452840418002294200dc045002233a400584db0006295c053801b008106b66ed810519e630d4624838102562dd45c980c2832b0574109412b9bb611046f187730531006e4258be11aee1edc6ed8e0518e2293462f87ef0652107c00d87b70256242c4808a5b1cd239542fa8d8b11ee212c6c5838318e2317c1948a4d0fde107c35a8be11aee376c702865d06e233cc61a837916ea11dc5c982e3056621740ff412b98e2317c1948a4d0fde107c34b884b17c235dc7028d5f1b162af408288f71caa33cc32e8c3503fe132442e8b75056610c4095401b9b8a006c485890114b639a472a8d8b11ee19740d6401b9b8a31c419487ef083e1a5c4258be11aee27d46ed8e051abe2bcc3fc8d8b157a135c4da854514a2041447b8e5514b639a4679865d0bea0a0461a81ff017631240ca885d07020c045ba819b0256006c5c941ad8bea1ad43f7837119e630d4624838116ea11dc5c984411bc6330442e81fe8083000c0228ca514b2371c053801119d2136c5268c5f0082242c4808a5b1cd239542fa8c710d760ca43f7841f039633cc1c18ddb1c0a362c54c865d1a7608b45ba82670a210106674800318e2002c0228ca50d76317c1948a4d0fde107c0e58cf30d2e29641348383078e371c0538a570f6e376c00884db1c0a129c6c58a991aee30d469d8c4905c62e4c262812b1022203c5788157136a294413d8cbd0a3e39544e88059156a01040f1809b040a13cc615849082af04ac406880f17b6296c73485f5050211dc72a89f3029e26dc6058bdf042504ae34b8af3157a26d406ace550187296c73485f508ed029e0058a570f6e01146ed801119d2136c001829f01aa212c5c18923014e00445c1884b0ce2234446b800b12462f84258800304d20aac4368bb1149a0c340d684171216055c52840a79b8a31c45c1884b0ce2135406188d111ae2f846bb8e05149a317c3f7865d06e233cc2b381c10d2e1fbc6bb8b83109627d43fc8a5103fe000403d89b508b209ec0d98bb7070217dc72a89ef0d022dd43d58a61127a16cc2da81991b1606b4500885d04da2e4c6608af1014d0356526800b14b209a41e384b114ae004406a81cd100e20344bf8bdb14a2002c25882ab078e0a7c0088c4f00020a8c604827b01d2259c09541cd94a21a5c52b8a59174a0d840058269078e12c414f8011189e0004589813f121618b41d081fd05562ec415182ed13b2288c186847b0b82089c1b68077072e02242a283bf03a602640ee856909650706485800114a106b634b8b83109616844fa87f9084a29443e78001127224ec22c81b31a79035618684f917610116005801109b6000c6388c5f065229343f7841f008a2964082865d197a06e467481ff0c8208ec34b8a5110ae16843d889f51b8a05ec7348a5b1c0a17d452b87b701aa05ec52b800114a103560c28e55035a292c5f78d89152e065420b891701aa35dc403815b1a4e235467a899f037629d405f88e311ce26bc0e040d59c0a035408e8bdd0e9d06562538194835b38140b781959aee362c03d885d06ea33045ba882d093d062e52d83f9098e2d6c2ae835b07d20e64682822683071bd4149417f8b261b02022c04514a105be40388e9163e201c42b86710a5a126a022c17b14b617d40058a570f6e004467484db1c0a000c0b7817f0006004400584db19d2295c3db817b14b617d40b7818b152e29346388c5f06521fbc20f86090e4232f40828cf3030631c419487ef083e0414679871f0e422e7c34b81851caa05ec73488571c0a14b433880631b16) (ReplayFast.packedGroup 6 0x3814005805f078e29643d88a570f6e004426d83c91b1623dc6e28ce9000631c462f8329149a1fbc20f86b50cba0dc46798075133e35dc61a8c4906ea2dd44a384b900360fec0048a97028a06ac29a8061101e20345ed8bdd00fd018652d83fb0a6a2d6c1e38a59109629ec49183991b122dec137855d018a018203aca510006002c02f83c7149a1a5c0088a5917ba296c03285f500360fec72a8ce918e2317c19487ef083e1ad432e837119e6295c3db84db0792362c47b87b11b8a002454b81451cd238140d5853500ea201c407880d1aee2f6c61a8c4906ea2dd44a3807f9b1631c462f8329149a1fbc20f86b50cba0dc46798d77186a31243d8884b1cd2381465e811f10ba33044168b9318c60f8c1c6843d076e39fc51a8b71018e2fbc5f489cd11be0574296859a80eb0f1c52c884b1246261c1cc8d8909ae0bda032c00b00be0f1c52c8a4d04761a5c008884b13ea0f241e780090162295c0a28a5b003624044cc81870f52053c3318baf14a220344dc8bdb02a627c403285dd0c9a1b1c10f8a290bc2159427d8475034101965268a591786090444b830b02fd017e0048a5700ca006c02f84b900160044526899914a2102452d83fb07ce14cc05881ab04622d6c619809109de316435685a9010e019c57d804902b22ed2032c05f0972002452b8a5b003600440058a4d133e0fec03a89f500ca2044407880d09ee25c402c8bdb18162944586823101e2362429c80e680cb017c526899f0016006c52b8009097201fc526800b0022006c52d8a5700120fec05888e9163e14b46088a51035614d41188b5b05020f9c20483d301ba0a8452d83fb07ce02440de83d300ca1ab4128854d0101037636c803d01ba095a03fca5114b60fec29a8b5b1b1214e403f80c500b2039a078c811139a2e7c2cd815d03aa03fc3a040e7968a25ba062cd890462296c1fd80b105b60b640458b7b01f216e203fcd8914b614d41fd80b10aba0f9c1ad40759332267c03f405f94a2002452b8a5b00360044005805f18660a041f3809109fa058202fc0090462006c52d853500ea203c403881100be295c0a280110016293434b83fb008a2d6c062869714b614d4407880d17b613dc4038811139a14b45cf8d0f0b361f0404f40c59b12027c29c886715ee25bc17f8039050a094422d8256813f296c29a83fb16b6236c2ae407594a2002452b807507ce296c140801b0022002c619809109fa058203ac011028a1c4c48b891900c6294452b8d89001605140088713082e006c52d853516b614e4007805f109600240588a4d024a1a5c4c384d70aba00e41ad8d5112de0fbc1ec82d7043611f202fca5114b2002c00d800914ae296c43b826907f614d45ad851b013a017c403881115e203da02fc01b14b60fec29a8a5716b6293434b8009002232ac058814500161c4c4c389171232135c0318d89024a01d41ad814715e100265268a510016004400d8a5700061a5c004809f1096292c5f080e71022203c40684f701e2017c6e28a5b07f610ec007853316b6031472a87b709b6362c47b8d771bb617d45f6807d028a39a46748e05020a33cc61a8c4907022dd44a38d771b162fb403e8c71020a33cc61a8c49197a376c3f785f518be094c646885d025633045c98de318c60f8c1c6843d076e39fc51a8a2111062eac5ee874e824728ec46d8a3080bf0f1c02f40f180222f6c4258be114ae296c140801b0a661a5c1fd800b001e051448089990cc6053c4338ba708ce305429481ed02ba11ac21484330c9a1dac00e8539012a294421d83bf1932276a073ca51000600440a28a4b0012027c4258d8b17ba1a5c0c38e550016248c5f08d7714ae296c00d85331bb61fbc2fa83fb001e31c45f684cd00fa1edc7348ce909b638145ad843b018a199c1b88cf30ace017c6e28c3518920e045ba89471aee1fbc5f6807d18e213345ee866706e233cc6c58c3518921a5c0c38e551bb617d465e81ff025621745c98cc118c6378c1f1838d087a0edc73f8a351442220c5d58c5f0e9d017e52d83fb0a662d6c28d82690612313c1aa853903be04bc25c805f15e1027e52d801b0a661a5c1fd8a57028a00440058a59078e146c134830901ce2044403850f15e203dc04f8c151202343a073c00b0036295c2048a5b0d2e0fec0a28011030e294407380f1037605bc36940f194b209a428d8a5b07f614cc04f80f700720f1c184810d06fe0dec34b800f0876039c0b4846b024603c20b7c4d707a5039e52c82690a36296c1fd8533013e03dc184828d078e2bc403f805f85920192004c003001600440a28a4b02de35dc6c58ce918e2006c3f78bed00fa017c0738a5b17ba0f146798c350f6227d472a8a570f6e136c47b8bd70bea0fec7348e05001220444068bdb139a2e7c17f8349050e29442cd8cbd18162d6c0ae8ac70cce07fc42e82b306e62dd44a387b10d2e1fbc52d85f500360fec0058a570f6e05147348ce91c0a0a04109851f035a313c12384c0835b3714660882d1726318c1f1838d087a0edc73f8a3516e2317c06340098006002c0088145149605bc6bb86971b1633a4638801b0fde2fb403e805f01ce296c5ee83c519e630d411d87b11caa295c3db84db11ee00245eb88e910ae17d41fd8e691c0a19c458f8d5b11a20bfc4ca8a51197a304429a8b5b180232dc504866703fe2174159837316ea)))) (q (q (q (ReplayFast.packedGroup 6 0xc5268c5f065235940828a5705021a5c00380bd14aa35dc1de87b7159a0a741be83cd14ba29646e2823b0082376c02f8071171233a4679856700f226546c58c3518920e040328d6f0e2a1a3c091870500ea02ea03ccd7714aa0f340018a4d18be0ca46b2810514ae001c05e8acd14ba296c0208071171233a467985670d2e0df4528805f1bb6371414e83bd0a7e0a0403081231b1634ec032407589ae06a2038ca5105020b945254065949a1a5c52a837d14b2018c72a8a5d1b8a1edc6bb8c5f0652359463881050fde2e246748cf3186a312450087a7003e334c6f18cc110ba19740ff406394ba24046af818680bf001c05e8a5714aa0a741de8d1d063a0c641a18a5a8083001c05e8a5714aa0a741de8d1d06fa29645668a5d1b8a1edc52d8a510a7e000c5268697069a1ec402f81850182018c02081e7033a09da031c007017a0a741de8d1d06c62b3452e831d06320c7c1be8a5914a2292c2a08035046218cc1f58a23013101066bb83cd149a317c1948d6518e204143f7865d0372159c6c58c3518920dd465e8cb91caa29745c48ce911ea2174660882d0f4e007c6698041110901865ad80bb082e343a02fca57000e02f452a829d077a347418e83190686296a02dc58317f1014e526899f0869011626b87c300b101062858baa805b295425a8d3680532d6c52a829d0182157406584d719f60162012ca4d14b227d40ad4023863e26945cc80c880432974425836c803f39a452d8e550bea318c0bc401394ba1c6c5928ba91731004653182b6801f098452e400d97da292c65e8cc100420bd2005ca591b8e33041544007949a001c008800d001e002c52c8a51146e1c6c2708a571712292c1f9840b0275003e0038a51004a295a005ca4d000e0044006890b001e050c4088c8315562d9c00583c714a2295c4da8b890c5a16941348a4b1b122d1c55a8285013607240bd400f94a2295c0128006801b29440088007149a2e2452b8a4b046200340218d22801b295c5288011000e29345c48d890016003467e85390026003c52d802d0a6a292c05881e507f627d4349855d04a209bc26b8ab7018a116c3f5839500b2011425c848b130e24645cf82850bba095c1e88af68037293434989011332343c42281830ab9004e52d8a4d001a294400880071712295c5258d890a6a06ac11880b100160fe414f84c70ade31ac586822f0aea14e4021864b046e022c1a1400f800e29340058011001a2e245258a5714b229440d582310162003c07e400d8022001c5268b891496294411880b114b6002c52b8d89195600342d08b990c66339429f891716b633e4009828107ce024408d836f16f6303c2ae826f022e134416d805307122e72009c7d71116033c4498188801b002c0088007149a000c5c48a4b0162294452b8d8914b632ac23c800d0bea39543db8c7118be2fbc64683290fde107c35a837103722a5c73484db1c0a29646e38d8b1532004c20b84a71aee30d40e2885d17ba09fa009c007149a00445c48a4b0016295c52d8a51036a2962006ca4b14b632ac0048a59170614fc0c5400994b6131c14f83f9096209a406d82ca800f017c0018009136a0044485801b0016293434b813f0c5a147c52b801f001a2044407880d09ee2e7c2e08bdb050a004c4fa823b0bba00a452882950a8a280c50783c1003a0254020800300120044526862d001a2e7c005801b136a017c34b813f1216147c00f88110026295c40785c1052a007404a83c1101a2a4c5ed89f50052283c501854514a2177411d828509ee10242b789751626001c10a82350f4a090411e88b711a20a3c01181b68083070c020805b0482234419e87050045016e53187a50d0208d43934041878e0c241aa81c8804717dc48d85f90c3e05741b581d08027296402082470806008a006c01f14ae017c0018009136a002c008890b149a1a5c28f862d027e006c00785d115e626544ce829f0806016402089f51096294414a81ab0ce2248c468800d0fca2a4c462801302e2007414d862f0c56246a009ca51053e1a5c553825b007606fc35b896f0afa1a0417782f105da08d40ae82b5194d003652880070a6e06ac14a840900b6003400980b7064627e40478bb50ed2089c1a8806104da20ac45a88b30e0a1e92030c40314a206ac2b78323128a0a7c00781fd0ed6029417683bf0ac5016e0d58403053e15bc2048b13042a01e411a87a50512089c23d80710ce9010652c83c704d2146c1848140803f29440048011142a295c02f89b50016242c52686970a3e18b409f801b00822044407880d173e147414d828514b2148c1e3826903922bc400f80f6808300440058a5700060024526813f136a242c316801b15e60a7c02089f516ae1c8402d8a1510ae1a5c4da890b11d22f5c5dc80630ce20f943f487e510d622542f482ce80b7292c01a805a8083006c02f80110012242c5268003136a2bcc201800b14ae0a7c50a86970a3e04fc52c8041078e09a4626850d07422ec40e782891b120bcc53187a507662ee456d80e080bf293452b80030022002413e89f3136a242c00d86970682198c4cc81510ade0b4c407880d09ee2184390829b168629442a280d908960f043078a59003a1f7404a86f10b66350c340400994a2006c52d80110012295c02f83e70502002c619809109fa058202fca511cd2296c03285f51caa) (ReplayFast.packedGroup 6 0x6431e401794a6151c00b40198006294c3cb800714aa295c14f8a59078e1c6c6a98b511712083c1978235016a292c07480910a4616442e7864b0662037c5964013949a000c5298a550f2e23f452c83c714ae0a7c003801314ba292c43b88f90d2612c459680cd055a072459189210e8a182462e4017914205c40c986111a5100560018a53009202bc6b4401394b2295438d82c710ae09a425881a712ce0502003ca5514b20f1c52b800714ba296c2068535098e295414f8a5904d20be4156855c801b0a041f3835b1ad5001e5268a5514b2295c0018a530e3635c435587971aa60ac411a8be30011000e52880070006005c2b88a5d0ae600344588a4c801b003400380170ae22974001890b136a004c6af81771499004e0038a5714aa0a741de80170ae22974001890b136a15ac2af857314b209a4526802d0d2e18b46ae81770d62147c02c80e508720b845cf88c3101a0db45ed83df0a8a178c30280f501be038c60c822503b6093404a80a0801b001c1d38016800729345288025003a001c00b85710ae6000c52b8a5b050214fc0068417002a001c00b857114ba15cc0018a5714b60a04012853f001a246420b801313ea00744cf81f107b615ac2af80bd0032103c044839b07760dbc035806712820e1458185dd01da202c247821b13b6119a00ac02f000e005c2b9857114ba000c52b8013133e1a5c52d82810a7e018401281f100ea13e400a8a74805f015c034817c801b1a5c52e800d0f8e06542d14013933e296c4ee880703761c4c26b8417002500960018007002e15cc4cf8a5714b20ee41828a3d100e06ec38984d7082e004c528401d800e295c1ed8a5b0502000c00b857114ba157c2b980bd003a210c2d08a51001a14fc20b8b5b004a005c00385710ae6000c00e8a5d1086168434b899f0cfa0482012ca4b1b1201a455d8035046202442ae826f0232045c60e87bb07d62c3a011ccc30922321c660401d802e001c2b98003133e295c52c83b9060a28f440381bb0e26135c20b8a5100270f6c52d82810a7e313c1e98a250ab900361748174800729540038a5b0006294429f8a5700e20f6c140829d149a1a5c01780170ae229742b983a71096308420785a1012a00745cf8029082e304405d8ca08007001c52a83bd14b602f45288a57053a14fc34d801314aa001c52d802f14ae1a6c00b857114a214fc14e8a5d1086168452686970ae602f40018231012230740068a2304ae0fac63d8be9050a02045cf80cb0052114c455401394962aec6c48035046202445118c1d18f6095c29c8a4101ae25ba006ca5104620f6c52a829d077a02f4019804915ee080404382eb18f6032a001c007002e15cc52a8a4d00061a5c017857114a2295c06080231b8a35dc52e84db18e2317c19487ef083e0414421801319d233cc2b387b117da094c03d8375197a2f746c5885d001a20b40128cd3110a2eac652820480470a741de8a5b13ba008c29c812e80430924010402f94ae2964003801714aa29341828269077a00fc34b8a5b0ae60a74578825104c6032c0118a50804b297439e80a68047296c1408c4f0a7e2d6c0308c5707fd00863d3800b0185007e43b8658802f294402f8a510006293400b8697000e007c4da850515fa1cc411a804f03ad007e5288a4d002e1bb434b8007017a296c00f81ab0a6a00844cf8129144e014c4e28787007608cc52b83fb0b1600044038519130e135c2338157076a03aa010c01f000e29545668a56803f293452880170dda0a2c0cd80070042007c53a80530b56008c52b8065002b294400380151096129c012872105fd009652d8a570502001c1ed899f14a214fc4fa8697100e009451f898700e2177400e84d71606025401e81548047000452b401f8042296c0018a4d18be0ca46b28c71020a32f452880170cbe0a2c34b87ef000e02f452a8d77077a136c0178a5700ca1edc14e8d1d1b8a212c0318e550246008c25c8059019628246c4801319d233cc2b3803704622fb46c58253186a21741038cc106ea20b43d3801f19a622145d58bdd0e9d00de5288089000e29541de89f5017a30741f58273006e04e44df879f0a962fec3048a3e805f29440008a56804b295c4cf8697000e201c2538025130e105c0348d8909ae32dc1374025908627d440388d511d2233c2d08607152628fc17f88510faa1cd40b9888110f5008e52a8007053a0ef4526828b0d2e02f405f83c300761e7c181896e804329440038a5900ca295a00bc02514ae29340038a5100422b3452a813f002d00860108025149a04fc52e4021800e295c528806514b229744fa8dc5004a11940018a4d18be0ca46b28c71020a32f44da86970fde02f452a8d77077a0a7426d884b1a3a05ec11d8d2f1abe10444c1802108be0c644d28ddb02a233a45db87fb00460444267865d005e395467988f5132a01640b28bed0352329406081670ace01ec3278199198e12247338d3b1402314c3d384911bc6334c631804b146a12844418bdd06c9009652d8a57149a001c528853f0082267c02f802500ca29644fa807f10960c6c03c407f94ae296c528804100be001c032802500ea01c203cca950ca21f6c380407594b227d4526899f109613e446a85a109fe1c040008241094e177417f4065802a071a02fc017000d00960208a5114ae001c00a81c70049010652d8a510a7e)) (q (ReplayFast.packedGroup 6 0x2562009c40314aa12c41558012806706740cb8a4b02262f8c08482350431004e36e80970a91003e5c9831b1c09001e52880070006294c00984370026003c52b85370006294c106839f1496024435580330006294c009800f021e2932019c483046a0054691804f0066293201ec483002a00de686803c8067294c3558483046a26d43cb82d117a6009438c8c0d08ae2e7c5a386e50d6e0bf2007c013000e000c5298437149a003c0018a53073e292c52b8b3105062954258829f00b2100c29b8013136a1aac0038797002e0b4400d8027006e34342b08555007a0d64241804d0a2a2d74696822b04da2fc2012c79705a200fa007c00314a60834638839f000e2954009817b1496295c012800f1b8a293462f8135008a126452a87b71aee000c529812d19ce0834638839f17de12042808cf30ace1ec403e8a4b152e00d45ee896b040604f41bb80171caa047417a882d0f4e38145c98cbd0fde12c414f8059146e32946c58bab110a2dc426c84a503c612bc19a8032808b000c529801302f62934168839f1496295c0038403146e00da020cde316e212942578883110e00ce1eb841d080210f2013c027006500fe43a8c9d12b100f652583e7012208d40b181031a4601740518352807700543c740378a6e000c52986931382141c6aa8595035e06c43eb8015143d00be5f78c7119ce094c01740139aee000c5298a55025a339c52d820d18e200dc1cf8bef099a01f400981cb19e6159c652800714ae292c619883f19ca17d412c8a5d0f621edc734800f1b8a293462f87ef191a08b403d837500760a74150802f12b204d466081e1061e20b429181811ca900ee0018a53041a00dc0078dc514ae001c52d839f149630cc3d880131aee29540968ce718e22fbc266807d039633cc2b38c5f191a329452687ef045a01ec01d87190e2e2e7c0188e55107e33941ba8cbd0bea2a5c3db8e691b162174660882d0f4e251c1d4843d08260f8c6318cd317ba031a01dc00314a629343cb8a5d19fa08341cf86ab1aee2954638800b0b2a2f4c09a8e55046a047417a834501f60ef406588c3008a027a014c23517c5004e0038a5714b6000c01b839f149630cc41f87b1001e37140018a53041a31c41cf8bdd12d6296c29f8bef099a01f45258a970d5639a452a812d1aee339c5268c5f026a1fbc00981cb0032354c5a88203023a0bd465e8e5519e62e6411a83fb0bea159c03d8345018e0dd44168cd30f4e318c23f83e3071a10f41db8e7f146a2dc470288c3005100de0008a56806b339c26681cb19e601ec1018bdd0ccd00be09a811c804b15b4281400f801e000c529802f136a009452e86ab149a1e5c08782d1178e2f4c38c8b9f1a2e316a017c02514b600bc3048d1a8063294c3558b15149a26643e288450c261b34241402f94ae000c5298a5b004a35040018a53073e292c3558a5514ba2b4c43b878f005b08d40488015006100960018a53000e00946a0801a804b001c4fa800314a61c6c1cf8a4b14ae296c6198025001e295c00e8a4c804b23c400c8a4c803b296c0018a5314aa0f1c1348d5316a2006400982350c220d1467e83fb0a3600ac0ef400f8006003c1cf8a4a801f000c5298007004a29343cb801b14ba21dc52a8a57053e0a8c0018a53000e009452687970036297443b869314aa295c14f802f0c12003c2418035003a00b40018025002e2932016c02d09620fdc28d8289189a1b741ac83fd0a8a1b34362883b14c5007652e80910a6e00743b440358006294c0178609149a295c00380250f2e006c52e853503c20ccc041400f8006294c0038025149a1e5c00d802f0c12003c52e853114ae21dc52a829f078e00d40018017004900d60168269151618f41a282ed0aaa08ac259402f8006294c5268a57000e00943cb801b14ba21dc52a829f0b2a1fd411a8345002e00b652a83c709620722012c00314a629343498797005e001c52b8a5b0006294c52687970d26009452e840d0a6a295412e829f078e05b40168a5b004a297452b8007149a21dc52a840d098e09741e380b5006a15842aa80370c12003c0f08339066e07f45958b8d07a6095a01bc00314a6295452d84c7053e0f1c2ca8235068a027a01ac0250c7900b62418bc7046a0784586833718d62bc41378085005a2f8a017ca4b0f6618342bc402d84aa02b2012c00314a6295c52a8a4d16a2354c11a83450011007619983588037294c38d820f09c10066529851716a1002e52987970d5616541978bd30c221f1436d8ce1029e1b5c4b6400780162974003800314a61aac52b8a5514b20f1c5268797003226d400b810f05a22f4c134851b021a0ab438c80b908ae2e7c25c8d170fb10066001839f149629640058a5d10ee295c52a83c714b62b4c1568cfd1a3614e40d789590b722bda009ca530e361aac6a98b510b4a061c36b865b19c1002e0018a53041a31c4003839f17ba25ac38d8bef099a01f45258a5514ae1edc6e38a59025a35dc6738a4d026a2d440e58203092204740878cf300f604f41248a5b0ace30cc2218bab00161cf400980070006294c38d8a4d065e2d4430882ff021e296c52b8d53046a0d1452a8a5904d20e7c52583c70a6a146c1fd802b003633f40ef4013875a0352003c01314ae2964526801914ba14dc1aa8a5511f2000c52987970d26001c00e8acf002e034200eca59149a) (ReplayFast.packedGroup 6 0x2934094813518ce14041018a5b1cd233f467986410bea344c22e830f1caa0e1c0c7880900150096006802514b2000c529800f073e292c00386ab074e0e8c1d783ab003a295c00484830043316c10b801512b100260018a53001e0e7c0348a4b000e201c35586110c26082c52d8535001201245268109022607ca006c02514b2000c529800f073e292c00388070d5613a427e8b6710ae13ec27a8a5716b600840018a53000e003c1cf8b6714b62964525802509ea13ec52b8b5b016a0032010c48317a20f9c11a80208033294c40380191459009652c800314a6003c1cf8a4b000e146c00e802b0006294c003800f003a296428d802506121422015c5370612211c5b38a5b013a295a012c00314a6003c1cf800714b2146c52588070d562d9c42b8a5719fa00940018a53001e001c5b38a5b0a6a296452b8cfd073e292c05a800c804b120c5e883e7046a0c24010c9ad00861d9a006c0910019007e0018a53000e003c00e81370622000c529800f073e292c0038b6714b614d41fd88ff035e007c52b401d882e088a007c00314a61aac00780070006294c2418a5700022d745a78a4c80371bec13c401399ce314c65e8c7e801f001c0018013001d005e6c582668027294c526879715ea201c4cf8b4f16ba24342f88d28801f000452b40099a362ca44ac40078006294c52a80070d56295c0048013001e2942009ca5d0e360eec4858b6319b229642918a51078e09a4526879705a212b42ca801300de292c11a8143020e0244325829f01be1ac2009ca53101e20346708d18801f002452a8a570f6e000c529820d0d56001c0968d7718e2339c5268c5f0fde1e5c194841f0d6a003c6ed830906460c8418d8a591b8a0e7c00d81cb002e00bc5258bef19e639546608a97006a159c00e8007001e0c246e28d770006294c52a812d19ce08346388c5f065229343f7841f0d6a0c6c0e58cf30ace376c52b87b714b2213c1cf8a4b152e2fbc01a83810012005c72a802f198206943d38e0517261aac190879700760f9c65e8bdd00362b0c19182d1053e009c20184b104ae01640108a570006294c106839f14960f9c54b8cbd17de35dc6388ce7046a040c3b3814b008628c40f180128043120c05a8b5d0fae33841ad87e503c600844da8def1be228c445a847b03ee12740278346804301046528364803b043c17d8483005a399a009cbc10081003e526800314a60834004800f090e39546bb8a55025a339c6388c5f06521fbc20f810519e6159c3cb820f05a226d452b87b70d56001c43c839f021e130c5258bef09061fd412987a30e32015c09e898d173e0acc4ca899d0412004c18d80068027093c45483091b8a33041918321005a399c1ce400f9aee000c5298a55025a339c1068c7118be0ca452687ef083e041467985670f2e00240038013109e1ec4007831b000d003e70281e9005e047c00b8135027a39541b4837316ea14dc0018a530012295400b8a570f2e001c42781e91496009c0128e050962100c14f820f05a21edc0078a550962100c14f83c704d22a2c196832b189a143431f82ed01560f2c2aa856102be12ca007cdc51982069400780210006294c1068009004a292c11d8007109e1e5c10782d1136a295c3558289010a044c00e8719173e00ac05a8d6d09060fc411a804f03aa3034372854d0ebe016c531402b8006294c106800905a21aac52b8a4b010a0a2400b8e550f6226d4003813317562bf42418041008e1f5c5b487d3006609c2010c0210e322e7c015804704da1dac29c8beb014a139c28a8519150a0644121823e8057001c427800314a6295c35588c70792089c2a6814b0b6100860018a530f2e001c42781e91496002400b82d114ae29542ca8bd3008e09b43b58539014a040a00eca530f2e1654158813280272954258840314ae0a7c526800314a61e5c00489b50d56001c52c83c7158209a447c83f701b60aac5d88b23004a15241cf8017107a2e044b98a4b0856004c28686f101260a2403b83b30676151443940098006294c106839f17de01f45258a97003a001c52e83bb08f2395452a8a570f6e04b46bb8c7119ce29440828021149a000c529801d14ba1c6c52b86ab14aa1e5c00c82b11a5e00a40048a58804333cc2b38cbd14ba0e7c5298d7719ce293409a82af0032047409e8d2f056629646e38bab08860bd4010401d94a2000c529820d18e2014c1cf8bef099a01f47028e6914b6295452b87b7000e04b46bb8ce70396094c679813d0ace00c472a85f500a2015c159801d07162dd44a3805d14b600c41fd8a5719fa000c5298a4d0f2e0e7c52580070d56295438d84ef0b8e006415d806f0c2200a401585a9008635a202ec3a9087a104c1f18c631726069466083091b8900760018a53041a31c46bb8053073e339c5f78a4d04a6015c0288a5b006217d472a8a55025a133403e81cb19e6159c09e8e051cd2295c3db8a591b8e00741f64057826a0472028c00114ad004e52a84b1053e0fec29a83c7062a2b045458013189a01444ac816708da0f2c5754031949a000c529803114ae000c1cf80071496296c20684c700ad00c600587170e322e7c018405786460c840a440538636001a022c535015a06bc022404d8f3e12f2022c003016a02b42ea84828053000c6a984ad005100fe5298a5d0e360cbc0b5861116a100ee00186090076))) (q (q (ReplayFast.packedGroup 5 0x3c52988c1149a0cbc308814d003e12c400880a912ce0082008c00f14a600945aa800d14ba00745278007118229341978611029a00143498a51016a09bc0148a56800b12c40078a53149a1a4c5278797000a1d642378665097607bc00840259182293c0068a4d001e0cbc5298611029a12c452e8d53046a1a4c3cb80070c1a00740098a510a8a22ec52c89f516c601540108025000a1d6453181fa804b292c1de80b50aea03bc01c826f010a042a010cb5b14ad007e3068a4b000e29741de88c1117602d4136826904ca0afc3648a5906a22d8c07783570ae9007600688c1082e1e2c00e80f3149d007652e83bd080a101c527800f13ea18145298a5900e6183412b8a4b004e295a006c00d14a618341538a4a8037292c2d7804d1745005608a82b88027230400986110c2600540048a4e802b2e2c52e401394a6003e5278003149100365248003149d002e5248003041a294a004ca51000e000c529800f0d560e7c525800b001214dc0488a5707ce003452b80090a6e000c529800f073e292c355800717aa0c6c140827514b631545ae803c801b003462a8b5d19ea120c43c80150e1a00da006c00314a6003c1cf8a4b0012295c1f389430122002c00386ab14b602740468c33008a3164016887906b629344038a530d56120c309853703e616541c88c41101100260018a53001e002c003801f041a0e7c5ee829719ce31c45f784cd12d601f400488d5107e349c47383b111c6006c1b88cf31532003452b8cf50c22184c11c8d8b003a371472a87b114962a5c010800314a6001c41f8cf5041a0e7c5ee829719ce31c45f784cd12d601f446a8d2711ce0ec4471801b06e233cc54c86110c2608e40c687231b1637143d8820304ce03ec0118ca5002500866308aef04ce03ec0118ca51489007e003800f003e04c4526401f8006294c007839f14ae01a400480070016296c29a883f11aa201c3558a4d0252267c0f9815b04960a2456e89ce803b003c001800700322932004c00314a6001c007801d001620fc1cf8a4b0d56295c0048b6718aa2d7467a80210905002652b8003000e002c41f839f1496296c67e802b14ae296c29a801f07562934188800314a6003c1cf806914960f84059851b000e007440386ab003207cc2dd8009004900ae67a8d27016a0fa41ad85350612165c041402583f22f8a006c00314a6001c00788070d561cec58a8997070e24143eb855a8017000c529800f073e292c355800714b2002c184801d14ae30cc52d8b6718aa2d7462d8483002a3432005cdc70006294c106800f073e2fbc03e800718e200340128bdd12d60a5c52b8a53073e2fbc24086ab19ce) (ReplayFast.packedGroup 4 0x24012402180120082008c00900210076004801c806f0024025403580120db2019c00901a500c600485a68037002400d40278012009a00ac0090029004e0048012805f00246c2402d85ba00260048a4e805706941248a588033293452780070006002400c8a5c804b29340128a4e803b09d400e81a3184d0036006800918d100a60048484804f000c5a88a5c8047008c52b402580060aec52e400d801a2922010c4db14b9000e0018a48803f329435d4007800e292200ec21114b9006e59b8a5c802b18b452e401392262972008c91514b900260048a48801f00545254005800a003c0068a4e801f003c529400d80120b72002ca4d000a2954527800914ba00444608a4f0012003c529860d001a294452580131182293c0048a4d001e294c3068a5d1aa600341dc823514a2292c34980b5007e0f740488bcd0036042c4d5806c8027027452b4011827e296a006c00f149e294c5288a5916c6000452b4005801a001452d8a5d00262c6c00e8a51149a12c44608cd90a46297405a8a4f001e13840798a530ec218346a982351799001600e8013001a29745288545118222ec5268a4f001e001c1978a530c1a18440a687970962007c002801106a2113c238802100ee09bc0348a56804329644fa81271601004601280130a8a0034528801d149e)) (q (ReplayFast.packedGroup 3 0xb401280311492293c010800319ce329400f800b08a2072c67989d118fe1c3c32080250202004c0198e5514a2295c0038221002229641c18dc71bb613cc04e8d3b1cce2dd451a8009016a184c308800f005e00d400b802b172630c435589b5006e39ec50e892f033d00566408a4a802700240128a4f003600545264011949e0044009801b002a2932009c0271499004652780131492293c528802d002200a4652800b08a2295c52c8cbd13a2001c110800319ce371c05a860d06b6292c0808c7f003a1c3c0f18c531b16008a009c02714990046527801100261f5c0138a4c804b295c00c800114a1002e0058a4e8013) (ReplayFast.packedGroup 1 0x40018a4e8003294c52780050032295c006800114a100165278007149200647028005004e2932003ccbd149e00b40018015149e00b40018c81149e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000004080001000000000000020008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000004080001000000000000020008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000004080001000000000000020008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 101, 156, 175, 182, 206, 219, 235, 250] 0x400080008004000004080001000000000000020008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
