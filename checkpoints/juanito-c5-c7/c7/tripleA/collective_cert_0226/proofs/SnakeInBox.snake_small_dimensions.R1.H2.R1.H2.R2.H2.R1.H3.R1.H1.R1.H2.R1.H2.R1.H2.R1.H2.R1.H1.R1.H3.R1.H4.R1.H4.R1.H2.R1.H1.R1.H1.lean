import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0xf21dc3a869) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb45612c0)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x10f617268)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15e23c1780f)) (.fork (leaf 0x13222442809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf95eb3d4)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xcd593242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12964b276)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x4e01c)) (.fork (leaf 0xfe1dc3785f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbfd7823a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11be3026e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19a31446885)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x105603262)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd85a9248)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x1346614c0)) (leaf 0x1f23dc748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x2023fc7e8f9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1298a2)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x11c808)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x114e22442)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xa213424845)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfe5f525e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x123816)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x1e23b4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x14624c42883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf45e13c0)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6585308)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12363f272)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023f4788ed)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10ae0e264)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13ee764ea)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe5dc4386)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb7567236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x112e1e26a)) (leaf 0x1c237c6e861)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x620b414825)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfbdf03de)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd0d9a244)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x12c651278)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x6604c)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf15db3b4)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc2d7e23c)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11f637270)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f23dc5c8b7)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x108e0a264)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x13866927e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12a8a4)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbcd722e2)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11862926c)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ae34c2b853)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x101dfc260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd55a3344)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13165b27a)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11e21c07807)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf75e725a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc9d8c240)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x126645274)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xb1d5c2b6)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x10ce12422)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdf5b724c)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1438d6)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1f21e43a869) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x128820)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb65652c8)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x11161b268)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x13225c0c817)) (.fork (leaf 0x15a27446885) (leaf 0x158880))) (.fork (.fork (leaf 0xe218428811) (leaf 0xfadee3da)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xcf597242)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12a64d498)) (leaf 0x3d83c0768ea1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x60040)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf05d93b0)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e80c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x11de34270)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1822f45089d)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x106e06262)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd95ab248)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x13f8ce)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 34 7 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023fc7c8e1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xea5cd252)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbbd70238)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11662526c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19a32c2684b)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1005f925e)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd45a1340)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13065927a)) (leaf 0x1e234458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x5209404805)) (.fork (leaf 0x3105209411822042804) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc8589310)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x124e42274)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x119882)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10be10266)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12681c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x141e7c284)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1478de))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe75c738c)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xb8d6a2d2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x113e2043e)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xe21b41882d)) (.fork (leaf 0x1a625449883) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfcdf23e2)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12d653278)) (leaf 0x1e23bc768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7f07e)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xf35df258)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc458123c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023fc608bf)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c264)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdb5af35c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13ae6e280)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 12 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023e4788c1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xea19431845) (leaf 0x119e2c26e)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce38c33863)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e00260)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd65a5348)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13365f27c)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11e22c0780b)) (.fork (leaf 0x18e23c43883) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xcbd90240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x128649276)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11a804)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x10de14426)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12781e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x144858)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1f21e43b859) (leaf 0x1458da))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe3dc024e)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xb55632c4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x110619268)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1a624c29813)) (.fork (leaf 0x19623c45883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe218428849) (leaf 0xfa5ed25c)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xce595242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1fa3b46686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xefdd8256)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x138840)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23645c899)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x105e04262)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd8daa248)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x134e624c2)) (leaf 0x1f23dc6c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x2023fc7e8c1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xe95cb252)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xbad6e238)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x115623444)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xc216428849)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xff5f725e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd3da0246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12fe5827a)) (leaf 0x1e23b458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x14621441803) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf4de23c2)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13a8c4)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x2023fc7c8f7)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x133836)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x142854)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 10 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe6dc6250)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xb8569236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11361f43c)) (leaf 0x1c23746c861)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1a625c4a893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfc5f13e0)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd1d9c244)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12ce52278)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xf3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf25dd3b8)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc3d8023c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x139842)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3ec5e8bb)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10960b264)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdadae24a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1408d0)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 18 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023f4788c1)) (.fork (leaf 0xfa1d43685d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xecdd2254)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbdd742e6)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13783e)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23643c859)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe260)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd5da4346)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13e84c)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1322240c809)) (.fork (leaf 0x12e23c44887) (leaf 0x154878))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcad8e240)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13b846)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb2d5e2ba)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x10d613424)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe05b924c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x145e84286)) (leaf 0x1fa3ec6e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1f21e434859) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe55c3250)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc217428821) (leaf 0x13583a)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x14226410819)) (.fork (leaf 0x13a2344280d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x122894)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c8c8)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0xc3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf0dda3b2)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc1d7c23c)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11e635270)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fa3b45e8ad)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1328b4)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13766727e)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023fc788c1)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xeb5cf252)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbc571238)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11762726c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe21b42884d)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2342)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x130e5a27a)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x5a09406805)) (.fork (leaf 0x3105209411021441004) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12d8aa)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x120890)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x125643274)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xb0d5a2b2)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10c611420)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdedb624c)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x142e7e284)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0xfe1f43d83b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe7dc838e)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xb9d6c2d6)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xfe1dc1f837)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f8ae)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd2d9e244)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12de54278)) (leaf 0x1e23bc748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x670ae13c24045086)) (.fork (leaf 0x12621c42883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf3de03be)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc4d82302)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12263d272)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23a46c8c9)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10a60d264)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdbdb035e)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 19 3 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023c4708c1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x109145) (leaf 0xee5d5254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbed7623a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19231444885)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1318b2)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd75a7248)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x133e604be)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12223c0880f)) (.fork (leaf 0x19224444885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb3d60234)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x10e615428)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148e8a288)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1f21e43b869) (leaf 0x14585a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe35bf24e)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb4d622c2)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x10fe18268)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e23c2780f)) (.fork (leaf 0x19222442809) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcdd94242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12964b494)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x54028)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12b8a6)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xc057923a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11c63126e)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3344e88d)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x105603404)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd85a9350)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x134e6227c)) (leaf 0x1f23dc6c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 11 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023fc7e8f1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xe8dca252)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11c888)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11562326a)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x19231c24847)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xfedf625e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13d8ca)) (leaf 0x1e23b468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x12621441803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf4de2258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc6d8630a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x13a844)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc788ef)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10ae0e41a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdcdb2362)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x108175) (leaf 0x13f6774ec)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe65c5250)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xb7d68236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11361f26a)) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe21a418829)) (.fork (leaf 0x14224447889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfc5f125c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd159b244)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12c6514a0)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x73)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf1ddc3b6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xc357f2fc)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11fe38270)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x2023e4608b9)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x108e0a412)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12589a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x140850)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xec5d1254)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x118e2a26c)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b634c2d853)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1025fd260)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd5da4246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13165b4b4)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb21240c809)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf75e73cc)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xca58d240)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x126e46274)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb255d2b8)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x10d613266)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdfdb824c)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x145683286)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 17 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 20 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1f21e43a859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1288a0)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6d662ca)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x111e1c268)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc216410819)) (.fork (leaf 0x19a27446885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xfb5ef25c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x122814)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13c848)) (leaf 0x10f1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x43)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf0dda256)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11e88c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11de34466)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1fa3745e89d)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x107607262)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd95ab354)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x136e6627e)) (leaf 0x1f23645c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 11 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xeadce252)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbbd702de)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x116e2626c)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc21742884d)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x130830)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd4da2246)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1306594b0)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11221404805)) (.fork (leaf 0x3105209411821441004) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12d82a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x120810)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x124e42482)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb0559232)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10c611266)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde5b524c)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14267d284)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 13 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0xfe1f43d85b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xe7dc8250)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xb956b2d4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11462126a)) (leaf 0x1c237450861)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a62cc4a893) (leaf 0x63e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12f82e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd259d338)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d6534a4)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2702e03c04005006)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf3de0258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc4581300)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xd219424829) (leaf 0x121e3c272)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a2334648c5)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x109e0c416)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdbdb024a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1fa1f43685d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x107145) (leaf 0xeddd4254)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbe57523a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a62d26e)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d638c35863)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xc216424819) (leaf 0x131832)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x124898)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x133e6027c)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xda1341680d)) (.fork (leaf 0x19222443885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf85e93d0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x128649490)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11a884)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x10e615266)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12789e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1448d8)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0xf21d434859) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x110e1a268)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1322540c815)) (.fork (leaf 0x19626c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfadee25c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xced96242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129e4c496)) (leaf 0x1fa3b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x5d03a)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf05d9256)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc157b2f4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11d633270)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17a2ec4e89b)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x106605262)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd8daa352)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13f84e)) (leaf 0x1f23dc5c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x2023fc7c8f1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe9dcc252)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbb56f238)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13683c)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe21a428849)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xae14c23817) (leaf 0xffdf825e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12fe584ae)) (leaf 0x1e23a4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x10a20c02803)) (.fork (leaf 0x14624c41803) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf55e3258)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xc7d8830e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x124641274)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x119802)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1338b6)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1428d4)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14785e))) (.fork (.fork (leaf 0x10613f) (leaf 0xe75c7250)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb85692d0)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x113e2026a)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1a626c4a893) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfcdf225c)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xd1d9c336)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12ce524a2)) (leaf 0x1e23bc768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7c078)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x12c8a8)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc3d802fe)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x120e3a272)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3ec5f8bb)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10960b414)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdb5af24a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13a66d280)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f4708c1)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x14b866))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xecdd23a2)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x11d80a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1378be)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca38c32863)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xb215424819) (leaf 0x1035ff260)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd65a5246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13e8cc)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd212414809)) (.fork (leaf 0x18e23c44887) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf7de83ce)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcb58f240)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13b8c6)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb355f2bc)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x10de14266)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x146685286)) (leaf 0x1fa3b46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 20 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe5dc4250)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11b886)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x1358ba)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c628c31823)) (.fork (leaf 0x19a2b446885) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd0599244)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12be50278)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x64048)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf15db256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xc257d23c)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ee36270)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1822fc5c8b7)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108609264)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd9dac356)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x137e6827e)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023f47c8f1)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x14a864))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12a824)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbc5712e0)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x117e2826c)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1aa34c2a853)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1015fb260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd55a3246)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x130e5a4b2)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x9a11406805)) (.fork (leaf 0x3105208c11021441004) (leaf 0x153876))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf6de625a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc958b240)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x125e44274)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb155b2b4)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x10ce12266)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb636a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x143856)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 20 2 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18210418821) (leaf 0x129822)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d2d8)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x114e2226a)) (leaf 0x1c236450861)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfe1ec1f83b)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xea15429845) (leaf 0xfddf425e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12de544a6)) (leaf 0x1e23b4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x12622c42883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc5d84306)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x122e3e272)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3b46e8cd)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x10a60d418)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13e6754e8)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x42004)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x14c868))) (.fork (.fork (leaf 0x10c145) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xbf57723a)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x13a25446885)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x104e02262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd7da8248)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13466127c)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19226444885) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xf8dea3d2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xccd92242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x128e4a492)) (leaf 0x1fa3b47286d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xb4561234)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x134838)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe25bd24e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x108177) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2654048898a9c3737b47118e151c3232b470e8e131436389450e8a0513d227d44f08e1b12a2258c70f89731306265a712ca0b141222344dd4e1f9c2a38646568e13141627844f189d3138a26c470d895112c625cc4c18993131a13c44204e1b93a6282c4a584f31081388e6f68e23140d37b64fc8ded13f5388e71189e913ed329665289c89c433874710899a9c3b387470989849c3b387465689749c3b386470e89649c4738547114e199c2a38644a94e159c2a37a449f4e159c2a379c708892912562484491891311fe23e443588fa9c47388c70c8e1d1c42384c65689e7194a27244f289d312a625944ba8985133626d44ca8997131a260c4b9896312a2252c27b8840994b388470a8de91c3238746568e131aa6329470b8999125226cc49f89cb12a626bc4b2899512ea2612710ce211c26261a710ce21195a25da710ce1d1c42259a70ece191c3a255a70cce191bd2250270cce151c3224ba70acde71c2a24526f3c90d1bce243a70bce171375388e7118e13195a388470e8de91c3227344e789bb1aa626cc6528999130e25dc4b38957128224b470bc92110ea248a652c9bb1316221c4c64d539376268444489a29c47388c70e8e211c2632b46f48e15136e26e44d089a31aa625044ab896712ee261c4cc899b131626144ba896512a624fc65289151252024c4904ca5921a32944874d539c323854496892f124624546a9890e9c47388c7098cad1c4238746f48e191c2a38444ce899f1316261c4bb896712aa255c4a48941125a24bc4908917002223e447f4e1d9bd238744a14de9926e37a449c4e239c26388c4c44e1392f637cc4be4e23995a388c4bc4cad92d637ac4b64e239c42388c4b44e219c4238744ac895b1292250c49b8cad1271388e7118e2112b9388e7118e13128d388e7118e171269388e7118e1b123d388e7118e1f1215388e64c8c9711ed38867098e1d1289384e70b8e131265385e70d8e171239386e70f8e1b1211387e64b8c9511e938767098e191261384e70b8e131235385e70d8e17120d386e64a8c9311e538667098e151231384e70b8e131209385e6498c9111e138567098e111205384e6488c8f11dd38466478c8d11d9383e634885318cd380e7018b609c1b380c5af4e0b9c062d72704ce0316b5381e7018b589c0b2d5c701c84b16a9380600488bb001537fe00488b9001537f600488b7001537ee00288b3000d37e600288b1000d37de00288af000d37d6004888f001537ce0028885000d37c60008883000537be0008881000537b6000887f000537ae000887d000537a600088790005379e00088710005379642a884d10c9378e429884b10c53786426885510c1377e425885310bd37763b1800a9bb71d840054dd98ebe002a6ebc75d001537563ad800a9ba71d640054dd18eae002a6e7c755001537363a0800a9b971cfc0054dc98e7a002a6e3c73b0015371639c800a9b871cd40054dc18e66002a6dfc731001536f6397800a9b77002c39680089b73002c39580089b6f002c39480089b6b002c39380089b671bac0034db18dd2001a6d7c6e7000d36b637280069b571b8c0034da98dc2001a6d3c6df000d369636e80069b471afc0034da18d7a001a6cfc6bb000d367635c80069b371adc0034d998d6a001a6cbc6b3000d365635880069b271abc0034d918d56001a6c7c6a9000d363635380069b17001c35280049b13001c35180049b0f001c35080049b0b001c34f80049b07001c34e80049b031a140014d7f8d06000a6bec567000535ee294800a9af3149c0054d778a4a002a6bac523001535ce290800a9ae3147c0054d6f894a001a6b6c4a3000d35ae25080069ad3127c0034d67893a001a6b2c49b000d358e24c80069ac3125c0034d5f892a001a6aec4930005356e24380029ab312140014d5788f2000a6aac4770005354e23a80029aa30dec0044d4f86f200226a6c3770011352e1ba80089a930dcc0044d4786e200226a2c36f0011350e1b680089a830d1c0044d3f868a002269ec343001134ee1a080089a730cfc0044d37867a002269ac339001134ce19b80089a630cd40044d2f86660022696c331001134ae19780089a530024196800a9a4f0024195800a9a4b0024194800a9a470024193800a9a430024192800a9a3f0024191800a9a3b0b440024d1b859e001268cc2cd0009345e16580049a2b0b240024d13858e0012688c2c50009343e16180049a1b0aa40024d0b854e0012684c2a50009341e15180049a0b0a7c0024d03853a0012680c29b000933fe14c800499fb001414b800699f7001414a800699f30014149800699ef0014148800699eb0014147800699e70014146800699e309c40004cef84de0002676c26d000133ae135800099d305b40004ce782d60002672c1690001338e0b3800099c305940004cdf81ba002266ec0db0011336e06c800899b3035c0044cd781aa002266ac0d30011334e061800099a303040004ccf817e0002666c0bd0001332e05d8000999302e40004cc780ce0012662c0650009330e0318004998301840024cbf80be001265ec05d000932ee02c80009973015c0004cb780aa000265ac053000132ce0288000996300040278002995f00fc0004cad807a0002655c03b000132a601c8000994f00940004ca580460002651c0210001328600f8000993f00740004c9d8036) (q (ReplayFast.packedGroup 6 0x3b563c187f89da71bc437f8de09da3210c07281031c7d3b360bb88429d931bf43564eb390362162763c5431bc937263698eb49b971f4447287cc9d6b1b5c36d884f050a0c52681ccbd1c52340c18a4dab90b2205c6d5881c9d5f07cc0f681f51d5e3ad46fe8dcb1b921d1c3a6874b109e0a141e383c51a863b1a66ac843025a04bc66a8d5e9d8f210c01a8843025a04bc0718d5f9a7e378a6e4c0cd1b92210a758c48b0ce9372642c8821108a1ec43ec87d51b921b44758884f1abe0d9c01a853b0259372611085ed10b221143d888210faa1f6445a8dc90a7614e441f8ec71d663b242be802b0b4613440544ec790b21f74763881b0e1a0c5a764c02b025a0d9c4278d718d961b0c6f04dc9844217b442c88450f6220843ea87d91abe3722763c8590fba206c3868da506362014455877b10a137266e488b510b22084763831b050a35c2763cdfd115621443bd87370c7e0a144274dc9916a21644108317062a37246b8c84f0d961b0c6f087dd0e1a206a6e4cdfd06ce3b0439b865d1b913b063b7877f078937266fe87371b8a2144326864f107e00bc1214dc585be0b743fc4dcb82f6210a758c6c11d6138a618b83151a12343c6ef4ecb82f6210a6e7c84306ce3ae26afc8450afa357c2d14eb9806a04b275aceaf03ea07b40f981ef1d6a3ae46e788429d770d7475d4eb190b220843648eb09d6f0a141e2831508761fe4762c785072a21426e7c35f1b9e216476287dd1d6e37944228ecb0afa38a442c8821108a1ec46f08dcb0fb237146e48ec1102d372e42c88451b2e364c2d08dcb102d38a66e788591d8a1f7475b8de5104221143d88e290b4215046e4812f0fb21b2c7474e29908a216476287dd1b9e3adc6f28ecb0afe15f46ff87e10fbe20843d8859b1c521f643a2884f006a03ac0964e4f9a8e35341e64e2990b221143d888b51d661b24365884f019a00d405480a7197a38a40478089034e06ac09b84171c9e0ffc007811b023233640f08d151a360c6a765c859104221143d885a50b46372c2a08dc9102e04cc3ec8d9d01e2357c6f08ecb1b22166275bc859104221143d88df50af63adc2d285a31ae2357c7638133025e21a4077883f1d9616642618de11b3a365c6d08035006e205c3ec884f194a1d3c1e683c71d920a2c42886410ccd3b1e1b483670fb2213c6cb86cb1bc13b166e78859104221143d8881b103a3b144288ec71bca15ec75b85a50b4635c46ce8d5f1d9a0da420683670fb2213c36586d11bc21c340668ecf863622ac18b4ecd826604bc434883f1d96166425d88409d9717dc4204ec9915a0e2c65283c69d8f1e3c3ca835f1d7f0f3445683c69d8b208442287b11d8a16942bd8de50f1e1e541af83cd0f0a0e4475f4ec5908a1ec46e58de51d6e0d7c07581329abf357c2cc85f710813b0e6af8de09b9f216441088450f621f6c40e878d1b9e1e4c1af83cd078e22b442883911d7d3b0642285a50b4215f46ce8de09d7f200c38188409d7305ec4214eb590b2208442287b10fa61f5475a8eb902f6210a75cc859104221143d8881d1d72210a75ec7071bc13ae646e884f006a3ae275dc285078d3ae646e884f06d6371442287b1025e3adc6f2878d0f260a141e34eb7908a15ec29e85a49d6b21143d888210fa61f5446e884f0fba3acc160884306d600d40668843014e05ec42181a702593ace42286cf0d8e37842be84c50b453ac66f087070fba206a757c5b50b5621240f688449d5b07b41048e449d570e44754c17507893a9e424817b019a0882752c471107d3a8e3dd87b3108a0fdc42c4ea18d1a214274fc35f10853a7616e88410922214274dc02b00de029a74cc3d510013a5e20f87ed10b13a560b08e93828205246f14e918daa1b4c36880a71d1f00d44274e8d88ae2162745c54b028a37946ff8de29d130acc1568dde9d0f115442c4e858c5e2122741cc8b193537c66f88bd09d0337c45e74e7f9be22f3273ecdf1179537be6f78aa89cf737bc5534e799bde2a9273bcdef154539d66f78aa09ce737bc54f4e239c4628fa70dce1b145539c670d8a289cdf386c5134e6d9c362892735ce1b144537b66f68a049cd337b45014e679bda2802732cded13fd398e6f689fc9c4338844fa4e1d9c3a277a70cce191359398670c89aa9c5b38b44c84e5f9c5a263a709ce1313013976709897e995b32b44b84e5b995a25ba70ace1512c1389e713894e9cb3389c4a64de99bd224f272bcde91275379e6f389129cab379c4884e119c222402729ce1111fd394664688ea9c9f214c1fd4e4d909608e2725c84b046d392642981989c8f0eec220831e9c8b18dc4244e43803220fa720c1d1108938fe09a88429c7b214c1f04e3b90ae16dc3e64e398f621f3a71bc85105aa09341344e358df617e43fc4e338bce1f7c3fe4e318eee1de40758e2f82e20562652c3a30756378a6f8cbc71be22f226f7ca9b1bde2a72710ce1d13c638846524e29811a023c4228ddf09a637dc6f04e1d9c3238747144e219c3a38844da4e199c5a38644c94e1d9c3238744cb4e2d93162634715c841097e01cc41f4e29936227144e38d531355386670c8e131305386670c8cad12e5386670a8e1912c538567138e1512a1389e4a4894b1c3f21042468049107d388e70d8e231459386e50f8df51441388e7118e211c3a286c5048e251c3627244d989b51342) (ReplayFast.packedGroup 6 0x269a6f3cde71c22394447488e71ca623e443388fa9bdb37b44f48e20a117210c555817f1559422684488472116212459b81f5166942268448859166e182459a508b966e3f7c59a5089966e3f8459a508797ca37dc5f350859082303c3828c0ca10730bc6fe8c30a10331048198c3ea0ff311c7008c48a0bf31e463d905f20fb1f9c423505f98f63ee463c505798de31c482b8fad9f5a216282bd05720be215a83dc183036141e66f18f1f069a0f1a83bcf1f1d193ffe1e28161079234bc0738ffea0eb346c6ef50739d461ec474350718226042c42d506f96c6190c5b2500d826a04b4807c3571fdd3776015812ca04f0204042885aa0db2104836827f10a20a2c8138dd51bba376c805900f0ffa387c41f900d09222102836c27f0e062142806d00d072203e40ad506b9fde3d82834c4fd09fe402a833c5a3108941961128848a0b3211c2fd9058a0c7214424586410cf541862bf81951089417e63783eb18e1417627984f52015416e6428c86a0b315e478e505798de3a8c6385055a092210a829c857057a10426d2cda51bc141460f38846a09f0884424504d820a040442d504b908603ac1ed90499fde04ca823c107022e378a7d1c2831f4541161cb8de2a08706b40da83dd030e377a820c175207f03ac0b0503d82f20e440b0502ba056216281dcdf31bc140e61e48d37078940de0b1887b02c140d603b82a09ff33fe40b0503386c20d9442b8753109d409e813861f01a205e4110503190a219e446d8676a05f0aec01a80a6a05b11a441f502b8f624082814c8591f5a4082813c8491192210276dc7511db6215a812cde91c4d408e42b82bd0829408640e88589d93192c764501f8306392a80ec0eb0365406e5b1865116c94066320883ea02f060c0da500fa01e402a80ac4c5099e3782809c4291bbd40460ad889902c5403e42888c10cfd40362a5814b108d402e33c8850a013206442c50078ea63aac42150058c6e23243184fdf9fca3f7a801c511108140061e483c51a923ffe69b8de29ffb0f543ff4ffb90a2099443782689ff321b40ae4ff78bfa1804423818310893fd617182eb1bbd3fce2a4854302e205827f8c06b0361331e42381e3198e079a7f7c10f0206378a7f6c8570b523ef44228feb87d210427f4c18303653f9e335866d10b93f9610485ff108d3f8e42485b30bd6144431a4fe18402084c4248fdf8c0621127eec8590b8615142dd881d0f5a37927edc84903f2088a7ecc857104e1ebc3eb4fd790ae20bc3eb4fd58ca619547bc4fd38d8a1b346f04fd1906a1ddc3fc4fcf804e01ec0554fcd85aa0b8c18f4fcb816a3c346ef4e4b81d606d2682c84f107e19246828e4b1c7a08ec1da83e2995721441308cab04d13f26084810d10b53f1e2eb8fc58bfa18d27e1c83f08e622f42354fc1805601a40554fad9f5a1efc4224fbf84c221427dec5b5057a215a7ddc50d10813ee63f0842b10b13ede3ed8fb58eca20027d9c51706353ec67d683e91f5f1f5442b4fad9d460fc442b4fab9b6637827d4c8451f4216140ca88469f4f215c36c8f8e9f4b1f3442b4fa38d2e21427d0c1cf10893e7e30085fd108a211c0ca81ce9f3b104442b4f9b83ca211a717c0ed1c5d3e662f7856f0c753e5e42c882b0f62180440e4f9590a2098c45582669f27210428488bf0a0d3e460ac816319b2351c6f14f8f90ae1d3c3e64f8d872605627c5c12d01de33527c4c52f0b0216627c3c8590fbe17f4412881c9f0b090c4274f8390821424461850c9f0307cc1154f7f8f1e1e346f24f7d839a2112719c38f072a38ca7bdc7930f2a37927bcc4dd09ca21727bbc1f304513dd6424883d1ee715bc3174f718ad215b442e4f6f907e122c32084689edb07cc1134f6b84fa0f127b4cea30f6218147aa4f6782f20e441e24f65840207cc78e8579108d3d8e3a98f61825e210a7afcf1f07993d76421812f1a5e3d6e1a68de29eb305e41c881589eaf1b64160884e9eab072c4224e3990ae20a471c4f53907e21bc00b883e9ea317d476ac7031da93d3e42086f90a2e140a7a1cf4317e53d067a08c3a9e9b3d0c5fa4f4b9e862fda7a4cf4118793d1e42086ed1e8b13a42834f4397de37e45f84f41986e37fc61c4f3f9e7e210a763c5451d8d3cfe71f889302613cf617182d706353ba67748c069e773ba46044f399dd2302a79bc30508920f2279acc1705ee3062799cc5707623162798c5fb0bfa17fc422885907d2072a797cecd1c7d3cb642b88330f993cae1e283c91a5a3c7a794c2db05413c9e4208f1b1bc213842824f25908605c471f4f2389c63c347698df91bbd3c866fe833a9e3f0e941ce8de29e3b173c4234f1b895a13046f04f1983a6211278bc3d503593c1e6fc8f069e2b21642288ee1074a378a789c3fd03353c463a98f0f8262210a786c4eb016e211a785c8490a2218ba784c5711c7d3c1e17582aa9e0b0f3c44983c89e0709fc18c4f019092145c41d862e9dff1e046f24efd848e213a77dc2b70562377a77cc5d91def17ec31b4ef58576213a779c2b5055e377a778c84910563bbe30086369ddb215c41987cc9c93211c42285891c913bae0a4838702b53ba66018dfb18093a2e2a48e8a9dcf07e41154ee5909203341104ee39a8635340b04d459a8a353c0b04ee188a2352422a4edf830606da76ec183108d3b6e1b488429db31f4c42b4ed78dee))) (q (q (ReplayFast.packedGroup 6 0x396c8804f3995da396e72d8acea10b2b4c72dce5b157d437672d8ac29bdf2a5c6f750db953237ba73dca951cf53d065498e7a9cf32a4473c4f49951e39e273bca8d1ced39d65458e76a103420473a508b950e39d272dce5b211542065448e5b9cb629ba86bca731cb7396c52c507f94ba396e72d8a44a1ab292472dce5b146539b672d8a369ce328547384e6f942639ba732ce651cd939ae5078e6c9cb7396c7354e659cb62842734c9f31cd1399e4f88e66a19f433c7324e6393da399272dce5b1cc5433e4f78e5b9cb6275270bce5b13b1386670c8e169cc3398470b4e5b937a396c4d250259cb626a26f3cde720493a0e6448e829cab239c72a4e0f91d2395282bd0571c1e433a86cd0d921a9420e841907ea1b3436486b5083a106420286cd0d91e91420e8418f40a1b330b486c50839856420a86fd0df21b5438687090dca10f421c84250dfa1be3ce2870d0e11e75421e8438ee8a1bf437c60050e1a1c22ffa843d08717f9437e86f8f4aa1c343847a65087a10e3d0a86fcbe321bd43865f090e0a10f2f7c8434e05968e3812873d0e721a143a687490e2a1d743ac87250fda1fa43e287fd0ff211143de87b8b1121f5440657491009bdf37bc8694e7b9cf643ca73cce7921e939de73b91069ceb39d4884508ba1162a147394e6b941a39aa731c9eb1cc5385670a8e2c9cb7396c72f4e159c2a384a72dce5b1cb9385670a8cac9cb7396c4af8e59124a395a72ace551ca223f27dccfb920f93f762a18fdca18714dc8614fed8b6a3fb27aecf5d1c7d44a61c79128a193432442150359bee40d28d4c4911081423e259908ea17712cc85d509d83e64272803c74f200d3f1e7e388489d9337dc7644fd18be23f427cfcfdf1f3d3dde7bb88489df33be44244f299bee3ca2721ce1f0095341669a8d04a00b40144244f539ea6390a770cee110b1469e6fd82d2a34b38041be51a383d2211a8d0cdf501bd467e0ef8846a33b114442c519b8ba6211a8ccc6351091465e31c8848a32b18cc42451938b96211a8c8c5cd108d463e122884ea31b103c42b518b902e21628c4c81510b1461e2848840a30b005441f51838266210a8c0c12d108545fe2d08844a2fb1f3c42b517b8fae215a8bcc5d1108d45de2d38844a2eb169442251738a0a21028b8c67d10a145be33b8850a2db37d4295516b9be6129a8b4c663109d459e2298858a2cb07844235163889e21628b0c45910b1457e33d8850a2bb19a4427515b9bfa1cda8acc46b107d37ae6f5805aa2af088c4245155845221228a9c41310ad372e6e58856a2a30884424514f844e21228a6c5071081452e2818840a293142c420514788e620fa8a2c46f107d450e1328850a28337dc150513f84d2214289ec013107d44ee333884ea273198442751378cca213a89ac65f109d44ce42086fb2263145c2844e8b82a23a2a897c179071a0562896c1890b122112895c0f902b134be0ae8159029205046978de2a2530b7421e5127909217ac28b8634a24b09fc1e2512390ae1d1c7d7512180fe01ac056511f8cea214288ec06f005a029a74bcfb91d2e211a88dc07d0116377a88ccdf70d59445e0f681f9222b211c3ef8858a147343c68b8ffa9f5b0fa485a4ea39d463eb26c6c5031f7636346d490a2a227041c421511190860d7c096510f906238d2886c2dd221709fc18a4de79bce249a845d08b155d44268458ab0a20f422c559510595fe2c0a881caff1609440657f8b00a1ff2c9c59550fd964e2cb287dcb27165142268448b3aa1f3422459e50f7a1122ce2843d08717d142168428c10a107420c6195081a102310a83fd07f189543d68458ab4a1e7422c55b50f195fe2c1a877caff161143b657f8b0aa1d72c9c59750e9964e2cc2873cb27166543968448b3ea1c742245a050e1a10e2faa86fd08717d943768428c12a1b7421460a50d9a10630d286bd0811889435683f8c4ca1a7422c55c50d1a1122d0a82fd05f18f9386e70d8a3ca19f31ac6365057a0ae31ca711ce2314a943362b785710789432e81082f7103d43261a7810f0265431e07180f51bc53a8e1f58ea310ad431642b86d30b621f4a861c6470ee61cda860c035006e197a85ec843012e42f285fc843015e42f60de8134a1630afc46e9033216142ee71584bb014e42e6015883ea16f21646c98d95103542d620a8856a16714e42978de4a163103c42b50af8f623eba856c5b50441423e71584b1211e06b2855ce1f214e3eec37990a2a1531bcc80a50a18e064282853ce1f0a05429603a8dde9a930a146a450a39ada37827c5c843025a03d466a4d498866210c0bd836307a2352401a8f8aa1431dd4402509f818a02b4667822aa13b07b40fa8859108a1ec440d509b819a0c5284cc4e91e39425e42c841d108d42566b28f1ca127359c6b48f1ca12313842748de0a11b062c846508f81f220fa846c0e703653886236883e9ca707ec30588449c23215c1b3840e9c4b0924127885a9bdb106c22a4de98a2e146c1104f678d2a1a4c7b34edb9db6210c0b8812c9c4f06b40d9806b1fee354e7fa88589c2f385c4e04e239c46386e70d8d531c3238b47098cad1c2a389c6f48de7124e24846f68a171412398404b89a09aa7354c70e8ded142e38944e04d539bda286473489e913e5385e70b8d531cc2270a70bce171bce249c6f48e271c2a32b47098e2d1aa6) (ReplayFast.packedGroup 6 0x3e6a93cc70324ef09fc42852758ed61df46f252738f5a45ea729ce5310b149862a09260a4e3009c0548ca31c7d3b6e075874f1d1e3b6a677c85104ea0f2c677913e9aef20fc3208d771edd49be5d182511741482e15b920aa4db12ac25e8de0a4d711847e152699a0e3e82933c8591e3a46446bc91c2a4cb305c60c82e705de377a931c035237e4602930c53d1bc9497e320911e9e271c0c4284e4999c6337c10a8e491e26085a717cf93229a20fc70f8e2ea4bb387c0ac525b9092033491b525990ae1b0c7ec525790b242dc7ec52558bce1f7c3ff52538d821b24848525187322142927c18903063c72712c0850102389488d524d870e378a925c6f30e02490a924c4bb107d48fe424884302e248fc8a85247a48620fa922c85910ae1ebc85b8ed8a48721046f0909109563eea920c6f710a148fe0668848a47b445c0f687ff0bce211a91dc85903e6211a91cce1f09163e344285237909205e48a85235874e0e7c6f15233815a21cc0575231a1223e4a917c06f01f206d290bd217036948b60488fa0a45742444238de10306138c7cd522989da138c6f052278052216a912c8470316488e0a09050a44309ec18e521f89be139c42e521d96c608bc5b2521b94da052c53552199c56452a90bc06f107d485642290151bc2161c8bb52138bfa3fdc42382091c813e5e78f8ca51f2d484607780e11fde46fc7b0520f82f608aa906c54b0a923792905c22d22814826258914a9d433a844274f9f90b23f848ce4fa99f523e7c903cfe110b14816427827d1f0941ae43480f720d5480e2b88f09201e4602900c845084a060c7f481b507b60f747f78f191c8232f46868ddea3ff087c74251fd9082176c8488fbaa3f712c441f51f986c60a14755500b89924054277900aa3ef248401b8922a3eb31646528c56a3e7290c0888a409d7b1c2475e51f19bea3dea8f7cd3d1bc547b604c8fa0a3d73e846a08f18a0533dfc8144d739aea35cc8bc4d779aee3a928f4cfef1ea9479e3d89066a3cb06d48c18cdb1abd395e70f8e56a3c7190489a51e18f7237828eec74523b9477e0c281b4a3bb1d2c6f251db830a06ca8ecc74b0c7e456a8dcd1b910ad475e343885ca3ab0d241a98de2a3a71d9c6f251d1982e46dc60c51cf98b23dec62b51cd9bca16042a19178a39703ac0ac4dc79f4a371c76c51c987b63fba8e1cde51efe470a8e3c6ef0f0620128e2c8570dae3e3a8e1c7ad204146de38791b6a383343478c51bf86b60d446f151bd98b21e4462b51bb908605d40b08e15230539761d98e4d1cba0eda838c31b114a0c62826d04d20e2378a8dcc7ad0e8a45f28dbc70d1bc146d60b8822aa36734646ef4e2d85e60be442d4e73970e2e0c7398e2ca0172144265901510ba36c46d48689201546c63a187ad1f5d46be1428363078938b65cc8b95175a2ea484490f917b62f6471690f3184e43628d6d0b3107d425e2fd8601212d433e8678842a35704e46f1507d8832108c728c8590bfa211a72bc55f02b1385666c8de3069a34fc1e650cf9fde460a732ceb31cdb3a8c85a507f9d9a210c797887723053a2667d8cf910ae3a241f790b4a1af3fd4744831aa103210c01a90dd86c646026accd571ab23dc26e9d1711ba6447a727ce4f0706058279ccb8f174d440e5b48b789c0b2da45bf50f7a1ee3812842d085220544065689100a117422c5604f4d94b629c2872ca5b14ed396e51a8a469cd728d45264e179c2e39aa731ce631cd5381e7038e5b21ca3d3479c9085a10a437484090d720fe435686a8e6d1c2e3992861c74921853ad63698eb49c2f385c8674de79bce3852730cde71cc138666f38e189c27379c7094e079bce381a72dcde71cb543966f390e49e9b379c7a64f399bce3ce2842cde7210943766f390dca103379c84050d79bce435a83fcde720fd43566f390d49cdb379c7364e659bce3992867cde7219d40966f390249c2f379c70b4e598fde1e2a656c219047d397617d823c9c3b0ed40264e199c323872709ce1913b539867308e12a04b40944eb4e159c2a275a709ce1513b9385e70a8e16a0bf417c640505798be415a72fcc5d20ad434e62f90d2a1c3317486950d9a1b2315286fd0df21c138b686f8c1e9be32ecc6f850fb976643ea739cbb121f544265c48b9ca1cf2e245cf4e039c062dca876d0ed21cd438e87690e29e973d2c871510795962b82734cacb15c537be5408deea1b72a0486d4e239c4629a270ece1d1cd1409681289be9c2b38544df50f59906321a72ac8f91ca9383e47c8e0ea107420c62950e1a1c23082879d0e11839421e8438c1a9c2b38544d34e199c2a3862812ce152049417e63b905ea0af319482b50d398c6415a86ccc2921b1437e5ee90de9be32f146f850fb978637c2740cbc11d0142265df8e809cff2ef473f50f9977639fa73ecbb91cf9381e7038b7a9cb7396c5b54e079cb62d9a701cb531c0538365a88e0c9c172d3c7054e09969a3822872d0e51c0d38165a48e069cb7396c70250e59cb62d2a873cb2521cd438e59190e6a1d32c8487450d1963e43a2875cb1d21d53d0e58d90eaa1fb2c6487e50ff962e43f27a6cf4d21fd43de58990fe9cb7396c87b4f4d9cb62c52876cafd21d93d2e57d90eca1df2be48774ee995ee43ba878caf521e13cee57990f0a2072bc4881510595de440a79ccf392209440657591049cb7)) (q (ReplayFast.packedGroup 6 0x3fea94cc84327661ddc3c393a9268a215c8ab88590f6221140bd878310a20afc886831510824a6491e822aa2af4ecc75188430eee05ec9d48787078a0d5c782934510ae0e7478f8df524ea1edc42281f91fde061472053b390861ddc0bd93a90f0e0f141ab90330f0621447b5884f1e0a4d1442b88cd0efa3ebc8bd93b1057e1b4436186cb118a443418a831725320b5416c933727663fd42248df322ae37843128db31f263a6c41f53b390b247c43ee918b1bc20bbc6f99384a763394c3089156a75f0b541718318a70b377c77982d90629428e42890a327094eb67f793ab830a390296dc84124da4b6a9d4c78304fe214290ec8570b561f4a971d2e3243a20fa9d3c06d1bbd436661390d8a74b14d429890b923014e8e0159296a4e71d14939528da51a215a9a2c17b26894e863469386a73f0d7c8c6539d98c23ccc870539b96ee195c5ba5399908a15e48bb539783da08aa9cac78310a14e4e78f83c6a7230bac18b538f90ae0ab41f38f9ca71b3fd418b538b830e3fd478a538987aa1fe29c3c38f10a14e1616a8318a7071c6418a53818bf617f442283e910b141161c29044a6ff0e2c1a983c4a6fb165c0da537b8962210297ac3c7078a0e2c78f5369a2964da47dd4cd79f1a057466b92f4a65b057407d932ca6f33b141e253779da645326afccd91abd3d1e7a3884124da490c37a9148a6eb3fdc42c8f1f1f3d3ca61ee8f28a6e70e3c8925371a06610247d24e719fc207e48cc4def8d361a6418a4e0786be210a8fbc8490bb64662739c8590f5e1c3c3ef8eb2a6d7058c9b58158a6870b8c18d5341a6824d0c73952cba59647dc70350d5a59647dc86a4e239c4637ba86dce2321b5379e8fb8de69cc347dc7305025a3ee4092735d2cb1cd5385e8fb8e169c3338647384e13a3ee384a842d2cb23ee421286fd34321bd396e9658e5aa1b34d0486c5083a682420a879d34321e5421e9a19086a6df4b2c51c536da59628ea70dce1b14a54dae6a38cdf1bc54da66b38da91bc14bd697a83c4a6cf120c88853658eee1de40ac53639c5612ec0d65361806e210a9afcfe110b218042fe88451d5a211a9aec15902c232a4671885aa6b721048489186a6b31a3c34883c4a1bb210c01790dca6af215c3a187b51fad4d560bd935384fe4d12925c8410bce492a9a8cea30f623a329a7cd3f1a760f426afcd4d1abd45264209149118e452a9a6ce1f092205629a5c3a5069a0f328d5c13d23554d2620c8de2a68f03840778de2a23318f488c534586be0f12896c18f225a211a711ce1b14ae388a70cd1f713d23862967cbb5259e2eda9a1cbf9057e2fea9a0cc511d8a313a70dce1b259728bc07e8a30a3ef47dc421521da43a4b2c427533fa30621dc71f5333830e4cca99ec035057602c26b9c55d1ae54cee5b1823116c94ce66a58de2a66f23343ff533582f6210a999c07d1f414cc62058fa4a0ef41dc42c532f8ce219bc8a24d63a28a358c816532d81ce4af681c92bd07914cae1e4839d1ffd4ca664f885aa64f44344285325850a0f12991c3c9114e0f32990c5b922a14c7e3cb87c12041470e8e18858a63b3b1c98dd1911ada45e298ccd6b1ade3c7298bc7b71bea379298ad12d0af206d2989c8471d8e45e2988d26122e94c3e7d788dd1db1477e07191dea61b039c0da4e539fc2394a6decdbd1f494c2e0c281aea6131edc8be53079eae1b4418b4fdd90b2211c8c88f1d1d8e1e547ee52c586b24b12928c8410976452c70f848b02b249447c8530587323e42981c10f1f2149361ac834f249a4bfa980cd6b1d494bfe1ac834f1d294bf607d80e71e3d4bee1c18de2a5f321641eb8f1f1d1a10041e752f7a29635848a652f5a0720f241a992bca257011c89552f39082122425d914aa5e336cc3ff51ef878a0f1c1c6838323dd4bbe326915aa3b7039c8ed52ed87ca3e72911c8470326488a974c84109164ba2975cbd505162f4a974d26d2295340e68180a8a3e347c4652529f85b24a7a96ac70325aa2142973c14920a14b965bb88a316e94b8e5b1823516c94b8671492df91560c6a96ec06b036a331405652dba12245ca96cc06f01f206b296bc9d309d62742775c15b1dd605046f14e4983ae392296ac27b25a74a6437d8314a5a3268404689a2a59f2e8c4548ba09cab051c021815c9c1f383c2318e54a59b03cc0d6529b90a2123c94d52cb96c619245b252c98e923bf6323915aa31f463c4508efca58f2e8c5d082550496216a962c34f1bc54b0e07581aca39b473442352c19c1e119472a52bf9a6e4af66a68de2a4771f8c3ed923aa57707cc42c52b9a22e07ec92752278066489a95bce1f22954ad688c8645107d4ace5d1825317414ac688d80aca55f1ec48ba52ad9bf6377a955ce2b22e54aa64d084d113454a9e422911b1f420fd46ef529589da4a52952ccc11a2a377a951c7f911aa200a950c7df0bc21ffa94fc2d51bbd4a760b8803523023c941ad83511f2221ec74a529b90a21a3492f52998e0a21027f8c1871fe14a5e298883ea52b3f2c2718df91bc14a4e23d885ca18737f486152918e864a3e3db8faea51b3e94468917a9ed70d8c7b54ddd81e63772945c83f091249b48b98fc31ad63784944c64522314a1e021804510b54a162f292838fbe2002677cd0519dd4a0688b81ed10021794423527f908238ac037914b24fb122441f527b9f96) (ReplayFast.packedGroup 6 0x1884075869910821bec3928d9b256a06d485f802b218220fc3229230a56b38ac03792b526b5509615d884f057a215ca098ecd1fca503c15f94251f1e3b942da8843203e03ac71580a11fba460471f8e1f1a5a4c0aa12d4131d9a0c3ca128ec526f240e46969422a84b504c766940f061e50649208d2d2072508e74a80eb10855086a079413057e0c3ca0e8ecd057a0aec42b928d109e1d3c9bad41528313ef61e290cd1f79507e2188fb910013f96a079413057e0c3c422941d057a0aec42b928d109e1d3c421817f282a50627dec181109150768198407251950661e29241886e0e4c92087f8a77721242fd9198a7674dc48e29415200e210c3fc93cb2481503e41882bd10ad504ea098831057a215aa09d413281e2112a09d41310920af442b82bf060616bc72293f727664d7c77884311d0d503ea098849281e465428b8840a82f3c1478f8ca510b21f7c804540f857a215ca098849281e16d4a0b8e84a81f503c04d809510864eec8199419037a03ac0da5419908603ac78753bba81e025415f82bd28262124421830322f63a8ca0893bb01d606d2a07d4131092503c15d884f057a215c15f831106060c3ca0c941d1db245ec7de90330e9e210c0818fe5232a507c0579375023e06fc0da541f90860694050817523014dd60578123023e0f140da8d3126e93f9628b8840a83b504c42482bd10ae50742d78fe5232a145c4204fe59d460c0ca0893bb1fca3e829ddc3031fee502c21887ff0df62102a0ed4130576213c15e8857057e0c3c7d2900727655066a098849057a215c15f94191db239149fb859f26be3d52a0cd4131092503c15d884f057a215c15f83110b5e506405781a5033e3c447b4d41b1ef9506615e8857282621244218fbd0b5e0aec42782bf06060c3c05091df283210dc21883db1ed250748bd8ea31efa4eec42c8f1f22c1507642191df20661f043a783c5079e04a478f8ca5036a3e1c76e4f69a3be212442b8f6922f640cc3a783c5079e04a478f8ca5036a21647fb90209ed321247b491950a2e21027b4cea31ed2502aa0cd4190ffe1bec420541b9d4645eaa0cc2bb057a215ca098849109e0afc181830f2832506c8bd9411232a145c420541ba82a4ed43fc541982ea210aa0bc51710815056819874f26f150467519410a767215c15f83031db23a1472293f70e3650443ff54138576213c15e8857057e0c3ca0993711f1e210c0bd83c5086e3b143fc86fb1081504ea0981711085504ea0982bd10ae0c4411591510b5e211488b88050df62102856d24f0369504ea0782bb109e0af442b82bf06220c3ca09822b22a242b42d78625108a210c9d9939703f2445c420884710b203ac37d87ff086e401c0ac917b1c3e1ebc7ee8f471c5620fc990c1b5005642faa09c1711085503e15e8857281e504c188884302f64c82a09d4130a262102a09c2bd10ae503ca09831102f24542a09c2bd10ae503c188863b26be210c0bd822aa8233ee4405940aa81f212428e85b91d0950362d6863aa81721647f08e86a81318048cc529b90a21bdc94d54079bba210aa02cecd02f63a12a01cabb225a2af2a00c517108135ce42281831ae54ffe7fb8d7310893b0e15c83d9228147a68f48844a7834f047619176a7fb0afc15e8fa4a7f720046d387f8a7f30a2c38b8314a7ef3a8c2028ed8a7eb43349f9d0331c0e3e929f8cd2306ae4bd29f6c39d27d94fbe07a80e31e3e41e49f6c3811e09440e5c592e522054bae5d58e811cfe4baa9f5c27910b54fa642c82f504223a1a9f3c2f110b54f968b488db22714f8e428848f20614f861ab8f20a5d74e749758bd921bd42561c09352a55f4abc4224d619ac242529efd0331c0e45f27b5cecd1ed6210a9eec39d1f154f6e74090df17b239fe87c8e7f259e2e929eccecd078e0d8c42153d7912a15929ead01522fd4f4e8c593d185de4f428f3d1e710894f4617391b71be6377a7b8c45f08ba3dc29e7c8470fbe45e2934cd0924d14f3693a8de50fb620027b9c8391ee54f2e1c98ea8a793215c15e918c9d6321443208eb0a73f4e7c42b53c79982377a938d27110854f1614293c385760c529e0d1751b4645da6aad1351aaa45728e1c859104e470a933d267104e21629dfc17122a14ef66a08d3f1d193f7642085170be63f7277dd11b1df602a29ddc8570fbe211c0c188450b5e42ba9dcc28b06294ede9b080a8a76b1bec4204fdd8df6452a81ac3d905660b6411990349f97274c4e892d71f96211a945cc2526df420c62d4e6f9cde4dba976c34925d935ce88d8fa0a1b329b42a38a6aa1bf2f6c86f90f321b14ec69d88b76a39b06340da539188920c5a9c2d3af270a3bcc9c852999a06029a9d4c7770f0e210c9d4934510ae4ecc4199298a76319645ba5299908605ec77251578d821b246f053b3819a1ddc421817b27661e1c9d4934510ae455c42c87b1108a0f14819878310a23dac42792990da23e949d88f0506ae40e43b5877d0f5a37946fa8de31a961ebc8f888cd10821bec9cb88470fbe3b1c92a9009239a35cc8bc8707251644b40798ffb087206ca94cc77727521e1c4218f0502f60f141ab90390ed61df49d9934510ae455c42c87ad1bca37d46f18d4b0f6221143d790330f0621447b5884f25323e949d89397108221643c188510f0e23343be88470fbe3f746b9909109d21c0499b928b05ba)))) (q (q (q (ReplayFast.packedGroup 6 0x356476691fea91316d4a409489240d528e4218fef267d528601a9180a93f029c01a8842a93b09ec18a549b87aa215c2da94971d9a3a149078842a93318ec8cc8ecd0455525e2f58840a92b1b4c15f831aa9270bac18d54919f9e3e6aa47c84302ea4202a46c8570f6220ac76c4fcf84123f84422860b10b1522e4238859083a489483b4fe3a07a05e41c88d5f0799509601580a69edb3db41ee81ab1d220afc18d94251fea21046f982f526860c5420e8fe3291605c47c04fe383563a4415f884121760c6c67581a303520f744198fe3014e3a6c7e7883f04fe14c4a18901910a13f8e2da94751fc63b34757822a9f9f37cc15f85b5014e02b48178fcf0062446c660884f108a1b0c3658d71291a521c9ae548d9f3607ac2bc90910fca225c2ea548b9d220afc762839b10a24ee44198fe3205e3a6c427883f0d863b4c7585489843a35642da882b1f8e5204423860b041221126eec8431bba4a5c80c53a385ba2104428948327464ad2a32d465208d521e10d8ecd26be3912a42c21b1d9a3a148cb88d9240d520e25d802b107d52066ac821d2331492670f8047108249247ee537b9c3e4dec8a5547f8b5e1ee48be53e5a7ca213a88ac3e903064452a3ecca910b53be62d78ef8a3af0c6418a82b51fe9357678781bd015d45a6427864122d245746ae847b23ad51ee7ab80aca8f312448a554778b6a06b2a3ac5f30a2218eaa39c035015551c678f90771a0e459aa37cecd108603ac83f8fef021e41f477183851d2a211c2fe88591fc23a32a36c5f10eee20029dfd3bf10914bd697a8f1f115a0f32a35c1791f19462642c8eb311c64622a34c705108146ce68391b2a8cf4ad442854659c024982a31cfef208e45d2a30cecd1c0e4602a2fced32295516e70f945aa6234c44422545d9d9a05c4742545b8e0a452aa2cd1a31a9e3e6aa2bcb8d25ca2e2aa2ac79b28a73e1c6cd9008a89351244234dbb908e36ec3f19312a8a305d40758f8ca89f03ac97f544d8d1644e284cc8470fca4262a25c35f108551263ef85fd1e39511e7668e07280d511617282e110b5510e421847f0902213c1b39180a883123c80c53a780ee4e9a80cc0352032213aa1fcecd269a122c07c883ea86f50dc422543da87201d4035911b1de602a2728c41b084a3942a1dc1b71e7e460469d8cdb1bc550e605380af00fa3bca80cd36100564064816543789a6419a957c117021e4aba860c02b20324302a1ac8471d8e42448cd88d7232550ce94a81ed234550c62448840a85f05ec8a8536d8736214282bc02b10854d268ce916707e64d22928d2f324a1420e8419056a1a7420c8694e1b9c36299a70cce1926d935664208519019e212294ed29d108548062119200a4234844421531f8f924c7a909c601242541ae8358842a4c7498c4214d8d9b1a210295ac02b25694fd69fa88409fcb3f944204f6b8ade3daa7b6cf6d10914f662b793d89ee73dcc4244ddd9bba210a91cc489247136066c08d589d8701d4761533fa67e210a99bd3371005395e07e8e56a5834b0441f542d884210f2a15c3ef1bbd50a64188fa4a84f1a34a13884ea3a71dc48e9542786ba3d9aa11c7750ff1440e5c88b9322062e32918c2bd057e372a920c2d705b6446aa0cc30122c14dd62fe940aa56b4d8401a8f6f109d3eb642b82bd1f5933fe3ba8d558d1e3ac2940cd951f5d50068b3889d22c134c62009160a5d72e045be8b9517222ebc97553f5897649f6245914aa81f03b441f506fa5c641bc4284fe58a2212cc8a54f5190663d42a10c843006a043c1a88f0ea84b17ac4204eb9908603ac75c5413a8263b347729413284a210c2b78ecd28423f94a0782bf06060c3c15e885724fa4fdc9f993f51db20f1c9bc84371a62350c400940119aa504404d9199250247a293ed413284a15bc766940f061e49f47de9379086e38d4420527da84a0af442b85b524fa210c7f28d550306210467f883f01e606d267fd4131fca5084a1282bd1a5a210c1a6927d1aaa060c15f940f206645ec7518cff1086431c95a4cffa84a0af442b927d1aaa33fc2448fdd097a504c31086fb229a4a5415f940f206645ec7f281831a5a15bc766830f1a524dd43c38f2b20024af442c91650f5e3d1a9bacd291fca509493e8d55030634b415d884f282615bc766940f061e507c9ba929b07024af48b2527d80de4c0c93e88409aab211c15e88570b6a504c30682bb109e50944218fe50ade15b42b48ecd281e0afc185830f206634b41a6917b26ea1e1c3c1854d0792477c6f18f2b282e352c42c87131ff644fc3858809107e19248c88d551ef2210295ad2b510854dd615f940f057a40cc8bd9413284a15bc421834d1a5a215c2da85b90c1a3f947669374a56b3fbc95a9202a6eb0aec42788430622477c6f19375253620fc990c0f326414dd618793ed07022164a0b88090e222012981ce2b1fb94ece7c88d3102b15096a1294131d9a503c15f830f057a0aec42b884f276616e477253b390ae4ecc7d25425a8263b34a0782bf061e0af415d8857109e50949818fa526e24dd2981d425057a215ca098ecd1fca503c1878ee50b6a210c0759303283249049185303908603ac9bc8ec5246334b41e481611dc64af470a91df01423cfa95ac09b1ef95096a12884705760af4a098ecd1fca503c15f83111dca210c4278f8f10ae1d3c8bd8ecd0b6a) (ReplayFast.packedGroup 6 0xc7c06593ea9f63390442288571f6247b475a4fb190ae16d47d88d59019a3f1a7d8d11b1bf601f442b8f570b6a33344208e29050a213c9878d710f5a160c4218e9b1fde20fc7008f6c9973529c4228431292e0f5442b81a307ba06ac1ed8cb91f623f840e1935f1eae446c8368f3d199b3a44421506d8b6a356417180cd26ea46629afd0511f36357c9e3845a9d6b1b5c42786d3050a1b3c15f86c71d6a210471494690a2212cc660935b1f353f8642285b51f425224738947b89b251ea7d8ccb9294e2114a4b83d510ae16d40d481ab1d4607247d8930f2066213c7f0923323fe420265cd4a7108a525c1ea8857034606a41ee81ab1972213c9af889d1e323d5c88d906d1e7a3a44421506d908a227442b85b523fe481a7f0c2bf0da60a147f091ff264a0f1c21a8e469fc31b4c15f8eb5062e10d422083cea6bf16d47209487267d32e642288570b6a4c3c15f86d11d4639047be94891e7a446aa53c43107aa215c2da81a303520f740d583db294e32e4427930f1d461ec442c935f0bf63f84a05906d108e41447cd935120ee357c6728153199a0eb478886d7057e02b2788c8570b6a3e949b88f112306210c0be802710b54d7e9af83d510ae16d465c884f261e529c2189497034606a41ed8f65057e4dc442191a926a2483c7228ecd2302460ca0394651abe20fc29890510af21664a418840a35316d4a43918128ca210c9b9885123523774a418840a8cb393c1c891ba9ecb4d7c1ea88570b6a32e4427930f0f6221643db94a7292e06a41ed8f650dae3e949b8874b28ca52642888840a8cb210ca439181230651942888840a8cb0714a32919903e63f8c42385791d8e5294989919b097236cc9e0530fa61e215a7b2c3d510ae1ec475181ab294e02b421881a307ba3d9489391d31d0d449e0d583dd07aa215c21894a726be02b40538f65108e21043d888591d463274a4b85b50346521c66781f30416449c66193c7089245949cc83151976051c9f35399886a0bfc1e44cc390b206a41ed916106360e9421a8e952746210a7b2c3d510ae1ec442c8ea30356529c05680a7193a10c42da81a303520f741ed8f651d0e4d4483b8cd105c63fd417883af2236330c03f93992226468442180310286216a7b2c57907aa215c3dc87b70356529c0568cb9109e525c2da81a907ba0f6ca4381c71eca3f3c7d286cb0da22104886909127f220fc74d8842a7f312ec7b692390b3214c49fc83911e3a175444b8160a7f337446ec903120c651a49fc4fcf8f62216405685b520661d2c8c1884328ca4e6403f808f1bbe3cf428b88409ecb06aca5380ad038e0f5442b85b5292e521c2bc87b110b21edc053935f1972213c0d483db233207cc7b28fa526e21d2c8c18843280e3f8ca32883f294a3b1c98984c3278236cc8cd4f658f6221640f985790f721edc2da86cb108242447b2919b1bb63db441f8e9b10853db625d90b30b314d7e65c884f294e10c4a4b83d510ae16d40d183dd035647143a78fa71f1e02b47d786cb0d863a8c3db87b110b221049af8f6d107e12ec8369199293207cc42385792122166478e919b1bb642ca836c8590bf63f84a0591d3a78e3e6a7b6ce9b10854d7e0d594a707aa215c2da8cb9109e3e9c8e28841014e525c9af946905ba214434788570b6a1d3c7d791c526c21edc7d38f6d09e613c44218e9b107e35dc8e98eb09edb210c74d9483107e122c8b9535f83560f74a5383d510ae16d465c884f1f4e47140568f8f0da21d3c7d787b110b2210405387b70d861b2c218949703460c5418d93c71086520c9af8f6d108e15e4848906d0b314d7e30985fb26be3e6a836c3d510ae3a6c41f8f6d216641b48cd549f9eae527a65cccb9294e06ac4208511205e210a65cd4a70862525c1ea88570b6a068c0d48cb91f9e521c8404fcfa0a217eca4c4cb983520f6c65c8d5f1f9e3b3499f4fcfa92e0f5442b85b50c763f3ca538e53293608aa65ccfcf294e10c4a4b83d510ae16d40d181a907ba06ac65c93d90c76394c30085fb218a3e6c42c884726a2459c76c93c71fea0afc91980b5108212cc7c1918710a251a4a4e53d99d9a4cfa862c8571ca618042fd8f9b26a2459c86293c7246532e61ea88570b6a525c1ed81ab0862529c7e78cb90c763b3466c81a904564f64a5485730ad6210ca508e91205e52541c29262a92b1b3c15f81c50b6a056470f8ca9295a525418a8cd304ee09ec1438eaf26ba41344288847022a05443ba857922ee402c8cd54ada8d23f92a55c363050a0e441e854a987224c8a9ecc28527b132e672986010bf6211c9de8e929f9f10c4a4b83d510ae16d40d181a907b6466474293bb0c023b344238fcf20a24cfc9de8e92a94f525c1ea88570b6a06a48ff94a7109e210c1b1803523015286421937129414f1e68d8d09278d529e1ea88570b6a525c8ff94891ab210c40d181a91086529c71f9183197240cc7d780cd27763e6c8288027018e32bc839935119e2339442d54a787aa215ca4b94891ab210c42da81a307b6529c3a780cd1f5e4eec3d8884720a24ef474954a787aa215ca4b94891ab210c42da81a307b6529c06688dd27763ebc8288d5f26a1529e42183d510ae16d4a4b91ff2912356421881a303520f6c9b88ed923024d446af90510af24eec7f194a529062102a52c59900564a5a903ce4123063a8c8198faea3ff)) (q (ReplayFast.packedGroup 6 0x3a5e1dc8443082d4e869439142a53b3b14421929d0d32213c1b38f6ca53b0a2c9a24e3982f203348a88e390be62102986c18b261938e642c8e390e421c4c94e93a1108e3a5c732918b1ffe1c640668f7522a1513e1af88429fff3b143cc828b26f20f2481c8353074647c43be8e931ffd399642c8e970e321c8471c80cd22a208ac9d0884703da211415e8ea30f623e7473287f91d8a4ea4a2788429ccb17cc4204e97a742211c06687210e2638e494e822b057a0f5474b909d1cc93a5e71c83d51d2e509c8948850a74321643ef8e390e321c84389929d019a45449d083d5057a1c747598ea3082e408c3e393f2a74321643ef85dd0ffd4a760668e53045605c44214e399c724a7442287210e3203349d0914f247a21029d0ce39253a211442c87210e324e8442387df0bba1ffa9d0c0cd02f24e5a71cd29d108a033471c939702f6210a71cc0cd108e48dc71c929d108a215c42c8d150e3a1c8406685fd1f4a1c4c39085b90b6a210c8ef902f109e0a2c3468699274221440bd937306ae505a71cc85710b234543898721019a40cc71c85fd229252642dc87c11086462c765902f0f3a4dcc7505499a0661c8439180cd293218ec10d87a726e63d9c42851498bb6210271ccecb1dc94a7694e885710b21c7471c88430b5e3a9a94ed033253a213c145868d0d3221449e58842a53b40cc7b64d15908201bc41f8e2b0e461c6468a929d108e452470f848b10a24cb434c884f28d7210c7b6817101d634ac99f529d9c564a747ee925aa53b1c6439188411a2a01bc41f8e1f091621449968699109e210c075929ca65b0a2c0bc8393265a51aa9b6c48b26d934562fc927ea7ab21143dc8d891b0616c49ea548d90ae16bca465405806a4d849f24dd18ff237443ff5003909246649dd85ff1c8137263ff88df100134ae69d81591a563e42665c68f1bde0b744284ead8e9e213c01a88429edb210c0b88eb8a59b01bc966546f96fa43e45cb8ba89f8f21244128fc69e473e0c8a580b51e45481e0ba839d07993dd641b87f8a91315bc2f4863aa93f4ea471a542f90821be4a3c54878da60afc36b884f05ba5272a48d491290e2124a178842a923521c0668848a15f209c8574cb99c3e12447ac5431908e4a548b2548787aa215c4199486a23321048b9911921213d5e9b0802b290620fc2988f6ea92f211478c889d1ef952861579492a94f33047cd4ddb9bb6466a88ec2bb223947663c091d8a90f210c0ba83d510ae16d4a4381a9294e528442754a79086529c42283db07aa215c2da948726e206a48c18fef1c02371c7d2949723ba210c42291831fde0dfc700810f230216d44219407107e42cc7ab883f0b323e246bd88471f8650c474a4f57a9062102a43d48707aa215c7ab8cb9294e2114a4b85b5034606a40d583db29221b4438f884f293e52248ff80cd26923dd48cc8843240e51bc0e49472a923521c1ea88571eae529c4228431292e16d40d183dd03560f6c42194912692527c0568e9b109e446c41f930f0d961b0c79e8ea310b21eb47b688471d5a390482881491fdd3db679e88591bf6378416b85b51082424418d858305ce17f47b694491c8a1f6c84e817b04554d266ac80cd1d0952464218cb9294e2114a4b83d510ae16d40d181a907b63b342b794911ab2522406680c70196481c8cc81031fde043c77183851f22058474a8ca9108e3f242fe885905e24d22a48ccb91d9a210ca4383d510ae3d5ca5388450862525c2da81a303520f740d583db293e02b40538e9b109e446c018883f261e1b2c3618dfb05ae3cf46f088590f5a52443098ccb108e3724903905102923fba6e4c84722360b5c101831b278e0b848b28147204d332e257885907ba160c2cc90b30fd21e3480493d1063552461ea88571eae0f74a5388450356521c056911b1e7a21642da82d703523b34218949703460c6c9e39491199608aaa48cfc723325244423548787aa215ca53884507ba521c88d809905ae3722a56d1fd108d448e669935ca90f0f5442b85b51972471442794a7108a10c4a4b81a303520f6c14294871e323e847518faf2246210c81987431fde38041bf8de5295a400ca0254ada1ba0f4441f8d5f096e3e24828548787aa215c2da8cb9238a213c3698285057e525c0d4948729120c548868435295a21449a68840997332e4a53949707aa215c2da81a3035206ac68a8fa11d464c3c427908123fe51eca4d4d159eae16d4a439489015a02c436b884f005a372441f8841247252b265cd4a7108a10c4a4b83d510ae16d40d181a907ba06ac65c9487291234546668ccba2360b5c6fd885729123d5c053808500fa333c0e185b5290e38a44208ccb197609e4427831b0d8635c49e38f1b2266160c2cc884323063a6c1e0883f0a624d72899c84722ca080c0a3885aa7d70d348c14d1587aa215c0d482bf0da621046e4910d086a52b47d8d34d10a132e6a538845292e0f5442b85b5034606a41ee81ab19723a8c0e4930f109e211442b911b1f621b4c04c8cca9f63215c7ab8fb1014e00d44214ccb85ae4f127d8c8570b6a47fc9034cb98346529c7208ca3197221644228431292e0f5442b83dd03560f6c7d8884720a23e6c6af8ce1278e32bc6658f57223637ec05b8d1510824fac18d86c11e3644ca9f5c8411eae16d46ac91ff27d61b44360884f1e364c8c7c19386a7d7) (ReplayFast.packedGroup 6 0x3b3475a5215a42a212273ecd231cf93be677c8848a9835304424547fa8fe215a6ddcdb71b7543c67668574a5173b143c454b3a9662112964c76f259136967668da4a803500442c54819fbe5202976d2ed10ad4a7677992b0a8471c0ca11549b982e4f4460c52838742378a8fbc51123ed531680f94c52506211a972cb9925ca2e3275ac54f02a2058273bce771d6948562f98f00a7ab4f5490a5089a1123d9a706ce0d2935369e6d38eb2a7b72e449ed4e0f9c1e20fa996c5ad0c0218ea73ec8431a52038ca5152cfa0664602815c8590c0e40aa6f8c0e3031606d287dd0fb1be24b3c5d654cb90a22edca65526ba4d620fa954d2a91bc2268426989a29cff38148378b9717562e9473f8e7d265a4a749454e758c0239d44224eef909216a47775273a4e6215a73ac3ed021e484a661c847161a3c4487f8cc29cb71da43bd8de49cc717747f0502581f60f6c0d6533b9d26378c21390509ccf386c7a08cbb1d42384c733933b1496299453c8f4922662b7c4dd90251cc6396c5308a751cea3ad456d90ef21a23834a4d8f4d21162b5c8788f431c16333486f91ed1c1243fc882908525a22b92999d33310893b1e7638564a9af17943ef8804a9ab40cc7568d5ca9a721445db92c721bd534642392850aa64f3aa67cecd23295336733933aa613215c3a29308a2bb457445e9138a99749bc86f4efd8e963bf2a64cd3d218d52c642b85af2961531e8968ff7279d53162ee901f108d4a6e42887832535530e6fd926ca3c7478c41f54c18b5e4eea8f1c03526c23ab48f1884ea97f29d48368ad4a97b21242da8e84a5cf108c97354bb908603b4015946f1a5638faa37c843005651baa5cc8431ec2224478754b787320e1c7f75313a6263092a5acd9f103d52ce7aa889b1ef9450612d91409cb339642bb54b18f624c3aa57c7bd1bc141ae421802b20d5402e0138085015d48164278035240952560c39496a30f461c42154a99d26468a826d04d23054dbe9b790f6a30f3fbc79f536fa6de4402862d2d71bcd43e687c932ca7b3398c72d53f990ae0d7c9e44fb58fc63ed27e7c7dd0ffd46867fa831ea19f0e1c1cc90cea28721441c3914299873d34704908b23da44045c190f7198541ae4218ed124063d74090906aa22701ec0585399a3da382487f910515aa3ad473b921b1e99330e5cd91d2a3b314cc8ec51d39c0a2e5c83793db975e4f6a893c20f10b54f6e6f893daa783336466d9050a627421c5d294a59cfa4a729ced39d20b537761c99124a353382c6664f6584fe4f2a788ca6d241a29aa9f3c2f527cd4dfe13f937ea0db39d475a4fe1904a1f7c6e451079c1247b2965c89f22c139be1d68279078d440e8728e751d6a2b5488290eb1c16333486f91ed1c1243f687f90fd161a440490d936f9e9a422a799ce05172e41bc5d48e7f174a4cb473e90f3253a309c8438c252107420c799936ea0df41bc881533ba67639baa01d403267641bc96550d5a676435270bd33b1c2d398e99d8e629c0b41bc7025085a8064cec8424e03a0de380a845d4032115436e86d9403220d39a6a0190db1cd13ad6a018ac4a3db41bc5b6529da53a2f5a70dce1b14f9386670c8a50a70f386c53f5133a8062b1a65dd403159133368378b6ea93741bc5b8532da53a2f627b3d29d17b53a8670c8a4e9d97039407b8de2a2933b3483f8d2b230151be0769180a0b3211c2eb9058a313216430387bd2311429603590a4a68314dc2968de49dab17e476a50dfa53a2e1c5c18b9b175a42246f890df26822f64a2b946ea82f09fc9f6514f81d63a52a13c35f02f60f3280dc3e91c8151ee6ac947aa383470472053dba53a4f6a9c1c28b28d24e0a9edcbab27b5388e42085f9092245ca971cde71f9621028c7d18f109d436e70d90db25c6211c71190d915054b8e70d921b21b5386e70c8a571c3541be837884f25c6406c42850db94fa436a838cff520e13dd6323902c9f8b21242ee8fc49b4b00dc8c04dd784e60a0442d4e199c324cee5058d591411406e80d933b107d50a642b86d128514e769ce905ea4ef1c0c93b92d29bb337646eb90209b37366c6d24cd7872609fc66b4fff908e15e484885df1e393f6e90d8a74a5cb2e1c5cc8b9b17164b945c0520b95b23cea945d0f3210e309c945533d87323a4a964c5392591450e8a18d5102bd52660c1901c9a2b0dfc1c48de2a8f321043819478a3eb34a469090f520be47d48704edb8e021fe294ecbd505162f4a9d6c359108a4eb496250659056216295dd2bb20c938e616a911a9f473e8c15d884f0d1a21441c980cd1c724a747d1830f0576213c34c871d02f20f1481988571dce454442285af1e593e8e94e88571c7203347d18edb1a2a16bc421817b22a13b6e76d92369a2b38e40668d15108e07cc0bc822a9a2b3e8c68a828b253a1c74390871924b605e42fd928d206652649bc87f89f4738e442281f9019a210c0bd822a9a2b4a7471c8d150e3a1c8434c8fa30d26214499e88429db705e42ee8f81108d4cf606692a3109e215c01a933d205e3b6c422911b05b208b49058f8526e216e40b88fda9db7213c066902f10ae16c442b8edb1e5a4efa74bc1b7289f52440da52a385aa0b8c190529da53a1a64427884306ce3db294ec28b253a0af471c87210e3203340bc822b03e6211c951944f078a3a5c1e352a387aa4a8a732cff522cd))) (q (q (ReplayFast.packedGroup 6 0x435e8c19181193e0f5c6af8ce11086210442c87010be60f6486b8de32092411c1f293bd108a3e748b08fdf0b5e4f547fa94811be644846f087b922fd435e42c8851029a450c86b8dd7060a33248b3555780f602b26cac847212237843f291909b27364c6ca881e9bdf0b547fd5391aaaa216c144939107913cdea34870310a209fc9698f37063d42d642085f3106a508aaaac279075a0f2265dc841106e32ea85bc8ab1bae4a8617a831aa1af51a437d87030636435c428552b862e0bd48894cb1a32a233c74252e5970e4b928a0c8470bfa211c42085f3104a49543ef919509ea464280dd01b10893b0e7668e07230553764239051198e5372732c84710b23a4c9128cc71e3e3992a8fcee50eea21443bb88410bce1dbc4708ec501d64d940b080432a3e1bec3f88ec32282338409f813b292a17ec98a9178aa3f011402180eb1dca21042f382bd26f602b473d951f2492450403c8cc5036e444c1eb8cb1027a54aa889cdd710b60bc418b5141857a4b7c9c283d905b24502a8fc8410bce4dec023883f1c3e03ac15e92c3036a4b741ec83d71ffa44b40ee8ff525be3a2c7dc951f0a2e3d1c8cd8df909d6377c16a92a304b2469a9bdc047107e14449bd50d785ea375a761c2bd28d21bec969831b2686096c17a8ec31bae435c01391129f0f179c42c85fd0fbe531c9e781b5036e3ff43808f86a3130af4421877701d6373c7628e9502c246ac3b78e8b0eea21449b28047107e01140218e1f1082179c3b288e11c5601d40359189209e3f7496f88590bfa1f7ca6393cf23224a84a2d90a7216e492c8c191811bf2327c66c90a51bc63514a229554a543216427a8ffd036616349508f8905ba470c85a843ca5bf0af47fa92df270942de7158e1f1fba0af43ba8851008e20fc42085e711c2516c8538fbb0e021fc492584e11bf242949a1884f206621642fe90b71bde55448ae8d9f29d1462603580751c561dd44288777108603ac9b28047107e01140218e1f1d8a058442085e71ab2027c063945b214e3eec71f87f1249613ac66c8df91bc642946a2824d234e3fd417082e71f9246244225555908e33647458de32322093427591a69aab355442855538eee17c441a8dc4a67340e499c83c8aaa346dc75e831aaa9f3f7c30085fd244621128b5c58322d536f66de8efcaa9b381c20b554b84f2409aa9fc84500fa21146f18fef2a7d55261ab9186aa8f4d8426b80a6aa8b35c48605543869e0d649a3d3471d2955062bc8598aa7f065ca4b553d82e23b9aa9dcfdf03e6465a996c82d265954e6757822aa74b4e944215537a3ba4302930d0471bfa498266ac83f095e16646b79146aa1b10c4a864d33878a0f1c6998cd4a877210c0159491280e0d5ca1d5049a092210aa9ad3c70159510642194072a624444a20883e9d073a0c9c25533857e0af47765531908603f429890b9222154be9ac913aaa5b433c0ac4f319e62211aa95c843209a216c09c92c499d733ac7cf550faa1e46026cdc35f082d3e1e42c87df0bfa20d42c085831efe3e1c6cd9008aa53107421e5527a6c250f28d8d1b110ad5496673952386360c546758cd310b54a469488856aa1f543c71f55218a2e1c928aed15d109d547e9c09374aa3b4104672c17519ca0f341a683572355546ea3484390ff154663dc857d1bc1545e0ba8842a09b413442151af82ea46baa8acd9f1bc142d685a91b30635544e3ef85e71d31497e428848f24bd544613f8314aa1f0494695550d9f723724a0f950b90a2542613f9378aa0f20d4a365013a71e404aa80c85710860d7c42c817522663c7c1e683831bc60f94a809160a3eb47d46f15505a6fe4254a3155039d7e4254a6455019f3a0c041e351e587ae3afc8f29352a9d73494a7554ffa9d22162a7ecd771cb552c641594b0a9f73c7c782837f20f14bbe29b92eea9f317bc78554f7a6e62142a7ac8391f1d53ce21e81db02c153c67719166a9df05d4a32531d908e4e6c9d8931d1bc13a0ea0b8cfd108a5254a1e8fef02464fc29d5c84527e2505c7f793ab20f14e769ce8e82a3eb47d4741505ba0b63a0a87ad0f51d054f761de83bf27b953b6091812726f153961e394e5078953ae1c18e94a9c3538486654e98fbe17f475954e7879e22641e351f78bf647daa72c38d1e3d538e42887031d6153861e3838d1e3d52a64238fdf1cea52a28ddcec50eea393c8dd50779d46202c83b53eba3be3fbc9f58de2a3cb350c8f25329a30646046749328a9bf06fc9f48fc8a9bb377c0c59470a857061ca15542d870a50b2a6dc41b22c153667fb9470a10b3424686940a9ebb3fbc7ae4e099d5a46026aed0bf112635728f1c02b23c541be6a28ee31d195256422807d29293816702906ea617038c9855127a8023a346699126a3db21141ce8f1f074a431c666cfef230e061404b94969c17040c9d5513381c606d466d9182a73b4e7442c4e6d9cda419a65dc5170be6465266acd4319a93d0644f9164a597216478f92cb1e2939ee01380a6a50707cc1155235a46a216c1d49282a0233a4c8085387a70e39ea70dce1b1e813d9e9c38f409c3338645324e6b9c32298a750cea114c5385e70b8e6a9d033a047b34e7b9cf632ea7a0cf41197539e673c91329e933d248995321a642210a99dd33b108d45262b791489e473c8c42054ab82ea52aaa38d47110b147de8fb88489d6b) (ReplayFast.packedGroup 6 0x544c1ea90b510a24e2c42085f307b2435c76287771c6205c48958045008620fc075903728da3e1ca068ffd1c5e429c6d98e2b097649b46fc81b5057a033484f92dd045649c47248ddf19c6375c951540da8d21bec15e80cd045649c46719522a8db544c1ea88410be651b486b877701d64e2c0b890b510a23b14895883f1c620f649bd84b1288616b4a0694690e021bec37987f10f36405426d8dcf057a0334427831b1fa64f446f992df10b151b64228f87a1ae4e2c0b880eb07aa1dbc3bb90b510a240dc1eb90c91d26211c745938b108203348c48ee71f0d435e9c580cd07aa21042f993890df6546c85a8851057a442a74cc85101d640dc42085f327121bec9c582bd2a36426c13986f31d32507c8c1918119b2009c6eb9287028e211c3ef90d6a0eb3f7c7fa88590c023fdc2fe926920ea3e6aa89c84327163f7c06691b4a7174e2caab8850a71755b442085f327162164a89946d1fee210ca8380eb232a3b34423818b249a4eaaa89c84301d64e2c42c956d07aa21042f987df24aa544c73185fd0e021bcc42891951d9a557c9b2879b1c3e011ca299246a8db210c1af9507108e0f54a3690b510a24eac423884301d64e2c42c956d108217cc1ec83d71d9a51746589195108a3f7c73a94a91d2641447dc941f1ffa3b143808eeb252a387c7dd8e2b0b2a405a9d5c8432a0e03ac9c588592ada21042f983d7206e3a4c73a9199230643246a093ab108951b642183d5108217cc1eb817528d9541e42183d510823b54428950706be3d92a83c3d51082210c9c588592ada17cc1eb856f2a0e46547dc87df1fbe39d47fb90511d26211aa62c851070235447fd555787aa21042f983d72aad4eae2d79052a717210c1ea88410be655b49c58cb11d9a0f5c1af955710a209fc9d590cd20824d7c6af92fd23054eae1ea83d7108217ccaab839310a14d7e13f83d0a8db210caaf955710a14e2eab683d5108217cc1ec83d7108a0fa49c5946d26be3b3442180eb21924eaca62901b040e211c3ef92552a26398c9ea87010df63b144288f3702b2011c3cd903f0f3e1e8441f931b1b263652a62c0eb108217cc0cf81a3225a060c0c294c5279e378c7628eb4a03721141f48fa12036328c7f7810302124ecc6a28ee32676116c73182f505e24a1c42853ab9fbe3fdc2fe921302064cea9afc845108217cc8ca8fdf1fee17f49098fa1108e4d7c214911aa8db210c1ea88411daa21449c5884507d255b42f983d728da4654766856f1c0e4eac2258ebea8db210476a8851101e484ca369558a7573b342b7827f2755557617a955c9a9f3fbc6af8d4f1d194e2e422956d07aa21042f983d727163f7c8ca8ecd1086555c428827f219e556c2b793ef1d85433e421835f01d6433c82490371a9a0f42aabc7031daa46ec3fc55099d9a372440088510f4a54229c5c84507d20f641eb938b2036555c78a81031085555e1eb83d9108a0fa49c58fa105c6446aa9acec51d9a1e94795538b830a4e2aab6c3d707aa210466085f32ad61fe4ab691bb10a14a9605692a52a6946ee8dd8842aadb35641ea88410a2e1444ab68cc10be655ac3fc95571d8a09fc7548842aaaf3b1442c82bd07aa0f6485a885125be09fc0359557062e4a6417a8843006241040ba80eb057a547c9b28847008604ec88952ab8b8a4aac98a4d319a620f32a5ac3af25fa216c0ac8ca902c133061ea88410be63b544288cc10ade52d4ab5938899830f544208ed510a209fc1ea88410a2e55b442c8ed510a20f642888d5925be0af403580ad198a330467e92b1108a210c2f9831519920c5ca8d8ffd1fa23b147dc8f0506be11042248f9d1df23e6aab6c3d5108217cc1eb88432ada21443818ed50ff246ee1af80eb02ea46eaab6d56d1ab2210428b8511057a210c74d883f295e1f747dc90cb07b239ec715806b034a067c9a784890a5a4b8401b8035228e40b442784610c8a37846fc910b05aa4292970c83f0a5a21042448511057a35642f980a928c24b849e3916527ae3b143bb815526a54b864208517057a3564970534fa19655b44218e7b034a0f5c6fa81751086211c9269183206e3a4c13f8393269d39ee6ac88410a2e0af488583d91082145c28882bd1ab20b5495888450be6546c76288ab1086029c0188e7b015a55b46fa90cb108e0f5c1af8e2900f23bbc892955307a2395491a4eef9d9a04a477792dcaadb210ca5787db2196211cab581752ad937fe41f884124da37849809172aadb0f5442085f30ff23b141eb956d10a23b546ff8e5aaadb3b141af83d507ae09fc8928ec11fa237946ffcdff229d55ae42087032ad22142681d02f006a340aa57c3d5108217cc7fe8dc92ad221427c2cf85109d432e1ea884124aa398cab488509aeb44b42c08d751af648bc7e153d187b24f4480490cb25be11342238df3295e4cca7c2d159228e08bc9b08f84aad309fc664503f8a9a3b34762876f1d1640fc42155678196031c42d52099082122c904535b9082361c6c584a926b5481e1c19206aacb1b2c36192da9d530d7c75455639bc60e0c79550a98e0242a2ab0c83f005600347a9555f87264d4a79bcddd080e3cdaaaec2f1250d556e2b788432ab3505c7f74cc99082356415e92d2a96b3b147668e07224954d6a9a831a9b27364c8ae8d9929694f5642183671d713f564278fd522b9544e42088252a25)) (q (ReplayFast.packedGroup 6 0x4bb4a2588410be60f5c7668f9d1a620c14ab14f9d9d9a0f549c58833104a2164976956b2a260f5c749944b108217cc1ec80e71f3a404474a90371c3e3b1442887030ff6452c8a685c91c5650c4260930c9f3b039ca8983d7271620cc412885925da3a4ca2588410be6381c7ce946110862144a3c8e2b29064c327cec843271620dc41a882510b220cc7ce8ecd0c2a0fa44228ea3271e0f641eb827f1d7e540c7e684431d86377ca6e950500d64c528ddd38b106a46ec428839304fe3aa442151bba71620cc412885925da544c1eb88412256512c2f991bb01ce391c8a58e2b261a42ec42151bba3760f549c588351066209442c92ed2ad62104895944b2a260f641eb8de3084e0e0c795827f26693caea25938b104a216441a88410be63caca4292f8a66b21642138ff525da3a4c1458285109e4cd40d481a52a014cd621388410be6391c8a69335016a1e0c0f5948529d546ee1ea938b106a20cc412885925da55aca259513106e21042f983d907ae0c5c145827f050a213c8dd8de3084e34c28ddce93108244ac0738e47229a4cd43c191ba9c8f387c24890109a63216478f8d311bc555aea259513271620d44128859108217cc1ec83d70316063478f8de31fea109c698c38322ce5214698544baa264e2c41b882510b220cc1ec83d71ab2512c15e938f25da55ac18d8e931c8e062c0c68f1f1bc6404c6ef83831a224692723d51307ae4e2c419882510b220dc42082bd25da391c2f98d592ad60c5c13f8851050a213ca258f9d1d463fac9c7861707b24a9471581a500de20fc7b7936702ea210a952ce93108a14446ac80ad254a34340da8f41262a5504833943700fe4ab478d4f419e82468a686c0eb108555ae9c588371082144415e88331ab2512c7ce882510b24bb49c7951307b20f5c1718ff5087e1114852818d254a3a4c0f54e47aa264e2c41b882510b220cc42085f307b203f47238d590a22185cab582bd1a1a0bac1718ff5214a4ac496e91210b1e419c7518f9d06be210a686c859057a4bb442083d507b20f5c18b831b051609fc1428851109e343492f806f107e3ac43c191baa4bf4df442880fd1082029c92f90111d26387c8b991bb266b21443fd911f1f72172431e9430a4bf21443c1925f2172210a686c859033e062c0c680ad1e3e4b2c6f18d0d084e377c8b38d1103ae0e0c8d24e4781fa544c9c58835106e209442c8833108217cc1ec83d7057a4bb47238ff5266a067c0d1818b1e3e4b2c6f18401084e459ca42953b29d63aeca23884f1086479441f53359fea0af497680fd26fa49e4808947910a209fc7e68ddf1c0e4e3a9bec0fd1c564df293cce1f1082516c8a59279063d391e9c588351066209442c8837057a4bb407e9513108217cc1eb818d00d606d42cb8e471d9a4cd48cb9561290a3ffc9d293811f39558607e94790a62210c4289561282e378a9d2c35f1085391e07e818d00d606d42cb8e4706be210a723c2bd25da03f44208f9d1c8e452c70f93a520213ffe8088e931c3e468c05a8fbaaa27544c1af88429b1320fc91c914aaa27544c0ba884299af210438084b52295544e9c583d51066209442c8837271e211c41a88410be60f64a8982bd1f3a0fa49c088451c8e335c6c48d851bf61f947a28fff1bbe1fec6ac85111d8a4b7497e83cc99af4e2c41a8833104a216415e92ed07ae335c07392fb1ebd335e423951319ae0f54420938b106e20d44128859057a20cc7ce8e4727024bb42f983d71c9e378c42194630c463fb48a58e2b2265518e7278ddd10a2210472383e9108a3a8c42391832376518c95587fa99af335c4214e47a8d21c0c4288ebf1c8e449266bccd72716209442c8833057a20dc9c78835108217cc1eb92070c463fb488894071b9e20fc42791e5214a49fc04f9469268547968f2913310a23c7c3c183c70516538a903ccd707aa4e2c41982bd1f3a4e04412885907d23a8c41a92ed108217cc1eb8ddd240e21446f187030f061fec97a8ec30c52518c2e2914ca5eb1e0c42087030be64bd46ac85111d3620fc9d385650b8e170c8b98e2b24da50dc05653a78a62460c89994631c5617148b952f590821c0c8a685c528c6460a66bd38b104a216441a815725fa0f327a2c8410de63d12a89d38b106a20dc4128859106621041ec83d71c3e544c66b84910912214475f92f5057a20fc074827f271e3f347ce8ddf274e391c006825d2309335e1eb83d510824e2c41a882510b2544c7628e1f106617cc66b838310a21c0c3fd8fb919b2539478f8de325da0f94a0c4cd99c3e21049c5883519ae2144245883f01f2058c66c9182aa273d7c892885101ce4d329c5d38b019a544aaabcdb32299544e15e83d5108217cca89912b0ff23b149c5884326aa555c428512ba8d21bec381910b10a1544e9c583d5108242d442895131ab2145c28882bd22564e24762827f25320c5c42190cb0062448a865d38b07aa2104a8985171ab24e2428882bd216a21448958ec504fe0c5416a884301d605c418b83d907ae0bc417488591bbe432c96e88472a724bfc74a90531a82460a891d1b502e203ac0139122999349c49ae5389a2560f549c595131082145c15e8d59216a21442f993892a36332418d8843078646d4075817119a640dc6718e98a2570f54a8990b510a255a47e85513aa26210a93dd27b108d435e066822aaa27) (ReplayFast.packedGroup 6 0x445c3818701215a214413f83191ce642448fe92b92472485aa6ac6270c4a18749a68841285a215c2d785b91f4603aca6a8e3128d2230c27d885104fe387c0668845108205c492b8489107e01bc990525782e20334422950f24ae06d495c822aa4af033405083149c63387c06688451c621fe470f884102e20e440ac927f09124c8441f54d58c4e1844312861d269a50b442b85af108a3e8c07594d524ae03349078841247a05c4115520f8c4e1844312861d269a50b442b85af108a3e8c42080eb29aa495c0668701241e05c43f8931f272e42b4a56520f819a2114400911702f608aa92bc0cd07b63fa496681ad1fe2211c41f8e2b229651a493e924b10a209fc92b54d5a9aa189c30886250c3a4d34a1688570b5e16e47d180eb019a2114907883f252a06d480b94c72a7a216294ac8411c5601ac8a58fbb24fa1c044289295249651a4066885704fe495a98fc7f12a7a4c7a94ac075108a210442381ed03064a54a2c8fef02e238fc0498f18a9ab189430e934d108250b442b85af01d62114a6a8847202e060c715807522963eec380814b28655356313861d269a50b442b85b90b5e21147d186110c4a03ac907883f019a5354715806b229649f4a34924b10a209fc92bd1d71ce60c62a6ac0cd205e213c42b81b529aa54f442c925724b2492a907c0cd005601bc6ae81b4a15b210471584f92159495e420914b1f2612f427485c724ae490a7d1c0eb1f454c7e42b931f24ad50cea1988469f473e8ca1688570b5e211430e8627276a201488b920e9f473e8c9a68ec5285a215c2dc85af108a18743128627280a21649da817102b2387c8a58e2b202e211c929883f019a4c82a02c845019a54f2a90d4951bbd3e8ea1688570b5e187431393a9108a4ed44029117241f03349075253908245349298f471f461c24a90518da14a410a9a6c5b510ae210c1af934ca2d71bcc6f05093908e4c64849916aa69b16d442b934d271646328b5d09122d54d362da82bd10ad503ea07934ca90b00ac0768136aa8b00d4427802b107e19046e9917123ba36c4aa252f9a5f252149b0802b290620fc2458035109e190475292b50a5e164c2f5870322e635aca0294912025501601a884f0ff237246e88e5b1b6647746b894051b9a1f62809c5eb29064ad4a4292f9005620fc24585930e0645cc9b08035109e19047528d6b202649f46ac8f5702ea03f40138031072241040ac95552a3a32a442d82f51a220a2c7549007260e3e92688c5eb005620fc24594830e0645cc9b08035109e19047528d6b24fa35647ee92b50a5e3444402876923ba54cc860910d1a6134467dc87f322523ac2809c035109e1a3c85091e31b6635c297cc85727164fe2a42c83310ae4e2c9fc5335857609ec681550585b60b5c94e4e8384fe3a0aa07c48b281d37b61718deca5d744b40d953b1909e2e2c9d892eaa9bb0a1415d8d02aac735640358e469a6335c46d89170a3770c7c44583189ccb0f141aa834b1d293eae6c88faaaa7717cc42051a390ae35c47d25197808220fa986cff520e54dbe4238b0f24364dba795c27f2709391e779938ca02303e40238f8ca4f33b340bc8f0aa71f0e741bf83cc9ee7484c7b95377a6ee2102973d2e7108d3fb69c5883327f2210a66bccd726d14dde8489376a3ab0d4ca7591d4a85b50b40758842aad74ce47fd52138bde21028c4d289212144561af93c8a8ab216442085f3108e51243ef85fd24aa200438084f5212251548ca542b9c3e096c12f8fdd0639446687f90fd161e43149ec4d9b9d2640da93ec8410e0649f2976c2d505b251de8528ddf032206ba744ccc5035d50b6a1688410be60af49c58e8928ee234c2d787c70b6a01d4421884503664bb4a4c88471b36214488c841728560fa40df911505aa2164a748f0f0ffe0b9c04f86fb0635446642182bd271606cc6cd88511f3a526442391db00d601d442085f308060d64962911910021ffc8c48ecd024a05c4a808fdf2426389c7705501a49e13d48ca511986b23ee43ef88591fea3c7ca004f9d86be3d926cdc8410be64e2c6e491151b353a26421938b27f133fe428870319fd50b69c5942d108a16bc9fc8842a85b4e2ca1685b527f2210aa16c2bd27163c5c0d991db1fd2211c421942d082e06fc0ba9182a85b21042ed806f107e38ac9c592c506ce0e14427942d214a37e474487cb1f3a51a416e8851091644627cec5db087a3ee483e924f21221c04944542d85ae50b2976c2bd27160fb420b834f1085544e9808fbaa7174e2ca898835104a216441983d7057a4bb47ce819f0346062c6f184272a013e769c58833104a216441b82bd25da3e74ab586232a2621042f983d710860d7c7f6938f036a429471582e324f24044a3c885104fe3f327cec0eb108555ae15e956aa897381c7de556baa260f5c1ea938b1066209442c92ed2ad6109c6f1818b113e3ee4a2588410be60f6474980e71f3a21443818e471e561fec8a58ec50f0638ac74a930d1d9a05e42609197252a17048d14f9da71620d413f83931d52210aab5d38b106a20cc412885925da512ca8988410be60f641eb8e932ad63e74a9d8e6503d613ac8dd80e71e5621441c9827f1a613cae42087031c8e4532698cea9108546ee8dd938b106a20cc412885925da512c42085f307ae378c6988383060a3caa7ced1bb271620d4419882510b2))))) (q (q (q (ReplayFast.packedGroup 6 0x50f408f81b4a187211413f8f2b275e01aca4a943d023e410a88cd00b0b72222ca9d8841108616bc4699119250a2144861885925661dbc74152b3a01616bc2da88430b720ad415791191bfa234c420953b250a21448618859256631fca168c7520b6417c79a8bb7057e0aec427874b22f63a8c5c5934d168a2b3452b884523e63a844f489bb25a23984a668a4b14be29ec9c38add21b62b9c77490ed1c063f2c6f393d921ca39e456c8f3b21d23834884888b18461fe44008edb0de63ee48819163108e2c3486c8f431e9a46a473b92e515aa2eb4882908921fe441c5c1921721be2ea487c90f3184e420c9898e61299a292c52f8de727b243947a68e7715aa441487f910710a22e445be939b1bc237cc795516390b2402c15a85af108a210c0c182071ae6390417181031e3e458a881c2b5055e21449598f35176e0aec5c58acd108a47cc7508a7b270e2b7486d8ae71dd243b470190e51cf22b6479d90e91c1a44244278c23150641b4a5f8ad52352441497290fd220e2e0c90b8baf2112440c5d490f921e6309c8418c25210e52945d28b9116fa4e6c68252b3908a4acc9378fef2a413416428888b1bc237cc79552858e061dec3fc50c3a69a2d1480585af15ce234c2da8acd14ae16e4420942d18ea308ca9d8843108a47cc4f489bb25a20abc15a8fcb1bce4f6473094cd1496297c8728ea114f639e456c8f3b270e2b7477490e91c1a0aec5c590db21da380c8849119057e213c3a5917b0f5e430c6309285150641b456a910521fa441ca5f91a91f9e31fc445885104fe34148b5884724aa1f7c2fe87011002526c6f08dc31b82532c98c8d61006e00ac71052859f9e31fc76a877d250a200476d8847161e201c4068de11e86316487a8df32352417c77990e1273252b2861d1192016234c2da88412a763f3c15f942d0576213c3a5917b0f5e37f444585af108a210c85a876f10a2200476d827f0fbe37844238df31de6341486180eb107e00ac8c38381214534161c993b0a233446485a8851201616e415d884f0e9e0afca168fd71d46222ca9d88410b5e211442188d304fe341442c9385275e37cca4a9333287a549c0938123040e00ac423883f1e061c0425e92889e073f5c78187f90ffe1e8c3f2951522713c0ea348f0308920e4c9af4d05a23242d4428827f20160aec427874f057e50b47eb888b2a7621044698fd922d63f3c682870121163782682d0b5201616d4a1688410b5e211446987f924aa3b1468288469f9f1bcc7e7508ba01616d4a1682bb109e234c15f92732a763edc6f290b510a216bc422908b2016234c9a688470b1651528b5c80d270a1ffc6f9870122d5446663f900b0b720aec5c5934d168a16d45668a57108616bc42291f31d4227a44dd92d11cc253345258a5f14f64e1c56e90db15ce3ba48768e0310820abc15a8fcb1bce4f648728e7915b23cec8748e0d2212213c44582bf2a76308ca168c7511a6318488c885921ea49cc82f9549108e2c3492a8fe10fbe17f47888f430e021bcc4288bb710023d348d4949b1cee2b548828cc321c2473c8758a830aa6156c8a04cc3961a43fc8838b83242e2e1c66193db263a2a0aa65c84302ea03aca1e8f3f2302532c087810306ae47d2aa4d00b0b6a50b4a9d88410b5e2114aa4870310a2422e1c98d04aa93402c2da85af108a234ca1687f91d8a5524682c84301d63412875d1f31d4226ec9688e61299a292c52f8a7b270e2b747748de727b2439473c8ad91e7643a47068f4d1cee2b5488290eb23524b9487f91071706485c5d7908921b643b470191092116440487b91d31c0a2eac87c90f3184e434c6129087294a2e9479c926f280650f401592c09a0b214413f818305760abc42181752932392c03790a50142341479f91811c6e403a9d8c183108603ac0ba8e4b014243ee8208f3f2302052480755499d8a402c2da85af108a060c420884311a63b5482080eb02ea392c0a480a12a91446615d8b8b159a295c421884523e63a844f489bb25a23984a668a4b14be29ec9c38add21b62b9c77490ed1c06210415782b51f96379c9ec90e51cf22b6479d90e91c1a44244458c231e6a3a0c4288ed50e062a0c3fc80eb02ea41b4a5f8ec515aa46a49a59105170e4b9488c910721f6060ca4c8e4b229e02846969180a1f743ec63f884724aa416c9ce905f2762330aaa4d54923014a5641f852d24d552b667a949b29954c7e119807122794a4e23e9292a127362c42385fd0fbe424a862ce61299a292c52f8a7521ca486c9ec90c5108d52fe7a190eb161a441490d94bea7b72e145be8b9927b542e685c8e3e9bd700c40658173008a0a046f5520f9086009c08694b8a4af21441c98d4b07424e82718c203040a4b1a90bcb97172a515c5be5115a22a215a7d9cd591f6542b64218f9d02ea52e44289183290603f495a549b9e6a526c42c4fc180fa3f0291ec7eb1e39402ea168856a3bf373c4274fa38ade3ef28e5ce1f1d9a3b142ac91caa9ab3f7c03a90a51ca249ea9a6c843269a210430e86250c4e50b442b85af0b72211406680eb29aa05ec11581f71f46445c6c481b5035a477c80590bf100a48f40188ec527520f6c9ae904104f24af26c4c8411c5601bc6c44fa39f4650b442b80cd02f616bc4228ee7269a189c30886250c3a03ac85652b980d6410a856d469019a08ac9cb88471082) (q (ReplayFast.packedGroup 6 0x34f465290c71b56462c6a1926d1ae23664a97537f878e0f341458ec51d61425620b8ebf2a0642549bf8ecf221634f46f18d0725d951064218ecd280e20fc42892b525320a2ca33c78329c554c62b78843108214443148d591d9a484ca9890bb2716105ca33944110a24d4e9a9910b1d8a3712a33d0bb034e540ca3380a6998318ac314884310ae0d7c66093c89f0b210c42783631d9a3ae28d3c27f09e213cc4218ecd1bc235ac8d3884f05760d8c7c280fd2101469e2ab8fc2a527215c9c591149aff20fc42886410f0645bc88f8d5b1b6235fc9498dfea31b038c0d78cdb1d854e1e2da900a9a273464689831aa6db4db4739ce1f09120562910c2bb24413b2640088cb100551964e9922913a134de6af8d372305473603591cca8431c043fc51ed90863c149f891eca1f7210c075901f013e43ea9c2c7010ffd4a768e4929d05b20c5294ecfc92392402c42085b90b5e2114469929d062a0b54958806b270a508294ed1c928d20c52a10d25510b14a2636592889f9347247e49421253a0b7418a529da8423f2480585b50b724a74037883f00d601d471591c92a7621042d788451086234c4288703091649f48b9860f28ca3b24681884e9d9313a42708d711d920c5c8488ff51ce550867e4900b0b6a16e494e806f107e01ac03a8e2b108603ac8e4953b108216bc422828b04fe2144381848b22e651942708285109e33fca7181751d8a05640b0827905125474654902701524edc6bb9544a8cb210c0758841108e3fa41ed8431087210dc18d9465109e00d4a108efb1d26346c9c35465908603ac67f817528ca389e1a6914ea4d349a48524fc9a53a01bc41f806b00ea38ac8e4953b1ab2027c93e885105ba3f2413f831e9fab213c27084e91ae23f548c44fc9a016031c0658d590b6a210c075953b0b5e2114469934d060a3f2476691951c4e10c483a4fc990a20e6c42180eb02b2058471f8ca9021204347e482e923194a7680585b5108603aca9d85af108a407c81281ad036a10e421b929d234e46ec171885921b6531a8d3d00b0b6a210c07581ad086216bc422901f108e06d48e4953b0b72234c9a691a7014e02ac6ac8305038242f49ba94cea34f4a746fd900b0b5e21142da884301d606d40c3912d035a10e421883dd203e211c8e4953b1082234c01a802b109e20fc8d3831b1e7a0b9c83a8e7310b253a4a2487c321221c048c451a7908600ac41f8035109e0a2c94e88411ab20c148d3827f29c5469e8058843005620fc2da80eb035a10dc21c84310b5e2114812953b10821fdc7c98f0d234e05d40b08d5127d546269369188a53b402c2d788450b6a210c07581b5030e06b421b843908620f7480f8847204a4724a9d88410b72377c94e911b1bf2356406580c7015651cc0158027109e20fc959831f292a1fdc7c984e109d242446b8926d25114ace80585af108a061c42180eb2a76234c9a682eb05d241d46838859232a531c7668eb526ba47a2a4ac28b04fe538a8e4d00b0b5e211442185b5055e44648e490a501d6410a8e4d00b2392525442c91190b6a210c2d788452a7603ac95992730142407c81281ad036a10dc86d94c6a4e7210c0758f3ea1b7210c0758175208205449f552b3a01616d442180eb22320b5c8e4949510b20aec427888b057e50b42d7884511a64acc428827f0736436c3bb877d0ed649cc6f281751e7e37d418c8f651e0a40e401382e105ca0d5c92b8de2a1b7402c2da884301d654ec42085af108a234c9a690db108e1f7c2fe880529ae06d4a80854f298d436e80585b5108603ac2d78845203e535e0508f3ea567210c42087030f064acc050901f29ae211a6aec84300de00ac0798d5d0369472688c900b055e222c2da85af108a210c084810d23920b7486d827f071e0c648c6c2dd01d6463468bc2e11a2e0b949d050dba392525442c91190576213c15f942d21b619cc9d850dba01616d442087032232472416e949510b216e415d884f11160afca9d942d0b5e211442188d304fe0c6486d874f0d1e4304a1e90c31bf63f5c8508fd9100e1eac31092e9107d436e1c7827f1e0a436ca1e8d191a36478c89450db824e048c9b951c9a016210c2d788450206043ca4a885922320aec42782bf285a210442891c90056049c091883f091634549d8935929c5472680585b51082214438188430b5e2114081810f292a216488c85b90576213c44582bf2a7650b4469943d05ae430c41f8cff0c82122c9d8911f1a2a0a2c18c8f051a32346c21e91e387b620146af87df270f211c0c19164a76354ec80585af108a210c2da88d31d8a1fcc3bd8783276249cc4238e5b01d605d42fe8161241a531c8bc81b51c5635d2861c06f01e602bc0de81b4a92b446480585b90576213c15a888b057e54ec2da85af108a210ca4a8ef31fea106c86182d723760a2c9c391e3239202bc0e481c327ba116a8e4c84110a21c0c715806f107e190424594e322e245cc7628f0d234e095c8e4843ca3c7040c087885123c6049c091938f1a2a3fbc1ed843ca70f446480585b90b6a16bc421888b292a3bcc16b82b51fea46ec14590c310a2106c15d884f057e2104959802b0136478c860883f292e40cca7193871d8a10f29c3c84307b606743c194eea567210c07581751c7d430e88c900b0b7216d42d7884311160abc8615495908a33f40359495030e) (ReplayFast.packedGroup 6 0x5374427939525324e3418b83151a1e4ac46808d592a623e142b7884124d60afc42185111d3620fca6e884f272a4a649c68ecd26165384420883f29ba213c9ca938d025606b29cac28b04fe4e54a71526b8c4218a49f9926b2a6215bc4218ecd28ce43341e38d43074a431c1c69054a8cf3b34a03883f108635647c288410a225374427828b04fe519c428526b8c563e1442095310ade330431086291ab23b34909884524d65184a3b90cd26f20f1ca108f8b1ea221443fc93fb1e5655a46f991e124393e2e1d288412842350c6ac8843071a431c7c58f1f2306336c9c681af2ada546c3fc8ed923ae1bcc3dc903aa71b01d403580a1271951de310862927e54ebe795941727de4ebc67b8cfb28ee41e2a30d26b108218a413f8ed510a149ae4228f85108214442879531198235644218ecd24d6537442794611c8e0a2c13f8851092249846fa80e31e12501c8c0883f26c2430432091dd2a6e1db427f8d8120c53c2642180e31f0a3564a9894611c8e09fc428828b2942210428894dd109e3304310862920664f7c9b883bd21823a8c3d88f0919b606bc03a806b214a3fd4a6d52619f0a15bc6ac953124d62114a308e4704fe0a2c42188410a22537428786210c5215a42b68ecd24c23c7c9f9856f1d9a0e441e64d81a27636047525261909e210c4228d1f1a420f6c1ab80f50712501c8c183cd1e42460441f83af0c92009c9308119023a32b472680750359498642892610a7e1db47f390629c8f52842b788431d9a475c67e8e46a8c354c42b788431d9a0b5ca3082af06123bcc723ce47032253ec1ab83892199391e8528e4729f6038c0da4e4787b603d40d754619f0a0b744288e9d28d2210c6ac856f10821444a9894dd109e143c7668e9b107e1904a308e4705163ac48b88ec50aaa4cbc01b954727ba38ac1e68fc3206636048ae532f8aaa213c41f8641227636049974e4785b60b5c2888d591c8e558ca7d80ad07b603d474454619f0a0b7442888431ab22104288953129ba213c74d883f0c820b6c16b8e9d28d233046fa80e328c254dc14592dd1c8d54de4288dd32a6d518642888431ab23e14420851129ba213c32086210c524a64a30828b26123ac46e98efea4d715bc421926b23f2213a935c8412a6215bc310862910863b349f9938f280e4dcc41f885125f23e2c381937e9f0b145c4205531aa62145c42055318aae54c28bec7af0d8645f2759cdad1b663acaa98c8432a6240cc66088410a223e1442c86211ab248c474d883f24d61df477e526b908621042888d5910b254c4819862124623a6c6608f850c52381c98787ad0f5e52c44228fa5069a484c935920301c604ac68a943d014e344c16b81a5087949ae41f84891f9e4f346b8926d24d5480e6ac8f8510821444660884310b254c481986212462381c3148fa52962211498787ad1d3620fc2449203221a45bc428520390863a6ca1e9203014e37ec7008e2b1ae24a546f2516f9d3620fc7ab92b51c5635fc0d65531998221047c288590c4218a44218ecd2a620af415f82b5055e0aec8dc916f280e20fc69e88510c8252c498792311ee221143d7874b1ef639748c080a1256a530c8214e5d9f0a3304a9882bd1d9a501c7b882b50576188442c8629057e46e44218d3d107e214432094b1108a48c43a58f7b10824c3c3d793f70a2235649098e5d287a37ec93691a69cbb026c95a811f29663df425e912d28693dee41f8859108615bc76680fd268214b48c18e010206043c08490551a2a0f6c7d183cd1e4209e47bd8e5c9a7b3b34a038f852a620af4660856f26e63dc641f884110b218843149213261e3f3c7b891a6a2df54c415e8cc110823e1442c86210c5215bc766921322de21449b9930f1f9e1ebc78d8d3ca2df3e1431088590c5254c415e8cc1108214446ac88431d9a3d5c8b7884523024c3c0d387af287237ec78d9407234d45be6608f852a62216415e94b09a7b501c8d35531aa6233044208f851ab215bc7669407107e34f427f916f1ab53dc63d7926c9ab7216441f86210c52484c7e784ab10b249b46b887af1db145be420937310a21e0c75893b908764d626bfce2b07ba52c498788450f5e530c95851a790b218a4310930f0f5a1ebc420850f0c2615a42b78ecd2426469c6bf87030de61c04428937322dd35fe420883f091245cc94487ff26e635fa8d3c841107e122428788590c5215a490987dd1b8a45cc94491a71afd371641f87db26821f7424487f50e021fc46f08efd252a4f328b7c83f0912216498792451d921eb46f0929524e934f63148d590ade3b349098d3d22de09fc9bc8dc5062945be4218d5910821444a6e8ecd280e20fc7c2885122de4ad494c828b0f063ac28b7cecd280e20fc7c288510c822104244921322e63304287885901fa14b42aa91811d6245bc9b086871b623a946ad8f710f5e4a246f04d3d90823564a34831504fe1c0c428553199822104288850f1f0a18a43098d59108615bc76694dd2a62501c9c5883f082e1224751909510a2190469e944101fa14b42aa93671d4a356c9c1915f1bb236048ee91369ab7214432088410912143c31486130ad2484c8b9916f1ab636c46b58dd91b0235c48ee91689a7b3b34a989407107e3e142b788431ab24e2c84a88510c82105c75188410a22537466086290c2638ac25584ff231a551c0d680f526fe))) (q (q (ReplayFast.packedGroup 6 0x4bc47de90331c0e45ea7dec84510863b347de8ebf1a660e2c1c08e33012e3fbc82494c9108d46de9098f850ade210c94980cd10b25024422827f1d9a51a48dd91b729d2211c7618fbd1d7e34cc1c58381012e3fbc82494c9a99252ca761d2f12066381c8bd544b907e512c93686f31d85506e071818503693b0e42180cd24263e1494988592812211425d926d1c563e4c274901f108d512e9098f850ade210c94980cd10b2502413f8ecd1e36512c42754098b5e5022a25cf85242620fc244914b1f7636a442192f11d9a2114a25838b07023fbc380924b1bc2211c6b58fc301fa3b0c8c39049012e40cca0d94b2a8974bc42b7944b1f4640cc7b093871dd93d86421856f1f460d5c819944b108a3e14909883f0912452c42c8f610f5a1c047c2921322963eec6d4883f23fa37844238d6b03063f0c07e9341036a380404f91869ec345ec978cf85108615bc7669213057e4bc480585af270e234c30687c3108a21047b088511dba0e6c7b5884f0da21b0c365910d26e609fc16e906b23da0d5c78291bb107e21642448da7248649b44238d0f01fa14dc7f491f107ba4f4a6d3c8591d661c346d38f929dbb3b74835cf6110a215bc13f92f1270e402c2d78845118a0afc4218ecd005601bca03906b2a9a3b44055835707024ce47fd8d011c713b76978900b11a6484c7c2883f1dba1b0caab85571a1d3b764218ecd109e0d8c75c4f61a5e24e1c42084912016234c76a85af108a1f0c462860d057e3e14421856f1d9a484c78d884f0d861b2c7b08edd01fa03e40958d0f107e38ac93684ab015637ec9bb911b108e0f7483d4edda5e2402c9c385af108a231415f88431d9a3b74015806f1d3602ac85e81b49dbb4bc48058ecd0ade484c7c293871e36213c36588410d8612442d78845107e3b74a3c4f619e36213c36586c310821244421940726e620fc3208f6126c2358c76e945f26023e0a76ec8411c5612ac0da93771db9358e41f86410d86210424880fd01ea038c6878d6324da3b4c8a6937f1e3e3aca7b0c83f0d86210442191811ec203f407a80e3021e343c7ae8d1524da4e3c1e683a31b553c6e421803506c60a1469952f190864bc41b18ecd1d714bc642192f11c563c6c961856f231a213c4218f1b25261b0c42092f11c5635bc15f8f851d9a484c1ed9167107e49b42448dfb1ea64ffc42c93951e8a53ec6f88846a7ff4e2c9878ea307ba35fca5880cd29024ffc8cc4f53908620cc949516787b60f749c5884325263b34909802b284a501c07980ab069a06d479f90bd19b633144228de32962216420c839d1fea459c4199480a31b213c2b788431e364a4c361884125e238ac6b782bf1f0a3b349098833231a3b5498788512aae20fc0159425280e03cc066834d06ae3cfc7a98cdd2332378ca0b88591f9e52c440587ad1ae22114400927508ce359408885550a9a45b2aabc84124da12243799556aa9b210c07981aca31b15bc42192931066210415f8ecd06be511c9c58ed5107e4634aa68851272a540c6a14f1b90863c6c42b938b22293c6e42792f10d863c6c89e8d651ae238ac421856f1d9a21041c884bb29063a746c894690de2352a74ec4911d3a352a6c8d2131f0a45349788e2b109e1b0c78d913d1aca35c41c88843057e210485d84bb2906364484892291b66211c83091c69a9720fc421885104fe4dcc78290391ff60d5c6a58ecb2ad5471e41f856f10863b349098833238e5204428827f26e60b7481c83572ad60394a624f1b9f0a484c41988411e364fec37985592aaf555c99b513d8d8636447158d6f057e3e14421856f1d9a484c89e946927463a7416d82d705ba4bcc97b914d1082029c055911b10a220fc6b89091245236cc6d8830d108a47641c890311a663c143b683571f2e37d40728de51e7e1edc6af931119b63f7c84b919ea27b1b0c7c2856f1d9a484c4198e2b1086210425d94831e3620fc1c8940701e60d5cab5878309221c0caab8804aad720fc428827f19ba55aa978c84f0aae4bc29c9d1e710b14bc697886cb0d8635bc15f8f85108615bc76692131082343c01594071d3601bc07980ab069a0d5c06680cb1e7e4e4c70f8491091244f44288cdd046609fc6f18381282e216441591990c022114084911b1c4a37ba9c9cf85242636348fe9479108635bc15f8e9b019a4bc47c2921310a209fc41991992426210c42888470ade03cc766806f272553164288de3298a0e04800919ea72716640da8df11fee4fb442c4d0f907e21042448fc322963eec6b58da91ae14bc642192f110ad35be4218d6f109e1b5c42b92f1a71644526b7c56f050a210c01a83631d9a34ca935c5b92015517e420849128bd54c6a7687f899bb3d4c66e8f3ea0f320cc9f98d438ade3b3475f91831f7a350c69f838d1bc54fb69f693f120f134ce699918099830b8c16b83189f0b3e14660953124d60afc42085110c4218a46ac884324263a6ca6e90bb107e213c2448531272a3f0c2cc831525324b4c6b793a322e64bc46b85531a4d60afc7c288410a2254c42b78d5910863b3474d94dd107e213c9ca9299271a343c0d6812b01c603d49c94d0f9a1e21146ac862b1f0a2104a98926b057e210c2888e9b107e5374427939525a60c5466086210c52484cab6951b08724c3c6e895350efa4c5a687cd592a623e14420926b057e210c2888e9b107e) (ReplayFast.packedGroup 6 0x3e9284ac8571ae23e3a789cec507263c4c69b4e2786ae389a9decfef108a3f7c84b860127824ef2a0bc17921ad527615d949ca88f529c6ef5219a4323a429decfef1bc6211484b93bc9a673a6c41f52d390821c0c969827f10a1542e9c5908ea6630afc9984ed79d9a05c477b52179706485a68bcd1710a1558e03a9562aa1b54eca864dbd8a7236f28fbd1f7109153e69f794f8a85f3ee483c510f8df634da804c841109217ec802518ba8d20b7469b513190821beca9d9130994b54ec3fd4f05aa76200283cd53b0ffd34dea9d87f8aa5754ec3fe4eb7aa763adaa1dc06f287552d61d694b4aa8b551442853eba7d6210a85bd0b72a55345e16a8d16aac7145cab154efa9de210a893d12710b142aea9d90aaa4af0e7c92b518989d246226decdbd10ad3d767ae8842a01b40344214cd7aa76335a6cad53b1b29543ea878842a26744cc4215409a81221228bed17d10ad37b66f68858a70b54ec9c24d1f9a3e34da98fd31f107d45068a088489f9f54ec7e75533a70e54caa75cd2129d542be8578856a3ef4bc48fb54f5a9ea215a7dad53b1f69531ea9d94c6a8eb49aca3a5489a70e5222850d53b214149f6a9d927c996332c44244f739ee62122aa3cd592a8d52c6a588856a5df1e049775479aa7651e29fbc2bf27ed5126a9d94489b7754ec6dd5099aa7642629e7d53b279d3bb69c38eec9d7b54ec4024cbb99762122a0ec2bf2839504ea9d9412a83f54eca0f52f18b5e402a6f9c8d320153bde42493870bae3bda919c0cd21755136427874f289a213a676c0cd19d940d681a8ff499db33b4420882f22a24fb415e912aa7db4d347c78fa527da213a676c8410e06214415f80cd04fe4b4a966c841259a4b0c41f8e2b26da452a933d09124cd464e42384e10b163fcc8c94cab805202140544fbf90a209ec68b943d0066090489f8fbf195633b4943902705da429491953eda0663db2704d0331c11451e41f852f0b3235ec8a3527f9ab20afc26c80a69a93352421e53dfaa76394c0f99098a43b12cc42053f3808e2104a118850a577208c41a92ba9c6b1d943b78de4a25f03fc897537990860d348c04ec98ede3b22a78cd4529e154eea9d884902f254ec77254f9a4d653e26edcddb1e394a8606392a09f0b387c023937710a13bd60c1922ea94f3314a53544ba7de484ca25863b10664a4aa25d44b0c3605ec7ef93ef24264d241154fa79f4e3bd2a25d44b10ae4fbc90988331d09512e9c5921327de512c74293f990664fe2a25cfdf02f6435a94dc03720664602a1dcecd01f250ea9f7d3ef108620cc949538d813e4e329f7c56f27de4a6c13f884128963b347c2937926e638d27c2cf8524264fcca2593b51082487441f848925ee3f742b793ef253609fc9ef884510864a4c766927f01c64fb43068df2a4ff3e1490993b51082122497b8fdd24fe210c978856f1d9a3af483c860d27d93af60c281b4a7db0d5c1a684bd27da378c42c83811d7a3c14652918b20121ebc3ee926ca7df15bc7668f1b109d4f7e2b78ecd1e36213c909856f1f0a210c9f992930b5e512c9788ecd253609fc9ef885927de443c9b881ad276a49fa887c56f04fe2104421929328963b349b99379221d4f7e2b78843252616bc420944b25e23e14766921328121ec49ef9373293d4a6ea25921d253620fa9f9d2f1270e4fcca25856f1d9a484c420942f1dae542c71a542f90824bc49c393f328963e14421856f1d9a484c9b98851285e38ac25d9483096620fc6998313061e5092a25c841289648767669407243a210c01580f31e7e3b34a039033288e01bc97893f3251a49ac0da8845217e06f444580aaa89720fca258851282e42549f893e50e063b342b788431e36213c23d8357069a381c819885109124bc47c285690ada484c93f8f93229612f46e2915d05161a1c90f8f7925d2211ca3f88451be241ec0c18d15257a40041ee94309b8b3e149098f931d9a15bc78d884f10a21904244865b22e236c49748d9f1b894f962b78ecd1e36512c84a9033107e213c428864109124bc47c285690ada484c89a93e50d0e555c7c992f7229612f46e28d9f1bc2487c6d88d57206215548a24dc59c0e40cc978917aaaaf15bc7668f1b109e20fca258851212a40cc70392f127ca19042448f852426544c6cf917aaa271bc441f8ed324da544a9f8ced510a1425642890951daa15bc7558842a12b20fc766856f1e364e54427541790a220fc766856f10863c6c4278f57243a4e54699521da70e4bc49f9544b907e512c90e8845282e21642b7827f1d9a210c78d884f25263e1490990950f5a1ebc9f88df326e64de4a8495571b8a1fe26f9d2f127e54fc69f891c92219425684a93f1239244329f8d26b04fe3e149099119062a4b4c16c82d524fe4ac284ac56f04fe210c97893df27954876a0b88590ade3b34421929325e2484c2d787b127be360c90e948d057a425290ed21d1085505e2b7827f10864a4c9788ecd24264fbc9f6941727e23cac6938df32a7e16bc666937326f234cc8c194212a62360c9d7921da43a0af49a94d83a7163b62a98c8430ade484c3dc8de10de654c2666d2f12066381c776544b8ade09fc421929325e23b34a2593ef27da505c9f88ccd0b5e4fcc2b7827f2796210a666c843199a2112a25d44b1b16360c42c856f10864a4c3d791b724263e14066940904fe)) (q (ReplayFast.packedGroup 6 0x2a0c86c8a749e371d143a18f1b109d49164208857106649144238517250e18ac30c8179269a14446ac953b27e23b9c4228cbd20ae20fc24493a9262a38ac0358f2b10a21c0c7118ebd2476171c2b2934125221edc96a8dc6a62b122442b88472a76210c9d480eb205e4c544278dbb261e1edc9a08efd1d8d415e94381791ab2215c4198ee7108a415c037927f251a40cca034cbd908632f4015885710824a1c0bc8d59106649147738845269a210c65e8035109e4c3c3db87b9004e00c407593f1108e20fca7e82bf1f4e0284946931520664f7c7b292d310a153f641f88410a2e05e46ac8ee7108a4fc40fe8f93108e1864419953b29fa4c549ef92d310a23b3c81b90b705e2053c9ae919b1d8a0e6c27a8d36a5a72104936870325124b4aa7ec83f26c2210428b8d591c5601ac03a938d1fea0a2c767885129c6122ca7e4cbd90824d34a9d884301d6145c94381791ab2215c41992451dce211442385112302543c8198e1f25024a3415f927f253202a4715828b197a01d47fa8ecf06362144a3491732122363c365911f109e1dd478d5245a50e05e46ac9282a5ab0afc96a52879082215c4199287269a186442c88470fbe491491881790a2e14446ac953b2056211475b947527ca33b4850876f0eca214493382dd1b0e3614a4e9095109d3ade42387df10ae54ec96a87ad1d6e213c93b9117264e3b144218e9b01d620fc91c91931fe64f3c6ca84bd1ae94c9e88b92551cb64c9a75bd4dd10854b567d7930f2066213c96a8eb6a057216494388470fbe05e49a68d5910ae20cc3d894b1205652347d7884f1d8a1e5c8199324a50f216442b8d59227e21143d88179269a20cca5b513f83da4fc2969c8412a761c0c24592daa4630afc42b8833269a216442082bb109e46e415781791ab23e9ca5892311db2211442190330f5e03ac7b2946f25364604428883f01421c0c24591171cb635dc25d926d1bf6410c7e751179d7a445c9f8548d90ae20cca468ebd057e4b4a676cced1d7a445c9f85267a4ce211a7dfc0ab111602baa5bd30f1f5e213c8198eb8a67f210c0758851267e3ae491094b702123efa7cac8511f2a44fc1399286a6b7210c0758e9b245e00ac03790bd0155435e02394baaa234e2c9615475a8ea4ed406682bd0e062144a349510a8eb33b442b5305a60a0562a21d53b106a49aca218f0b02f251d47ef90d6a65b49aca9d883528863c2ca3a85fb108e1444996885902f24d247c05443a4d620d476693ef108603aca21935b238a213c01a950ea6b74d6c38086f324d6210c0758ecd106a4324423952d108a40548fb85fb2716381c15e8ced1cd954b69ad94430e06214442180eb27de3b34a96883510864d6c379870121920d9c4278fd30a2249ac42394430e0651a4a9d80eb27de3b349c582bd22a637849d68fad204621647518fc529fe0334aa853ad86ce40cc42887d908061ebc3dc8d9f10b239c49d68ee12666450c81a828b22ba20fa8a9c84306b21444935870127de3b3441a84a922a6100c854933d09b542a642384e10e06214493585112a7642a46b484c72892216473891e91eaa353c1c3815ea67b4fbc76693612a1d3f4e7e986d722a74e2c42384e1095254ec7d6902310b24e0484987df249e4072864d44326b61c0c42893ef1d9a432442180eb22a60d3c1ac8d9aa2a7210c075918322a6373c4275153857e1b5c9c59153206e05646a0933ca1934d6c38188510e021bcc935884301d63b3428890c9108a4054aa19181006e136ca3791faaa87210c9f78ecd069e0d646cd50c9a6b61c0c428884301d64fbc76690c92a860d646cd5543a8864d6c3818851108603ac9f78ecd2a59510e9ad870310a21c04935953b108603ac2b9856b27de3b3428888351c3e21ec023883f09623eeca21954323be42a46cb8da31b3a13346d088451db2373c93588351b063c844238f7929fe51347d64f2190863b7c97f80a32301550e9ad953b0a22387c3818851008e20fc2588fbb24d620d476693ef0e02510c43d86f3108603ac8fe8de119ae211c6b584db1d4a0afc81b81410292498c42791c50dae19249c595431e42460c8a98d41229d510e023883f096221ec70f926b108603ac288847f006e510c94d884f1a764604940835b23fa453c42351df89b61b1c36291df10ad4d6ea9d884301d64fbc766883526b642d469b88511d8a4dec0ac535ba6b6211ca9d884301d64fbc766851126f2423c8a58e1f26da543c015883ea11f49ac42180eb27de3b3441a8e2b211e542c2589025086e471441f8e95109e00bc69d535ba4d654ec42180eb27de3b34288883526b652ac826908f2a1612d42588437238a20fc0ac884f1f0a00bc9679280a09b210c9f78ecd0a2254ec8a58e1f26da543c015883ea95754ec42180eb27de3b3441a90b51a6e2144762937b02b14de6421953b1fca387c9b6950f005620fa69ccd391ef9347e0b081470292050474a81591086347c9bc8e2729560f4465990492306213c13c88451a824134a58948b19a64b2a69dd1811a7638fa973c843108a4b9c6f18fef23d639040498d391e1d400697888451086060c80e52bd90563fb442b4d15908603ac76693ef230238fc69694eb1fdd41ee2f18840a43f21640fc817921ad37163c18f2b10a13e4e0ff80c927e1381e2bc92eaa7cb32944709078a7e305e41155281a502) (ReplayFast.packedGroup 6 0x40b40bc953b2432543c0ac80371d8a0e6c428946b2976213c41f86c31aaa1904a895219908254ec421902d01d620e49a6863b24320afc0bc80cd22b64cd442786c30dae1b2c74d92dd107e3c946c684ab26c6374c6bf83dd227e21644238ff526ee4bba6c6d34d02f236348fe9369108e07b494193929e4b2104066884301d60afc79280a9014e070c715807528b636349b4831b23ce354a99ac841019a210c81682bf2a764cd426a948722961c0c42853359d3640bc99a883f1c5649f44285187a0e242bc42c52198da21c5442780352292033470f92189ba7210471594831e2d53de42082bd246540b6421934d205a40cc1af93c0a05b21049a6902d29ee44ac9e054f7908240b4a7b912b10ad53de0bc884301d64204427874f108205e438194f6a5e744ac42054f5908203149f881f703fe211442c912b296140b6420884302f240b481994f528de20fc9798d590a2e14449e494dd109e401c145827f10a2122c3208dd323ba4b3471584bb25854b36420883f091635dc075929aa5e740b4819817929ea210ca9d92f3259953d64208843269a40b4819953b01d605e48c08035109e0e44a37883f1ce64e2c42b94f510661d2c3a29007079a3b64145949107b653bc9f791871c5612f40da9133225a3c7c42c8ff729621ebc31d8845286a35649cb51879082210c0bc937310a23ac42b09018a783215c4198fa4a05b4d34816938b10ae20cc7d2502da05a210c0bc953b259a4bcc1af8eeca59b03ac96652f39082210c0bc946f107e54ec25d92f327ea452c4288e1f28a140b6420902d109e0e440bc8d590a2e4f048c390c110a254cc88650c1909e210c9ac90c101d646028c3c843072205e496180eb23020284846885126b243029e0c84306be4912816c843006a0d8c0bc918101d6210a846c0cd22194ade0d681591c564ada942c14f23214bbe7678850a2b703349f84f818e062102a3fc6c328fd3b0606693f09b6b0a2c1c88ccb06be0f126dcd38b036d46b642085eb270e02a485d80a7223621142bc806f252246b42cc4fa7857a3e9a9dfc847277e210c6dc8db502ea396c428877d1d8a09fc7138ec0a77f4efc7c0884922b6210c6fe884725de03ac9428175211a34ec81684371d264fbc820528590823e046fe884301d64efc42b8849106654ec8ad92851e0a21447dc93c125e2461c42253c1908603ac42b8849106605d442493c1108d4bbe42093bf10ae3e044248833108e54ec8ad88431bfa4e1c07592ef250a3c144288fb902ea4f0671f8d3b1bc6366c9e08fdf24254bbe9df8f811092211c42180eb22b637f40ba902d27de37f44218d3b07224d1a816c8571092210c075953b1c7e3fbc42292f1277a20cc72253bf908605d49df4f7da7164f229dfd15b108603ac888508da11a210a7c0c8431f0205c48ad80eb22214196420817128ea34da846d08d01d634ec6f14f819086213c42b874b10ae211c0b880cd1f0244fc9a691509f0303347728f8120c944fe42b8faf019a44fc42287b11f0221628add15b277e4d3491f53bf908603ac423884f277e215c3a5915b006e37f4424938725e237cc80088451fde060c80b802b013e024c0508e2b107e3df43238ea322f61b4481684391f924bbc18a827f10a140b6420883f2a76210c0758dfd250a21440ba83932472412481685371c4d4efe8ad8847277e21249c3938b20014efe8ad934d277d456e427884722b621448278db7277f210c42480cd277d36de42180eb1b6e4734a9d8dfd27165264961908d27f2211403a809f0142378c962945d2306350489a545d90823b340b8945d200a145c30092df10b136de420884301d600dca418db7005605d4420883f0c8e48e48164db79b6a36dc859802b107d413e42788570e96211c421915b10a2413ca148dc301fa52cc6e582bf005600c4013883f0a6e3ddc987918b0f6221649508ea702ea40da753c1470276375c9f391ba9eef215c7bb885929623a9a6e5c8571b963e947bb8858a96703f442b874b1bfa36d46db88451fde52e4859802b107d52e64229017030652e404994972966216475192bd1f5d413e42788571b6a36e4015883f1dfa3b1471a877d1eca05d47134f77906621240b88f76a2b7210c8ad884902e2413c0668848a97321240b88e4b013e45428adc841109e18fc42180371bfa211c8ad8e931bc652e46e18dbf057e54ec0c5937d005620fc24585391e9e37c48468075013e4e2c42b86c30d961c0c420883f091637fc8b98db31b6250c46528681085e4ee26dfcdbf1b6a36dc94990b3005620fa949d08d2716215c4198fa4a973210442394b91c56520c6f8515b909e211c8ad92931082210c075802b256a20fc9b1938b10ae1dec77e5293908605d442080fd057e210c6fe8847069a460c6a0802b107e14dca9d9293226a20cc94283911a3d44d69c58416a2b7213c31f8843006e456c07e8dbf226a0a2c3478175069a460c69f94e6a2b7210431f94b91c56520c80f884525864e2c42b94f529621d2c42c915b02ea3b149a554b9a56a2102842c601210948469088d22a37f46fca5c50459a7638fc66d9044a42721249f792131c89528e0f693f09a47498c69194a2a053208c8144cbda97620fa773ce2b01593f6e7ed8e78996321249f78cb0a50f36240d6512b819a0af489554f9a9f2212286cd195269a18ea7a4cf491cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x211c41a912b24a9547e0b88ee4a65b21048fd80eb057a0334a0b884728f205c4772932d216a51d441a8e9b10a234dc92a883f1d8a2164739951f1fba01d403592dea82f2104a3c91fb02e203ac06694171dca4aec85a94751fa2419442890371d8a075c97f938b1efa3abc0d9547986be05c4a3c8ddd10a151e6075835f02e2460c420817106be51e46ac8de922a20af467891fb0a2253744278cb71f3a18b48da8d3f284e3aa4145912f19ce3e4c0f888591cc6211a673c84119ce216c9ae8ec5071a538c8cb8f90a25f3b544204ea99e263aa2678c279062e33c41e35427804e328c0544d3f9ab205c48a8862d1a7e3c4ca135479908247ec381835f2a7605c493e9479229620fc70f940f225e3b14a428f911a8203348a88d371066414a8fdcf6d02e23b927f2c6fb1081510ea9d914aa43b1c04420512ba2562102941c0cd02f217ec300884725062162789c84107223c4a785c8412a7649ac2888f0b27de53e431d93491fbe4fc2785c84124d654ec7858843243a03aca2188570a223f948fd885121ae20fc2588f83006e028c26d92c31b06368c91c8cd69f0749aca9d8f0b108603aca2188571fca46048198fa4a3f7510c42b926b2a763c2c7f2884301d647ec8c090331f4947ee420802b23f62104a9d85111f0648749358037014600ac26d92c3107e359c6c192091b463b4a7f2c841108603aca9d851109aa1b5c36386cf109e00d475c835b06a2543c70f914b23fa211c6cd870310a1510e90e953b24d63c2c9c5884306be03ac8c080a325854876420921d24d617ac7858f1328863f9469b8e1f0ac605640758842a887210490e870310a2510c13f8f131f5249ac2f58f0b078a40cc71d835f10853a7e0f68ec09f533ea442b8e9f1ef93ea636b884f108248747d48f13235e210a7d4d44310814876420926b0bd63c2c421921d0a22512c0759081109e3db48cc83911f520d7c88880a3014a21042f59491226a06dc0ac938128b653cc4234fa9908217ac421926b01d614447b691991e16487442b930f0dae3a8c7d290332536460426d809d0b3a368c7d485991cae335a785c8411d9a05e47855211908600d484b907d242221127b6c3911eda48cc42181791c22503c428949105ba3522708c84110863844919902d1eda3d64a9d915b019a3634a44851729b95226421915b205a0afc9198035019a54ec7b68f59072238446c680a9199e394c8fc883302f2452ca4494690e2a4f0c0758277050e33226c6c8411ca6144436786c71b1938468168f6d24660afc42194911c213d66420884302f212ec41f80ed21b948ce4208f6d205a0afc42192331eb20e4492e884324324234a9d934d01d605e49aa914b1c3e4fe40ac93ef0c754d5642081790e0651d49aa8850a11b4e2c92e4f59a4ba210c1af8841205a0afc0bc8f590a2e51bc41f8841109e423467f4f5990823d6428b884f205a0afc92e884302f235646da93f10a220e4490c8f6d2a764d149aa835f196e09e4428946f215a503c41f80eb26ce19048c092711aee3a947ab8fe326ba0f4ca7a81f127921fcc8b993192a893d664208517109e40b415f925d108605e46ac8db50a220d7c4208843205a05e4a37883f27e23db415f80eb230249c48c18031211a21447588f5728d23d6481e8ca92a49497642783911082210c42b902d10663db415f80cd21761b2c36188dd24324d340bc953b01d644fc42392450c7647f49f7925c9f632104a3482dd1f6245caa07d40f10814866729915a9edb3db490c8e5322b53db6819902d1eda213c46e8857271642c290cc843205a0afc90c885727164e7a90cc84301d640b4a9d9219072232e40bc934d1086340c0ac8e1f057e420442786c30dae033436586d125ba49c49f892851dce3632681d3ef106618ea65cc8412432210c075902d057e4d340bc953b1ab2145c288862d27e253748868e9b25ba49c44278851107e32e46818ce325e64e5471452f3908203ac4288cb90d961b0c15f8d591d3602a4a3d93b71c5640642a88dad09ea1fd4979913f232136b641f88510c8237fc6d693e299c70afc6ac8cb71d3620fca6e884f221a214432086cb0d860e440759041250a338ca3d93b71bfe40c47158dad9b6245ca681c841108640b415f8d590a2e144465b8e9b107e5374427910d10a219040758cb90d961b0c0bc927127e218b41c8953b1a0602a4a3d93b71c5640642b0904119c637fc8b98db31b5a424484e88469a07210481682bf1ab2210c28892190a2e03ac0bc927125ba4fc41c893a9250938a6714909a996f00c41449298a50b5474820815919524a140188cb725314a16667935d2a4609e4714c2db1c5148664208843205a0afc90c8d590a2e1444942884f1eda0f0c6815285908205e442180eb205a0afc90c8d590a223a6c41f936d0a2e20e49a6953b0d861b2c1c88ccb250a4b6c94194a310b221143d88f1722e63acc6b88d6d1ace479a78bc841205a0afc4218e9b107e03ac9a68e2b26c63c5c6bf52db9082356474d883f01d64b749f8884721224b6c8b98dfb1c564d8c78b80ad036a0f740dd912d1bbe211478e8ddb233634249488daf1fe63b3c8348de50ee22142942c84102f251d2671c84119c63564a3484f50fea548c0a39284a433210441c884301d64d340bc8f992432387c9b6950f005620fa90cc841269a20e47cc884301d6) (ReplayFast.packedGroup 6 0x51a416e82d705b6214494390d91ab24b74a1e95272562377c7158df9203215849448daca50f51a442192f1108a4e1ca9d8fdf0c1e4a1c6c483db085e06d4821941b29b14edea348d1310ae20cc785953b27de4d2474d883f10a203ac9b680ad276e38ac8528f6f1bf215849448dac998b344c66282bf278133161c880eb1a2647e442793c12a9735648fd927128f7344c42b91fb28f61b0c6ac954aa8f70afc6ac806b25ba51eca488cc5036d552e82081591952547415f8e9b107e4434428864126da32dc68988570d9654ecaa5884529622164aaa8f3d27ce216c18d831728d20b6c14591711bbe020c05693b71c5637fc6d88fb0aa970afc65b954b260e0c54a229504aa9732dcaa593611d3620fc88688510c824db41458279204e02b471594451aee3a9418d94691b9e3ec2aa5c0a92a964a62755cd1310ae20cc0ba90332a22487c42b80eb2536501c8c08eb9107e3ab442793731d5635c4428828b0c8244ec76c8d9f1da64622a27cfdf03061704a2794d5011647040ea860107ea2162a27c18301d6513c76f542d9bba50b288dcfdf2236211484b9085288d33ae42c83ad19d60f227bac83f0a723dd29c5d12b106e33c265ece1f26da32f2a16c7e520f1344e4218d1301d60d7c0ba91809a27344c89680eb265a0af4a16938b2a7600d4013802b109e20fc9b181751fda4af442c8f4f1f3a4fe47858cdf024e3df420b874f1d463504aae92c325ba01d496492df22a23f948539304aabb16643ec85310da240dc9828ecf19c2557266fcf4f257a21647f6817501d64e2c015883f26c600c40138d13225a0af4a16953b19be16648c18531069e0d6481b936b235632a492490b699bf4e2c7a793f91e164af442c8fed02ea344c075932d057a50b4a9d92c325ba01d404992c92332454481b918319be49327a7d2bd10b23fb4075938b005620fc9b18035109e4d8415e953b10a241943208d7725f23d3c75292c300d601d49c68ff505160c6ca3491731ad655141af8f7ca57b05d407592bd06be460a95ed32d2a764af4a168d131fee46648958fed02ea00d4427802b225a0af49c58127082e3a8c0df884522ea150429e8cdb1b6a443441f88511cb6538a66dcd13057a4e2c0938417037e2114896942d1d463fdc8ba853d0a82336c0ba802b107e00d4427938110a233fc7578e5b23de0a2c7585381a65a54ec95e942d1a263fdc8cc912b242639147f680eb271600ac41f9363004e44b415e8f9d1d9e4e0496292c2a70316647db90b29fdb3fb4015883f01d64e2c04f81ad2a764d8c689912d285a16642988097018e35640ba8035109e00c4013932d057a46647fb885925f221447ce903719be49347be874f27014936093924d1e614e06a9d9183082e3a8c6a093810fb2494442386d128d23a9aa22d445214a0ba4176885aa6074c0c8e5910e9a27344c42880eb1b7238aca9d806f107e41947a7938b27f23abc93e835f22e635647be94dd109e19040ba918126ce3c4c6bb8ea526b2373e6b59544a9bb3c2ca6e4d1381d636e4996938b27f2344c9f78dce9a2701d403582bd285a54ec9a48e85200a44ac9648fdf1d9e216483a86011a2649a26e7d38b27f203ac6dc806f107e01d40358e2b03664cb4a16953b1d9a40dc6e78ff5259246647ef913507ca0f9c9c090a5108e10a46cd927b073239cc7dd5135a65a54ec9c593f9285a466407582bd226a0d3c1ac8d9b108e400c6af8fc71f3d4b266ac912b25bd373e7ce80eb1b7201bc41f938b03663b346e7884f259240dc9fc8e2b265a50b4a9d88591c5a0d3c1ac8d9b108e3f142fe8f890fbe3a2c7bf90292322514c810902328f21f148c44e2d81d63b3481b938b27f237ac6dc807500d606cc15e84172302460c7518027013e350467093052492010c7678e2d1a0e46cca7f90a505aa346ca918f9aa58b03ac76690371bd60af4a16938b225a4b147be84172306341c9578ce1260a42940219444a58b03ac766903719be4b149268d471d6a531a678d53b1d9a05e4742523d908e487c91e515190924fbc742520da41a211aa3ad475108149de93b8840a9f353e4420536da6da2102739ce73108135fe6bf88409d933b244205395a72a2102887d10f10813f567ea884099ff33fc4205279a4f221029c2d385108135566aa8840a4f749ec42054d5a9aa2102862c84113d2431297cd2f91081424e8498840a8cb51944205563aac621027d9cfb3108146268c488409f9f3f3c42054e3a9c62102a11d42310814f664f493d8a99b27a4a665215a42a2102733c9e91ccd3b5676a8840a93f527c4205483a9062102a18d4311081516ea2d88409d633ac4420543fa87e210284cd09910814d8e9b18840a5af4b5c4205255a4aa2102915d22b108135de6bb8840a47348e4420526da4da210286ac9e921a942868508840a17742ec4205091a122210282ed05d1081429e8538840a15742ac4204f999f322102802d00510813dbe7b788409e033c044204f0d9e1a2102769ced3108137a638088409bbb1bcc4204eaf8e06210297fc6fb108141962458840a5771224420512b8a2e2102a0bc5011081547e28a8840a3f71444420547989ea210290fc4e9108154462708840a65b4cb40b88ee4a57f216466f92bf1bc645840a693e6a9ef05c4772932da65a38aca7b9510a65b4cb4422921f108251e48fd951f282e)) (q (ReplayFast.packedGroup 6 0x4a1c7e44cf7a25647ec6ac8cf726c235ac94c4cf7a256210c8fc884f1ab24434428864123f605d40758d1324e232dc74d8cf726da0e444198f6d1a1238ac0358ea51aee3ec418d83151fea09e442c8d6b01264ee40cf930f29623a8c7d08fdf19a6484c9ae4d6ba256210c8fc884f02ea03ac8c09033272a33127d8ce2b108605d41c8883301d644ac8fd8d592a760b5c7d88d6b276e50f48c088452066512c9f78cc4a76f03ac1c8912b02ea54ec7158fb105ae51a46ac910d23f2213c0499545276e0a2c8038cc49a1344ac6ac910d10a247ec421817501d6344c8fc884f1066029c0568d0924822114a2593ef198a40cca7794b1204a4be442c4d09a3f6344c6ac80ad014e44ac42191f9109e443442886411d3633dc075817526da20cca9d831b1a124ee4a48930f25ba377c7fa8dfb10b23e046bf87af251237fa9dcd12b1ab2443442893b9062a210c8fc884f0c8247ec0ba80eb24e23a6c9b6839126c635dc93b939528f654da67bc84301d605d49b6912b23f2213c1c891fb1ab233dc16d82b500ea3ca41ee9043062a3a6caa380a70c924d8c93b939510a20a2caa58d772a6d3bc67fa88590f623eba948cd1310ae4bc4421944b01d63b347049291215e2162948d29110864b0c03580751fea512c766884301d6344c7b692f12a763bc4a5b8fa71d463ecc8cc909728154a464218d131eda4bc4a9d80eb1de24a4442c4ef190ae3bc48578ecd1c114a46978953b108603ac7b6929107360e5c1c288511d5e3bdca50919919e24fd49de90b8a94321449788f0b1ab244aca508fa726864be47e14ef79d5e344c42b90a125e254ec42180eb1e163db49dd8ef71dae1f8c3f28d5922564fbc7048cbd25024be47d38f27268637dc8d65291a5e254ec68980eb25223db4a94884727763bdc2fd8ed70af241649f78fb51d7a45e40b085491c6941663fa947920b13ed67dc843c9e33379c9ec54ed812e53b478c541f906634da7e6ceaf10a24bfc13f9469108603ac42291bb1f9a21642fe8847203e3fa403a806b283e41d27e6ceaf10a2344c97f827f1e1651a442191bb19ea03aca47884f239249dc1c98175108a54ec7e691ed05d6429480f88471d5e21447828fb50b7a3f0495d907b0ac93f0641f802b1f824fcc98f8ff4a0f737746f4885720f64d0436193569d07210c76287771d0605d413f91ec99fb33ec67e92b8a0f74aec83d9242a89754eca258f6d1c89512e66092f11a26215ca2586010bf6425c9a84f1b90ae3c6c9474cc1a5e254ec86c92831d094d466ac935110b2211c6ac8fdf1e16344c42b92f11982558c88d831523ae0c649fb94a7198e06347468843015e35ec1d78027006232bc9f3511b9e160b6c88d80ad05fa4fdca05535190b23f7c7858d1310ae4bc4142884f261e3a8c83993511bda0bfc18082eb07764294056843d07ba446a722c84925e23912983c2e305d64f9c85280a7193a02b2995c3c926564c1c94c83af25fa4e34a68511daaaa54ec88e8285264620fc99583af25fa399491c8159108e32a4913912b1e8d489e18b929905ea489a6bdcfdf0bf6425c7cd544baa7644ac780928321b13f0e85280a6a9a302b40ac8c9d195232cc9f352eb908603ac8404f8d9a263e34a5888449f1b344c42b8833072654ec7c692eb270e4c3c3d694d1225a16442c781b700de01ac41f8e7310863f0ca258d7b208649d477e93cca9a34e1ca9d94d1036e38ac03792970b3153469f7953b030e3fdc0c190d920865342975d3ef1a26215c419953b25d606cc7f48ff11fee531c423944921b2171c2a9904328f254aa7c6cd1310ae20cc13f83932a7640440b08f8d107e387c9b18fdd278a37f43a58dbd25d606cc7f481ad23b63fdca638847247a51240a895111ae23e9494e809f1eb936f66898857278a1d2c808883f26c63e3470f88332a764e1c6de8f750a723bb4a99917d0d96551c8558598a78b0e4c0b08d1310ae20cc9e29387261e1eb477681b71dbe4832776cd1310ae20cc9c3930f1d4652c40d08eed2a7652049164eed9a26215c77686cb057e210c7c68e1f202220fc9b18fdd008a0e4c0b08ca910663c2ca9d9271221a3f3c6b890931c4e53ac09d942b20913bb642193871a26404441f93631f1a01141c981611952215c419827f1dda3e3c8199181241e0f2c8c1809f01423b8c6748fef28575114a1593e0a78b3e3470f8d13202220fc9b18fdd0726058442b883304fe54ec97581b31fd206b49e28ff7298e211c91e944902a254446b891b9253a027c80653c582c206cc7f4920da41a531a821c393225609fc8218d591a26215c16e910d278a46ec779884f1a32401c21e91c92661410e689883310ad33d6421817501d64bc442293872a763f7c3078cf5208638ac0378d89214a20fca348df926da3eec90e907d24024034423809f014217f47a3949310b148766d4921d245533d642180eb25e221149c38cf519fa3944a3881b5204a506c7fb88591e3e41d4a0054719ca233f467a860f108603aca47884f02ea54ec0378d89107e51a49da8fc9272a41d48dd50439fbe210c0ba80eb25e221149c39043036a4094a0d8ff727d641f4a385287a50e210c075817524d64e1c978884526b620fca47884f1be64fbca9d90d91ab24e5418a5287908603ac0ba926b270e4bc4422935b107e4db4a47884f1be64fbc68988572a76) (ReplayFast.packedGroup 6 0x524467e8e151d6a10647718d21225a50247fa9400a8130e44421936d1d9a4fbc8fc83db01d6344c96c94ef1c4e211c819904119ea213c42b953b281248f48cd91792a2220346b8917a9c2b21149f58e15201a067c0499496a5b34db49f78ecd108603ac1c881591c3e410467a884f23f20f6ca488d1310ae54ec42c882b29624b64422914f23060d34a6393eb1bc638ac0cf8d891f7634a66d495111a51531e1c888431d9a4fbc68980eb229e460c713885710b220ac75a94c71a41453e8fc93ef10862114689885710b220ac1c880eb1d9a0f6c0878fef229e3ad4a638d2099eb210c075948ea6db3db4a9d936d1d0a33d486c4e0b9c1621126a2cfdf1a8a41d4a78536d9a2620cc42b54099eda344c42b953b281217f496cc8470292348e42288470306348a8fccf6d1a26215ca9d8391108603ac0ba91f925b220fc9b69363288651a465f9387087a20cc93e8de923322144908827f109e401c7c6928110b247f4a948846997f47e442180eb25b220fc9b1817526da510c96181b3197e420403a884f28d24d8c7f2927d10a209fc7c68d5323754b6696c884302ea03ac8fc8f6d21ba01bc0db50dd9a26215c419953b270e344c86e884f10ae52f4987919922a250ec7518fdf1fee41ba8fcc84302ea344c42b902f106620fc037946f25b200ac81991f89a47211c7b68d1310ae54ec74b8e2b00ea01bc41f902f26da210c69190d923324fbc9c3900107b634e46938d9b085a4d1a691cd13108a348c42788431d2e38ac42b806f107e40bca9d936d1f7601d44238fdf29aa513c67c81031ae634e47518fe9270e4c3a690cd1310ae3a5c037883f205e34846928d1310ae3a5c037883f205e38ac9b694432a763eec421954f203a4e1c9258eab2501553eaa78d131d2e38ac42b806f107e40bca9d936d1f765444a218da91c0246049da8d71291e213a9dacd131d2e38ac42b806f107e40bc9b6944326e24ed47e4554f9a263a5c715885700de20fc817953b26da3eeca8894431b5251a4035807527de4364aa78fdf10b2380495391812066455c8bd8ea31f42025404892ff1e79455e6898857057e35c48ab884f050a4682692c3851a4a211c74a84231961380642188451a2603ac42b88331d2e024c01a884f00de20fc8178e2b26da510ca9d8fbb1b5235c47b491830212028404f802700624d841c294691c0245ec7518fa11fbe43649f78161029a4ed4a914e019c0220fc9b68e0923ba35dc9b988509ed340cc0938f689a730f6c42180eb1d2e378c69c80931a7534a6422884301d63a5c42b8d29020639f48258e3f109e40cc0498d711ed132c67b6953b27de32c486c8fdf244534e61ed8843108a412c7f78d389b37211c69381411b3645947918850a447211491192e6a403210c0759200aa9f344c42b882b2a763db4a04884301d64364a5e92019fbe17f47fb88471d2e407490083db2a9e4b9a848d4450639378642387df0bfa344c42b88332a76398c92a93851e0a378442892ff21223584849931926363c742a98dd5225a35e42c3922f1d7a20fc764827f1e8e3a3c6be862b2396210a7a3d29d1ab23d1a6becdd50aa654ec74791991afa547ca0b8dc3251639648784dc39b8637048ac4ec99d92470a6f0d385285a378275ec845108603ac42385fd1a26215c4198f0b2a763af486c8e711d9a4e1c7a3883f00de48bc0159321217a3efa7a3d53b0bfa344c42b883321b24fbc766884301d6472c65e8f471f91472e3ef92551e0a472c9254ebd908e1f7c850d12b1ab2210c6898857106654ec0ba8f2b10a23abc6e490a11d7a33dc6e2883f1f9251bc8198cc49ce346647388ec09d1f54ec80292450c7547e693f91f8a05f210c075883319ee40bc0358e8f108a4bc4a258ecd1c1241fc9988ef305ae4a4283fcd13108620cc67b902f00ea01ac747884501d6512c7668e0920fe213c778946905ba1e946aa4ef1a5e23bc47d9507f9a2633dc42180eb10663a3c422944b1d9a38249b6861327de4bc4817806b00ea38ac89591fb1ab254ec15d803520fe452475c9271015234ec1ad918728d20b7416b8851214a4a64047808305160a1c13b91ab22e605847628385208a10d482e911f208e06cc6d8864b22ee54648bf51aba35651f28c3d2f1225635648c34e8fa05e01ac03780751c5633dc4218833225647ec6ac953b1d1e50f48e49527109e00d477d9071195602a467c885920ca3abc85091731f721f7c786884724f645940e18141029246faa93c843106633dca9d8d5923f640bc715806f00d650f48e48cff2256356413f8314a87b51a416e82d710a23bcca1e952720ca00d48b9884f199619046bb8dcf1d4932ae16b82bb1956210c428933f0736488413d816f1a2d3a3e817806b19ee20cc8958d591d1e493c7fb88591e5642844284e8f8306211c817806b00ea33dc4218833225647ec6ac87df239221647fa8f3d1d9e50f467f8e8ea49f060c423953b249e487ca889479225a45e467b8d131066210c0758f6d225647ec6ac91c921423af4428855305ba3f2480290951d9a213c938933ea05f3564895884323f640bc4278cf719fe20cc88691c9a25647247d351f9a70e3e9267bcd1319ee4a1c15f884301d605d49b691f9109e20cc7968dc72066401c94d940726e60a2c9ca885129c653bc72d83db26c635da943d12b239133de8958cf719ea))) (q (q (ReplayFast.packedGroup 6 0x50946c4518fa91e21248c78d371fa23b54428827f285e41e44248d131d8a4fbc8028fdf10864bac42783c5261e0d5c75190771bea382c78d9274a31f51a476a885104fe463c7d393fd108640cc9e5518f90924fbc8c7953b1e023b54428827f22a2356418a518f9092344c42b52a9a5524b444224eada0663ab43a7918f014e02a468590a4a91f05d44214c9fa306327c8c04fe99fd2523a9edc859273a4f6c8838b4503f23b02a47d48f108a210c013810d01d63cfaa47d48f109e344ca588d131e1637ec0438cfb19e6523c42c82af1cf251a47fa80a9004e210a7facff523f2215c978953b290252fca1790729cf337ec679885919f6523c6898ff51e160abc8fc8857010e4bc4427953b1cf23a8c7838fb3194e32846788cc101523d8ca408e87233a3ee4a849429237539e6689948f297f213c978930e9cc33984a668a4b218a297c53d94bf1cf2482a8ddc3bd237537ee6898dfb01d6210a6fdcdfb004e210a6fdcf0b1bf63efc6ac80af19463cfa7dfd2f11e1633c47df8ca31c7d37ee8528dfb00de20fc715885725e23e64a47884f2a763cac678927d198221449f7827f07260f14819947f2346361c4218f3f1c4e34ac4238e1f24853caea47884f1e5652c442c4f2b9ab23c2c9788f991e563b349389181057e40cc7d24f2ba25635640358f2b10a23abca9d8e2b00de20fc8329173248a429403a92f11d1e40247ef8847085249ec0d094249f333e646518c9d108603ac79f4f999086009c7cc92f1108a03ac0868f3e9f333e647158d13004e215c41c8f0b1f7d3e66689885710723c2c0138f991ab23e9c0544f999f3221140868d1310ae20e4678802701d638fa7cccd1310ae20e401391f91f3203ac0868f2f19813e66a47884f1a26215c41c80271f321d3ca3f8cf12a7642d4075885119824fbc797811525064eec7b98846a50754ec941950f22ee429c6f490aa9ee7344c42b883919e2009c7b991811a7640dc1ab8e929f33215c41c8cf101d63e642ce94b69f3333c4a9d91991f32543ca3a90a6a83f3abc72d941e9e6b3cd48e888589b6736cc8a6548f908603aca474fe99a2620cc42b5425908605d4075912b1a2647e4a128fe9057e446405092cf27813fa642180eb02ea344c42b91f910665094037883f247238ac789948f109e3564a9d8fe923024d8493b8f65078a41e48b9928910a20a2c6d986411aee37fc6c595449fd3509403580751a26215c8fc88331e1601bc715884301d6523c427912b1ab254ec1a683571fd206cc71e83e31c3a05d441f92391e2649dc65b942f1a6e45cc9448dc510b249544238e93286137167958dc502c205646548e429fd3210c1ab90331a26215c8fc88331e1605d40758d5924e25094037883f247201ac7158f13291e213c895953b033e49dc65b9079285e34dc8b98db31fd22164a8e8dc51d46389c8bd9565108d3fa6689885723f220cca589255108a3fa442354259a26215c8fc88331e263c2c42180eb291e213c0ba912b1ab206b40da9425107e44b496e80ad014e49c4018950d1a5a52e49788845203e07044238f1324ee50bc69b92552a3952e66ac8d1310ae47e44198f0b2256210c07581ad284a44b40538175291e213c78981b5107e02b493880312a1a049c696903325ba4c3c75194b910b2428493b8fb92a3a34daa5ccd1310ae47e4419928101d652c4a5c8de0aa3b0d340ba80eb10b237140b0951d257d543668988571066460c0de884525e252c498788591d460f141e6950d272a52d46688ccf1d0d44b6689884301d606d489681ad10ae47e44198175057e44649b893f723064cc4422901f0372211c689885723f220cc78981751eca0f14a8688510602398c74353319a26215c419884301d605d415f93712302009c0188dc727ee4cc4a47884f261e20fc78994b10f7221641e28f65079a5434145939506022144a7194b51d0e502c72d820d213249b49665425908605d4a128d5d28de507442251f99a26215c8fc88431a4635648fd902f106620fc037802b284a49fc0ba928726e251ba691cd2327d6487c65e53eba7d60e1442180eb26da3ad4a218e97225a34548fc949129de3db41ee8cf5109e53044228cfd27de3b34a9d919b2402351265eccbd1a26215ca778839108603ac67a884f26da4fac1c28d151a46510c74b8eb5225a54eca8890950c1a1fd48bc4cbd9eda344c42b94ef10723c2c8fc949107ba210c0758cf5109e5304422936d27de3b346919443197a1d3c2b585732a7645343d48fd5107e4d6c4459320a7d7210c07594431eda47e4a4883dd19ea213ca7794c1108a4db476683db27d5510e6918f6d23f252441ee884301d633d442794ef2982344c9b693ef1d9a215c41c8cbd2a7638ac0cf94431f7634846948d389a2b348c7b691f929220f7442180eb19ea213ca7794c1108a344c9b693ef1d9a215c41c8cbd07b654ec0c18ef5202e3454690883f1c56024c82494431f763da46d48d258d861b2c9214d239eda47e4a4883dd108603ac67a884f29de53044228d1310ae20e49b68ecd07b6211c69181831a4a405aa60cd1310ae20e4a9d92f1296253048cc930f10b2211c7ef9097239a4c32a77d36d27de3b3442180eb23f20f6c7b68d1310ae54ec1c894ef1c4e211c96c883329814b6668988571066211496c936d27de3b3442180eb072241048fc83dd07b6) (ReplayFast.packedGroup 6 0x213ca14932aa0234d6c4238cb31f5e3a8c42b87b1108a060c83c90111bd6210a83cc845010208147d0501199663ebc91f88491e264d6c42393a92a764044802880b1b9241e4a348f8ca023215c6598faf0f5a3f3c9d4935b108e404441f8fa5247e2124789953b19de202c3ed919910864baca1280eb1c4e213c8598e731b4a33546b84cefa47e4ea49ad88471e262124a9d8dc920f251a47c6d0111caa09fc42192eb01d6389c4278f8d079633bc9944d5999663ebc75192811f4a4d6c42393a918ea215c91f88491fd22d147898f0b13762a0c90d8e1b1cd22c3ca9d8c7f1ab247fc06580c7269252048cc9411184650fc4288bb72066213c36594651c2653348088ea720f237746b892a91c1e435470b8a611c3229ec7ed8a7515be41b48718adb1c0643bc8688e0d21ce3c1463094b510b243d43d8881110263fdc82f88451c82316460c884314ae43848f98109258e399a782d23f26b64ea44238cb325023e946ac953b269250fc4288f1310923ebc8ff80cb018e4664a088ea70f4a3c12753d011107e3fa44058859108603ac0ac81611ce63a9c6ee8db29d4f20fc936945b1d4d52d613f94b5079150fe789953b1d5e3724a1f914d25ee3eac8a55033aa7648fc42491ff25d532ce421817510ae03ac659903325363824a038eb92302213c3a29482996732cca8b8857247e21247f48f131e1654ec9c591ff19e205bca1294230e9e21444278ead04f60b5468b831c9967545ca9d93a901d640cc9ad884710ae48fc4248fe91e263c2c70481591d7205848c09425109e04ec0a38cb323323a149878ea3256e54347258e2b013e5114a2d831a9c973fa40568e4b2ace3fdc675550d9d72213ca03883f23023fa4049950d25854ade9d48f1302b246046598f0b1d72213ca03883f247e2124a128fe92a764bfca089303256e02b4a86d50d1c95545e0759033247e212415f95171f4e371c94d940723020284a4192c3282644b2a41d3a92a7603ac789923f1092056470f88572906451ca0f885104fe0f1291fd23f26b6211c06693f103e6216474f88451ca60a144278d132961394ea9d80cd27524d6c4238e5302f23c4c9a68ed520720f146978e1f1ff2452c68992449ff33c4c0bc8e53078a40cc9a6935b108e03349f881f310b23f3c7fc883f28ea49b27fcd35b108e05e49d48e531e2640e41e28d2f20664d347fc886d0282475489f52e9a5d251d668992809ca74d349ad8847019a4fc40f988591ca63a7c42294751a6e4cb4857879f1d1d4cb69968842a8eb05e4a3a4f0ba6b6211c785884924f253dc42281ed22aa05c442154f78b62210ca7b8856a4f354ec93c8f0b1dc9504697f8307282241e2873d0e72212515c5c2535ba91e4d6a7adc8431eb641229add23f26b642549d48f13108603ac0ac8cb51ab254ec7f48d13290203349a492eb018e3f148cc884f10b24c3ca5a8ea31d1a3e7c7dc83051e0a1e941e4535b90864d6c42b900b265a21229add3a91dca4bac785938725e2213c422935b1aba20fc8c7912b284a33fc13f929ca31f4ea477292f1108a4d6c8c79255285e460c689953b25d6213c789884301d6056470f942d1e164e1c6ae883f2aca45ec75193e917164d345a28a8325ae384ca668a571cd63d9c5668add1cd22b9c77490ed1c0647cc5258a5f14f63d2456c8f3b21d2383488489bb25a239848d48de727b243148368ad5220a43f488392171b1232a40da8031217d4d6e9d492eb17163b949a68b4515064b5c70994cd14ae39ac7b39387159a2b7473492f115ce3ba48768e03108621148f98a4b14be29ec7a48ad91e7643a470691091e1626ec9688e612352379c9ec90c520da2b5488290fd220e485c4278d1323063c4c07581591c3e50b4a9d8d590196031c445935b107e32a4692917a99534ea477292f1108a344c63a8fe91e26410407581591952387c75187c3270a3ee43ef8859296a45841789126a70b2e2c4278c7f20f23c149c292ff2496308c6c5939b1b3e1ebc79a915d0f464f6a8c1c84301d638249d48f13108603ac0ac90332082460c6708c9f195248dcab38279078948de9d48f13108603ac0ac91811966460c8208ca92a7648dc8c7938725e250bc92a9425108a21646c48e6f29be06d284ad3a91dca344c42b8f0b1fd23c4ca16884325d6463c0759041109e50bc69b925502b2387c65490951a6640cc3a78f649a67215ca16953b1f4a4ff4ab28d329ecb210c7b2946f10a24b4c41f509590b24c3c75188571e26362c94087b9212a50544228ce52aaa0a249f4885aa31f3abc428918f10924bfc9d4927704fe4a7293bceaf10a249dc7d393fd108640cc7b24ed59d5e3b54428518f9dca3abc428934d28ea3c4c76ad27704fe4ff481983c4a753210c9d48ed504fe21429d4d3a9231e523c91f934d265a527c15f93ed278240cc78983c4a753463ca3493a91a6d527e8c7949f2135463e76a88511092463ca7c946925fe446413f91ed1ab20c528f6c84923da4fbc3bb94f9231e4e1c978953b1f9a46528f6c849231e53e497f911928d24e1c42180eb25e221149f78fe9291e3b54428953b1e2609fc93b83c91ab247b406391951f9a216492b8fdf1fee53b480654f99092463c9788845270e53e49f7948f1daa2144a9d90791a6e3f442a98563203e211c8a088591d0632ec89585bf2299407e42180eb203e)) (q (ReplayFast.packedGroup 5 0x81471890f520be4c0c61194d31cbe410473f81d926de274478c5303a47e2124659884326b6211c9c380eb25e2211480b93031975446691f88491966210c9ad8847270e03ac9788845202e38ac77a883f1e2644647ee948f1ce544669d4935b247e21244238cb325e2210c9c3884501d6405c4288deb1fd23c4c88c9001285e51a413f81752082395487d813b21214006659923f10924d6c42392f110864e1c422818301d6405c03a885120023fa47899051244a3e6c09d81491a3a35cc8528ea307f237e47498d2d1a6a48fc4248fe91966210c9ad8847270e4ea407592f1108a405c0c19051027637ac0a394452232416c7e78e2b1dea20fc42b8f132a7609fc0ba9239240a382487d917b063a1b2ca34922b22e53476428884301d60b540598d1d1f2a05d469a8f5aa0b748fc5a2935b161e4ea454188472436386c4248cb3270e2b3456e92f115ce3ba48688e0d14ae210c42291f31d423c2c96889bb1cc246a497290c520da2b5488290ff220e485c5d78b831cd23d2c70190e701d6473480b807524ca38ac0c18c752a7631fc42c905b040e4a9c82f8cf9085249ec9718f9b22624f6468e8c2326de2e848e98ba9273a3a04a118bb71e6532ce9ad884727523c4c7858cb327fa3ebc7518d5928522144757942f10863e94820813b028e374474d88591d0e32dc9834e9b9e1632cc9fe8d5910863a6c41f953b28522144a118f1326b6211c9d481751c4e503c0758eaf1a6e37249408faf10ae48fc4248fcf0f5a202c93692e91cb64014a128da5228d37469d4935b108e3c4ca9d942910a2508c4219041028e04ec7858cb327fa356474d883f02ea389ca078fa501d63abc6e88faf10ae48fc4248fe91fbe4664a1290bb272221643d690b3203246029c8c20d272150a64218fa5275237ac91f88491fd23c4c9ad8847291e39540758161027632cc9fe8d5928524044a228ecea0234ea49ad8847291e3c4ca9d80eb02c205240a08f0b2022215c91f88491fbe498c9df919903ae3e9409d81591c3e32cc9fe8d591d3639547d78fe9015a551c0da8ccf2176375c8a391b110b20c54103918b108a1edc71a51b1aa7646c47db8de4a8533e949d4935b108e523c789953b01d605840a4813b1bd6395480894231ab232cc7d78ea327fa48fc4248fe9285242bc4229333030641e47d08e411bae022c7f7929f063a345ca228d7307be06da7d2cd5919663e9442b923f109248549818e90a85321649ad88472752523c78980eb02c205040a4813b1bd639546ac8cb327fa48fc4248fe924c6213ca1490b6a023523c13f8d5919664a047d28f0b27fa4ea442b923f10923c4c8088859223a) (ReplayFast.packedGroup 3 0x125b1a2647e442b8833247e21249ad88472a7632cc9c392f1108621140758ef5202e20fc71593a92846509493e53a9a47e2124659884326b6211c9c393a901d64bc442290171c563fa4789953b10a237ac90d942502ea389c8209451214e516c72a90fb230204ec97f944501420c6a90dd23f168a4d6c58793a91506211c90d8e1b109232cc9c38acd15ba4bc45738ee921a2383452b8843108a47cc7508f0b25a226ec73091a925ca43148368ad5220a43fc8839217175e2edc84488511bd6416c5c18e691e96380c87380eb239a405c03a926518ea3fa47898c7f237a44647ef8203040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2010000000000000000001000000000100020002000000001120200012000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2010000000000000000001000000000100020002000000001120200012000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2010000000000000000001000000000100020002000000001120200012000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 28, 45, 53, 56, 60, 97, 113, 128, 168, 244, 253] 0x2010000000000000000001000000000100020002000000001120200012000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
