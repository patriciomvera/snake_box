import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1b434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc05792f0)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdcdb2362)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcf597242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x129822)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1378be)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc758730c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd65a5348)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20230440841)) (.fork (leaf 0x15a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11b806)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc3d802fe)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x72064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3345688d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b268)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a432829) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x11e23445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x106605262)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11de34270)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19222424809)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x130830)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10c611266)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x125643484)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1b432845) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12689c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f44087d)) (.fork (leaf 0x12e25449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x19224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x120890)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x114e22442)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xe21b435865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21d432855) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb956b236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a844)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11f88e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe0dba24c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13583a)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd4da2246)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x15623c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x132834)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd3f8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5)) (.fork (leaf 0xfe1dc39837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf5de4258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1a432825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc157b2f4)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5602c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdd5b3364)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1a22c448889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x122894)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf616c1d81b)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc8589310)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c437831) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c416)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439855) (leaf 0x148860))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb8569236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x79072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c268)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61b435863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x107607262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12422)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda19422825) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x6604c)) (.fork (leaf 0x1021e43b839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x110e1a268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434865) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c336)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04262)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeb5cf252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xca58d240)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x1021f42e83d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12c828)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124e42274)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc6d8623e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc3382f) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12781e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd5da4246)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21a433865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x118e2a26c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xda1ac32863)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1a432845) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdd5b324a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1a228448889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x134838)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122814)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1298a2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac738e3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc7d8830e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021c43786d) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x141852))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba15426845)) (.fork (leaf 0x19a2744688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb7d68236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4581300)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x73066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2644a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11161b434)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x123816)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13623445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x106e06262)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xecdd2254)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12266)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf21dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x125e44274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1b432825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110619430)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a432849) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x15226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105603262)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeadce252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11c63126e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b435865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13a8c4)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc658523e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe0dba372)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1328b4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe75c738c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11862926c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdc5b124a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11d88a)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219422825) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5702e)) (.fork (leaf 0xee19c2b837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12681c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023e440879)) (.fork (leaf 0x340580a012223846010) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10fe18268)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a432829) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x15224444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120810)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe3dc024e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e2226a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12363f272)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2744a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x111e1c436)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61b43584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13623c45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10760740c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11f637270)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd260)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc2d853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10d613266)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c460881)) (.fork (leaf 0xfe1dc39857) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea19422825) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x110e1a432)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a432849) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd259d338)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x105e04406)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1388c0)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcad8e240)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c698b3)) (.fork (leaf 0xf61d439863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2744680d) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c8a8)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758723e)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb6d66234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xced96242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1035ff260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13783e)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdcdb224a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3648083b11f1702040744f89864e0c947744f8785f20bfc7764f859b5a36f279fcf3f17cd3e0e79f8be49f033cfc5f14f7f9e7e2f827becf3f17bd3c967928af89ef73c9457b4f799e4a2bd27bbcf2515e53dd67928af09e3b3c745754f739e3a2ba27b8cf1d15cd3dbe78e8ae49edb3c745714f0f9e1e2b327b5cf0f15953da67878ac89ecf3c3c5634f659e1e2b127b1cf3115793d8678d8a6c9ebf3c6c5354f5d9e3629a27adcf1b14cd3d667938a4a9e433c8451d4f579e4228e2791cf2314593c5e7918a2a9e5b28747968f17141d3d567968a0a9ea723ec3a54f5191fe15da7a7c5dd0e0d3d361968ee89e97243c2458f49850e0baa7a3c6250c4e2482713ce271dd13d16779859b0f5216427a1cbf917f63d06144890e9e7f2f6c77b8bdc9e7b2b3c3248ad09e771b8c37286e70dd23bbc79cc7930f2e248279bc199120d3cd6040807a9e6720d441b8eea9d1b24341658def05a53c4e5218a451e1b168c4844f0f95823bd45614f1d95be2b8478cc9070272194c4894f15959e252c5684f1195f62bf478fc16b120d3c965768efd15dd3cae5578aad150e251c5444f319e622a745554f319e623cac78d8a6f1e5229847928a511e42290478f8f111e2a3c6478e8f0f1e1a36ec6dc89d09e1b3c344ef4f0f9e1e27b278ecf1d13ed3c6678c8a049e2b3c5450a4f119e22289278fcf1f14653cae78d8f291e4e3c847918a83150a29cc5368a5d14be29545268a3b145a3cac78b8f13141a283c50489fd1d1a27ea795ca1d1e562862798cf1b1e523c9c54c8a9b150e2a247978a7f14da297c5258a43127a2912797ca89150e29c44a18a729e5b3cb44fc8ef113f53cb678989fc9e57180c4814f1b94c63bec5324f299e4e3c945274f279e4e3ca478d8f171e26287c5108a19141a283c50489fd1d1627ea794cf23145d3c9e7908a3c9e4b3c947918f1f14613c967908a3e9e47289c77c8a289e4328d47798a369e3f3c4478d8a229e233c547888a129e2b3c6478a8a029e333c7478c89f49e3b3c7478f8db91b6e273a78fcf0d13b93c7678789ea9e373c4478b8a109e233c547888a009e2b3c6478a89f29e333c6478d8db71b6a273278dcf0d13b53c6678789e89e2f3c4478989fe9e233c5478889f09e2b3c5478b8db51b66272a78bcf0d13b13c5678789e69e273c444f78f131e2a36c46d789c69e2b3c344ea4f139e1e278a788cf111e2636cc6d889c89e273c344eb4f1193ca3c3e47e89e09e1b23e44e94f0b8012262c0054f09801226240054f078012261c0054f05801226140054f03801225e40054f01801225840054eff800a24c40034efd800a24bc0034efb800a24b40034ef9800a24ac0034ef7800224a40014ef58002249c0014ef3800224940014ef18002248c0014eef91fe23ec48e4eed91fa23e448d4eeb91f623fc48c4ee991f223f448b4ee7801623dc0044ee591e6002a771c89d00153b86413800a9dbf1d8c0034edd8ec2001a76dc75f000d3b663ae80069daf1d6c0034ed58eb2001a769c757000d3b463aa80069d9f1d040014ecd8e7e000a765c73d00053b2639d80029d8f1cdc0054ec58cce001a761c665000d3b0633180069d7f19840034ebd8cbe001a75dc65d000d3ae632d80069d6f19640034eb58cae001a759c655000d3ac631e80029d5f18ec0014ead8b76001a755c5b9000d3aa62db80069d4f163c0014ea58b1a000a751c58b00053a862c480029d3f16140034e9d8b06001a74dc581000d3a662bf80069d2f15f40034e958af6001a749c55900053a462ab80029d1f15540014e8d8aa6000a745c55100053a26003854f00093a1e003854d00093a16003854b00093a0e003854900093a060038547000939fe0038545000939f60018543000139ee0018541000139e6001853f000139de001853d000139d6001853b000139ce0018539000139c60048537001539be0048535001539b629880089cd714b40044e698a1a0022733c4a70011399625280089cc7128c0044e618796002272fc3c9001139761e380089cb70f140044e598532001272bc2970009395614a80049ca70a4c0024e5185220012727c28f0009393614680049c970a2c0024e4984c20002723c25f0001391612e80009c87096c0004e4184b2000271fc255001138f612980089c77052c0024e398292001271bc147000938d60a280049c67050c0024e3182820012717c13f000938b609e80049c5704ec0024e29822e0002713c1150001389608980009c4704440004e21821e000270fc10d0001387608580009c3704240004e19820e000270bc1050001385605080049c27027c0024e11813a0012707c09b0009383604c80049c17025c0024e09812a0012703c0930009381604880049c07023c0024e0180f200026ffc077000137f603a80009bf701cc0004df980e200026fbc06f000137d603580049be701a40024df180ce00126f7c065000937b603180049bd701840024de980be00126f3c05d0009379602d80049bc701640024de1805e00026efc02d0001377601580009bb700a40004dd9804e00026ebc025000137560028023000d374e0028021000d3746002801f000d373e002801d000d3736002801b000d372e0028019000d372600080170005371e00080150005371600080130005370e000801100053706000800f000536fe000800d0005) (q (ReplayFast.packedGroup 6 0x3cc47938f291e362af455f8f2f1ec629cc5388aaf155a290c52280b50bce24027b1ca4b14be3d8c5398aaf14aa17dc4814f6394da296c5358a81152a2a745534f5f9ebe29ec7b18f2b15213d867b18f2b1ec22a545548f31157d3c567888b06a1af2c6c58c90d716123c5458550d79ed62b647b98f7b1e473c445824f6b9ed63c8c7908aa921ae3d8454b4f2395763c8454e8aa49e43435c5498a911e5e43667ae8a76a1af3d747af8a7c9ebb3d7486b90d91e423c8c86a8f2ca1b33c4c52450d7a182296286ac90f120e286402b8a16a1a72f347808bcea1a3301c77f8c08a19f30543b98c16a19b335c81b8cd8a19724446a8907f1aa5405e80b89109eb336747848d9ea19336947858da69ec33d7c5408f6121823ca452e4f5f9ebe43247898f58a193430452d4f1394862914789808512013c4657d8f11121619ec57e50c7825e069c0d050c5922a400c861cfdf11694306529904514a942fe5568aaf0c7218cc77750bd920e0664716819ca1773bec77650b9921a2044486856d0eca1e0a85bc2810562098a85ac0f51dd942ce77b82a504d2098a858c6d1121142be69784491a6142b62e085610ab542ae3d785990b2142a648488c70d99429e4848eb71d661b32852c6c91211428e0458eeca143245445a89bd11793d361948f4ca13f135c48a509d922a237441488b4a1370a1c21750998d16241278fcf1f0ce6242a84bc6171ddd3a3648682d31d1a244420d84131cae38d477650958be22402849c44108863bb2848c0a501523ba2847c3ef07da3ba2846c90f206e0bd2845c7910f363bba844cf870599421e27383d909b942164478893122209cc16550838fbe1f8c7775081922242041eb8878a10321e44178912a0ff11fc448890ca0fb048c7f5507b82a23ef283cc287121d41de489827f088241d621c894f0865408e18c9022a0e71ef42f187f4a0e31a6434a8920a0df1a5c34e8920a0db38b47764fdf8f7a3f7a835c7651dd5419e3dd9066a0d3243476690678eca1fda81ec5c5100140b62e587bd0fed4196485872f0d6e1c0275ec7150df93b463ed87d91ddd3fce3b3883510f540864a6819e9fbb216442f8920a0b7376c6eb905b1bde3f744838ddb006600e401b890d006a24146eb905b120640844808ff3111e37bc77c8ef11226243c7ec82ef09423d04768902f1d7a20ac775859712113b464898901121a204476889a30ca24194480890d1022244c4158857205a40f477750659dd6164c77787690f0a3b5c3c14ed192023b442cb89089da3244c480890d102240f47778ed120c720b44158eeaa0c30bbc487505f966e2d3281ecfef207a2402752c6190c3640ca82dc033120200d44828ff3006e2434408888f00723be4778905b121e0f0c1de89030b8a408475e87691d4941761e890309d4b1ff47528ecd1dd5416e48089051fe62434408888f120617142f687690c2a1e143c189b31ddd3b364868ecb1d9a1e0a802c8d320094166115890aa0af113448f5055920e3fdc4a78fb6a0a712641784ec19d822412828c9051d6a3b0436e504f9aca3c146b3504d92b608aa7fdc90b04963fea825cc9d06de327a824cd2f1a6221944338eeea08f0c6426b50458b6a240a821cc71190941066728f0319cd40e66c39038a07f0f64269502f9d863ad4817503d9d5240d281dc90b0ba21c02768ced1205a40ba80ad0151b2140e680a8d8ea06f0f0c48750358b8a17b2819c8d7119e2482818c4e709b540be4298912a05b243476d8edf0f013b464868ed11da61e02815c275122140a637286dea04f235c39888f49d7724143458ebb0d113b0e76189049d7b241433686410d113b067608ebd0d0d3ad675a8904a043408448050258b7e1642811c4e709a93afe29490109d873b0c75f8686a04320447f98feea03f17443fd4ffd920e3fdc7db901b0942253c489888f0ed23ff280ec34712ce0d2280dc90709223eda80ccd2f088a34c280bcd7b09da35f280acd8b1e0e3632809c7650f761d143a15007a00e240a75aceb31d6a1a1a808c8110b8a208c805500f8d7e1af4775500d9f5222d2805c7690ff13fe63dc8ff8a013194448950078c122664305500591b62482801c6bb0d723baa800cf3310f53fbe7f789009fff172c2f54ffd9052220a7fdc90b039a3f927fcc7b71dd53fde0d189069feb1b7c4d886d69fe71c744844ff19d5a3af47774fef8bd626642f44fed91a223644904feb882e259c20c4fe992021c547e74fe7845a242a7f2c22912153f8e21a896d086d3f8635b88df0da93f7e3dd8eea9fbb243c7ec896b05dd3f6e3b4887c9fb30bcc4874fd79e0e143a7eac23312153f4e26a89149fa31d243c14fcf920220442e885ea9f9b0a8c14e8ee89f972444209841b1c6a11047764f9b855a3e6a7e4c8e10da93f1e77a86af0c8a18fa7e2c137085d3f0e48a86af1f83231c45b4fbf9dea1914336863e9f7b08cc4ae822c9f770db41b48eec9f730dac27a835e9f6f06744834fb5918a22544784fb3922a230c4678faa9f631bb434b87389f5f1c5c38f89209f5b231c46483429f5722f448a4fa9906220cc7754fa789ce134a7d2c3d109b93e8e2f789009f3f1f547cf4fa1866e0ce47744f9f8fae3bba7cec5f312013e6e1538ee89f3313f427f86da9f2f14042684f958f3e1e8c7754f9389a23e4619983311dd13e3e191831f1dd1) (ReplayFast.packedGroup 6 0x336a923d04119d1491665a924399424906645923f98ee48f6633923b98a2442e61d8f43a19e309a7b3cbf71ecd3dbe5fa8f6e9ee32fcc7b850d197de3de2867cf7d219e43445f68f4317f943468688c0aa19f433c60c4f3f977a3cfa7c1cbbb1f053e065dc8f80a1a72ed47bf4f7da4723df48698bb322162f0a869d0d317a148e65ce9237970e48d65b8923396ba48c65a5922f966a3d965908f6d9e222c327bacab321813c468658f111eea3db45698ab11ec93c467888afea1972a7c7acca7515153d6e5048f5aa193281c7ad4f859f0a43247ac8da2a19343246d54f859f0a432c7ac8da0a19743246d4504fa09e358c8658d58a09f413c6b650d5a1aa35848658d56a1ab413c6b54f559eaa357c8658d549eab413c6b44f179e2e43346714f17a08233c27abcf57219a33827abd04119dd3c4e78990cd19b93c4e8208cea9ecf3d9c7898f4318093c4e8688c129ecf433c6104f6f9ede3d9c7a18c029ecf43446084f6fa19e307a7b8cf711ede3d0c6004f6fa1a2303a7b8d0cf18393de67bc8f711e862ffa7b8d0d118193de68678c1a9e7f3cfc7bc910b17953de68698bd89f073e0c7bc910b17913de68698bd69f033e047bc910b178d3de68698bd49eff3dfc7bc910b17893de68698bd29eef3ddc7bc8f6915ae3dc27bbcf11160543068608f771ede3d9c56a50c19e222c027adcf5b21823c4c7ab8f171eaa4352916c56f24573c844804f93922a13ec7c952299dea05940988118a44f3c2447850ff922613ec87f52259102126c48750b79dee42da911cef507aa047c08c5221a206242a855cef32155408e48a831909ce408c4ae84daa43f408c48a50ad9de242b290ecef3011a01ea83ec911088641f290dcef704d20f4c13152199de6020418d807aa42f3bd40b181330231485678588f4a0273bdc80952139de64092813cf0b204d4846140890ea41f245419a8f96a41b0d844b683629e8b178c3558f44a4173814709835ea4131fdc4cf87fea40f242c82c8955045d481648486d3132a1b42901cefd088604bc0d381230299480648a84d912ee13528ffc91509b6257426a4feb9fd624428fecefb014547ee26c8914a3f3134448a51f789b624528fac42f122547ce3678908a3e31b3448451ef9e021ce28f6c68f120947ae77b8742a3d33c1444f51e7909e244a8f2c8511225478e78388eca3c3213448951df90aa244a8eecf090a5d476e0768900a3b317ac48051d78bd224028eac5ed1201474e380890aa3a31bf448551cf9df616f28e6cef704c5472e77c8586a3931e2c48651c78f1224328e2c4131221470e77a8118a3833c0c1e651bf9dfa19a28decef300f546ee0738900a37303c448051b781d224028dac0eb120146ce0778900a3630b2c48651af9de200c28d6c19f120d46ae164890ca3533bfc14d51a7883624428d2c4111221468e20b8910a3431054488519f883224428cec4311225466e21c8912a33310dc4895197886a244a8cacefd0299464e78284a8a323066c483518f830624128c6c17d1209462e77c806ca31305e4482518782fe24128c2c1811209460e77a863ea3033c0412b517f85da243a8bec2d3121945ee168890ca2f30b3448651778d0e24128bac68d120945ce3c0890ca2e31a24482516f8f0624328b6cf0911e145ae3c3890ca2d30bd4487516785d6243a8b2c8b91229458e45e8914a2c33c2c47a515f916a24528aec7031215456e3658908a2b322fc48a5157917624528aac8b71229454e2698914a2a308bc485514f8462242a7decfbd121545363078902a2973bcc2c851498c26240a8a3c609120545163088902a2871c1448551418c1a240a89fc6ff121544f637d890aa1b33c2c2994ff58dca3fd2790c04b009224342b989049ed33da47908ab715723cac4818a9d15422a3486c913b94e217845394f21953a3c82768cc9d1da2327a89cc17b120944de15882b71dd144d64898507122604dc84d513392021c3c2d08fa2a263241c0b281311e6d44be3fa89b70ff544b6483812d034e3fda895c3dd1dd144a66f98eeca24f22044dc8878a1ab435450d4f219e422a9280bd0171b01449680b8d7e9e273c4c52350c1a182295a891c8971101448648680451bea0b3288fc7851219447624a8485123d446e6ad889b1ab944666268301189d445e5c186eb1709445648486e50c8e1b4a759c9090dca1b4c75986dca227242449090f10dd21b3a888c81f1205443e40890670fee1dac7754e4f921a0b2c72782cca21b1dcc15987f6a2172f048708bbea2132e445c1895f1709441e167890ca20b2034403890d05420b2a881c5dd0df54406249890ea1ff0a1c21c50fd921a0b4c49a82cea1f7386470b8f36a1f309cc1a150f7862a0e741a550f58342241a879c133120d43c646288c3124143be48888c904e6104a876c915200a248446188baa1d7244413984e708253f262d98fc8a1d312440aa8466a1cf1db4872c5650f05438e33686751dd5438639a8902a1bf242c11d9058a1bb242c11d822b21b707540e98ee89e5b16cc3044f6385e2243a797c6770cf23baa78dc91107b211b42094f298866244a84dc49921353c9e778855a9e630d646444f5f9c5239247744f618c9e1b9436c4f0f8f521e947754f1d86d60d9c48f4f25989a0c446274f158ff226ec3fa50d7a1ae3c547928f1d1ed62b747878f611ebe))) (q (ReplayFast.packedGroup 6 0x4ece62b93b1985a31029d7cb310d262cca9d6c90502a24e7a9d5d1db236e482c6f58eeca75321d48aa53a7a3b637ac8db53a581060db480e53a3966206bc59953a1993a0dfc64f539f920a3bb4959939d80824c3a9cdc9131e5225ac8cc53999a1a348a9cbcf7b1ed14e5628484fb22ad4e4e5ad8b62a7233d041b25377a1c64dda9c7c83527114e364b69196a10732748418c9e9d6f1b6c75b86d4a717223c43d53898e9247aa9c3c49d120d4e1615a82af1dd14e0e0e481cb1dd14e06485823b02a23f9a9bfc9131a36406493f8d271a764d4a9becbe920562faa9bdccc7076e33229a8c43f26a14de611f8239123d4dde3209182a6d71b8c9b553759322471a98bc6e5262d4dce04285a1236d4dc65578aad01f203fc776536f849e125c86c536d8376464a9b5c6e912414da664a8caaa6cf01f48de5365995632fa9b1c1691fc94d8602a92cca6bf22244468920a6bb438c43d535b9e321b529accd1126af349c69d53559ab612746ae5353a50e493480a92511ef640e47b45351887a247a9a7c6e71ddd4d3637391cea67f4cfc489534b849e247a9a4c2b5055e436a9a3c88f223d4d1688f89b522d54d0e4478904a6831b9c36d533f887a121c8cc533d9dee3baa99dc597229545464858fe512a6454274fc56b223e3a7c84c53398e923a6a99bc55f1e4d4cd637286dc9d733b1475c86dc9d3745bc74d91c8a66715a430b9094a663240c30a85a922994cbe23790e8a65b16bc8a5532b8906119a994c901102e15b49934ff18c2e3fc2993c9010b421c748ec5325921608e41238fbc9d57456c75590b0a647240430a859d1f454c8605380ab1dd14c7e38693010e0d4c767088e0d23654c6e4868471008e46c296ad2d521e94c6627d850922bd4c5e32786dca62b073497553138fa20d6a988c88711054b6627392d8a61f24148c68949231d4c36138836906954c2e0818101123d4c2689e89a523a54c1e2b18f26a60b056c7745303a08a451a980c66f0cd63baa97fc5651e4d4bf61ea83d31dd14bee41c891507d620bc48952f98266470a97bd17912ca45ea814c64f20514bd638692f38ce21c1a8a1c16902aa24143868f1f22854bc62d386e725df1b7c4d186daa5db4aa42739156a5d702b495552e99bda37c48d952e78a02142c8af52e5836206dc7dd52e3839248a2970c3cf12214b7e25a92d8a5bb3c3448052dba1c2092c8e95021920e40847db52d9a5524552895c3db22554b5e46f8912a5ab0924128891ea5a74af4959808320394b4682285af06bd4b3e13391cca59b00ec0558153235d417682e8914a597048c8c252c9922a14048fc92c783a2073c77452c5921a00fc95852c384d64732960d0e1049644f295fc72b0e12474a95ec1a703563eea95dc15102ae44f295cc23b048a474a95bc13123854ad61f483e71dd146268c4895122714ace0d381ab1dd94ac6486827308fa46c2957c3e1255b139c26e52ab849608ec0a88234a0eb41d448952a989da2442953c5d522954a963528908a5471dc43fa52a18766204c486529f901a201c405890d120211c40239178a53b412c655529b8f220c044864fb5922610fc279919a9e13203c784871f1f694a6648091b9127646d294bc90101f24a5604191daa52734cc7aa52919a123492947cd091a3d3c4e67c8ccd1e254a366518cb6a51748ec649528998f2324a80bcc7919193d666298c689e23433c61e5231985230f2868cc291885434e86990d0a46f2e245cf523997122e927bed22f16e53de65af8b729eff2d7c5bc4f659eca2d327bacf751651442e5878b28a47b3dd45915247961e2c8a924d2451a6a492468e5245a19a492469050cda19a49149238cfaa19b43346855245a4863c4c9228ccea48749049218cb8a48348fc9208ca4a47f48ec91f8c8ea47748ec91e8c7aa4773d0c91d8c6a9e873d0c8858c549e87433c7a18c3ea19f433c7bf8f791efa2fc2867d0cf18553dfe91a8f7f24722eda91ad235246e2e8291ad233246a2e2a919d22f24662dd2917d22f24622d82917cf65245e2d3a7b2cf6d1eca2ce27b6cf751eda2c9279acef31b8a3e2479a4f759eea3c4458850cb9de6029404081cb00f53ec638b8f011f6140963dc85971de61ac42d790249ebb23bc2bc4f6b9ed63d72860cf6b154243048658ab49eeb3dac7ba8f591545413e8279016a49f493c80b5253a09e494a943d24f24a54a166968d40a50734ac6a052819a5a34fa93fcd2b1a7d49f66808d16a4f7340468a527999863c5a93bcc9b196149d664c8cb0a4e7326c6575271993232ba937cc71190d49b66398c84a4d7312462f526998963182933cf6718693cfe5d58f3ea4cb2eb479f526397022e52930cb7f1729497e5c08b96a4bb2d545b5525b96ae2db286bd0d71689496686b8b429ebb2a847ba4f6b9ed63d7453c4f6b94ea2a3a7c2cd951f093da66c98f849ee736546cc4f7b9b26366292bd25716593c8e92b8b2aa1af495c86b8b2e9eef3ddc5895257a4ae3c8c7bd8f731ed23dac56d52579eee2c5a92acf7716293e166cb8f84a02b362480a50179af2405a929cd77202d44966ba9124a4a335cc892504f9a9e413a927cd4d209d43566a590d4a49b352486a4f559a8e3d52925cd451ea9492668390cda48e33da78bccd51e2d3d5e6698f56a083334482090cd19bd41068208ceca48f49149238ccb219a) (q (ReplayFast.packedGroup 6 0x4b5aa78d0e10db953be02089009c7f38fc78e54eba9d653b68328902a9d7242c2ee8902a9d3423489794e78bba240a7f4c9010ada3fa2a72c11b1f7537ae6f88deb230d538e8e990e11fed538608f8910a9bf24043868713120a01048da54dd9bce43d2a6dc90523a6241c87081ab230e385c87a54d98e1a1c4c8c654d78246110c20e54d5824a2442a69c7c7010a0d1aa68c5e51fbd533e2f08902a99b472474d8edd1ddd532e2eb932ca993237c8af4e0ba36e382c8da532b88d24caaa0fc315015a0ef4a0f50978c2a425aa63cfad298b09cc48854c3921a09cc23691b0a98344e4719918ca97f240c8a08997228952f640887f8a9772434136917ca9730c5c14292cea96f396477654b5811a486281fc91509ce40faa59c057121d52c648085c71f45512e68d927f250e40546938d3b249a494481c944aa95f00fca56c15d2271403648a88df201952ae54e8f6aa9530d044b98342a94f241c09781a723594f5e488911b27ad3dde9aa8b1f120e241458593a31eee2c9c59d537fa2364dfa9a9d11b26a5493e88d924ea48b4dec79e944f26fa4d549225279a6f649e2789cf3d26f63c4a949d11b2525492e88d924aa19b4d5479e937b289e4df48668d24a0834dec8205255a6aa4952869d37d21a5433e9aa937d289e433c6214f71a6fa3dc27b7d37d1edd499e9be92669e474d5479154a5a6aa3dda7bad44f26aa3dd292bd35524ad48eea27937d26aa48ec6464f11a89e4d549be8f109efb4d54a278f7ca4674d54a279232a47f513c9be9355247d3d0ea27935526fa3d0c634523da89e4d5491e5235a6aa513c91a4f65a6aa513c7b24f6da6aa513c7b64f6ba6aa513c7b5522fa6aa513c9178b78a4bb496492e525ba4b2496a945d35526fa513c9455287a2364a1a827d11b209d494e88d9252a1ab446c86a524da236493293ecf3d24f949ee79e927a9eaf4dec7ab4f17a6f6331478b54a39e7a33f2a50cf3d19fd527e40c916ca93b44e46f69184a937058c0b38ee8a93309cc1ce83150685525e05780b122555256485914f128a3f52a49c16f02e23ba2a48c90508fa44e4023804d1fdd523e81b881f121e0a1c1ad548d920a08ec0af9138a91746cc49991daa9131eb43d78eeaa90f52047288eeca90b0c54a41cfbb203952061b9837b123d51fe48682ff008645eaa3ec2a505563ba2a3dc9150d6e23848af54798d6e4c62a3bc3a1203951d6557861d155951ce63a904b277551c6485816928df092c8a7546d8e3a45c2a35d44f26aa2c7c7b254699016173c3fb546785f60bf448f54659f0e09f48b45463900e1fdaa30c5750aba3c9aa2fc907049604dc87a545d9872243c62d8c5d28b744646208c231859516679e937b1a0a244461c890f185e310462e8c6f190232546558cbf1eae33fc68894551a1a33f48208cbb194e324463e8c6d28af315c62c9119184648c2a2ad11b1a524f549429253249a514e80a92512072512aa28c6d713521b52795c72f0d6a3caa9dac6a712114d76447935ca1af1b9c2d386d8a89340dc8b350c98e1a242292cd35524b2432458e8f5b2892435a864cf2321ad3d6e9d18b089e7b33cc97d8cf4a6ab24445678ad126aa3cf44845355824a241288dd11b12264d54483544fa89e3d6c91690c8a89f2414a278f5b276a24042b890c8a89f2434864804d1eb54dee6648cc726f651369f48900a897366c7c254499eee495aa23c5d70b5a452aa22ce051c06476aa0ac90b02ce241411d941527013b5e486856521ce3b5c88f5443922a237c4148faaa883057ca1fc48b08cd50f648080a9047600ec8db543b916222b48f0543980a2416c8d7509ba136244aa1bc91509f64172a1ac49d091a21f2a19c3ab076a247aa18c16902d621ea965c1a7259550be95083a1241150b648185d70b5a4522829c90f050e414aa15d3a5261a3bb2a14d0450b660d7aa13c8df10522302a12d037103e0d92a11c49d091a220aa10c7450e9e47aa76aced523bd507e1d08396a83b0a1c1de8364a837240ca0cc5d70bb63baaa0ac905282a00ec0c6930ea82f3bac83186511f7d505601d91aea827453474b9146a823245447091569e1b3c342d08348a81f23842848364a81b240430b85692666502e4c991d4a683169c9a054098c32186c4905333a6662402a03cf0d0b424072a02d05b009e46baa01c48d08cd50060cb819523314ffe48691c7239215c49fb9138a42716b490953fd92021c742b68feea7f721d48af53f9921a224488f53f7a0fe24429fac9050ada223c8718ebaa44f222c91353f384d64faa9f8d11f1dae45ba9f7c5710ada46bc0ae8904a7db241c02a8907093204dc0b38f36a7d70a0c8e653e990360ecc4865335807e46ba853c909214e4cd28e5d07123954f9e8498fe2a6cf02249b34ed59daa47829f1c4ef27c54f9637590c0a7c7137c26e53e18c42187c49053df91be4c5a9bad37523914f761838eeca7b713f426e53d9810e4d9a9b1c90b04964d8a9ebcd29250a4d4c9eacd3b1a7a406468c8d22a7a71d1c8f553d19a4634da9e7cb31037a2cca9e6c913025e110c7f153cb9e321b729e4d35109e610ea9e3cb1f248d4f1623c93bca7874d449e0c4e91fad4efe48486e70b3e43029dec4eb23b94eee63e93b99922329a860c90923e226848f94f2b8b5a1b527b5cf6b1e5643029dbc08325654ed68648f211eb5) (ReplayFast.packedGroup 6 0x5476a9184c70976131425885250a4e242ca7a950d1e3613243dd876520ce44bc40394dd2a264b74815951d11462444a6d8e4d2a3154768f589031e825092a8cd519221d548e293890b0bba240a78dc6ad121153f68159512aa1b149ca86552fa06e0d9297cc963068d543648589012a1a4be4480550d8e1e242297cc90b0ba241944815199922612348cc5529a9ea149429384b1098e54a445188b325f2244426384c9098a12c4293852529ea54a4a86952f121a5464482815b08de470c4828907024e467c8e28e531dda4acc0209186a5f34be448889011216047c4848e4d120a4b742d0940729fa0d144b1890ca5f3242c48088b125f224441398f1aa5f324344399506a9b709c4a895519916622c4a7a85250a4e12c426284bb0992131c484890b2a32536c97c92dd12161c342f1859b225e4c248e89513068e241c78f82712542470c3fb81270ee6548c77652f99f52244c97c8906aa3354642f1914b225e411481b85b106c15466a6d8fa912264be448354f7920e05948e18f192452242c7958902a5f3059497c54dda542201c1a354db92161794a8b552f916622c4451890b2a5e17942f18f32aa5f2434485952f2542201c1a392dd1c9a2442a97c7690fed3936484811f02422414386915aaa1b54a445994f50a4e12c426284bb098e54344858e4d0bba240a726ce4d10622444a8f82732a5d39364838e171c32242c489848d233247d471a8e4d1dda010ca6d930921c2537487d54db9c32242c48292b308e22424a6c94daaa1b54340b28906aa1b54a426284c92a1a20a448955298a4e242ca9485dd120553b647088c0aa53149ca948901121653b438789089d7b0d844b4835eaa5354a4a7a85250a4e12c426284bb098e3af4a7b95192a3a242448586ad1c323bd47ef90f3201e2414386864926122444870952b22b64b7413883471dda4a84a9087f6aa3b3af4a948ef51fbe149c26284c92a3a0594483551d92165434a888912aa431dcca90500f823e2442880d185293a41b2a8ccef52a523f7ca7a85270962131426484c72a26546488084c7096253d4a8995290a4a149c80794f71d7a1494a9494f50a4e12c426284bb098e54bca958908a01f2434485880720ce403ca8f8910a203241408f8910aa3354644845513869624ec1a2552b920e242c35686490e1a3bd47ef8e1722b6166c775876f0fee1f348f593912136243aa7bcebd1dea1494a948fdf29ea149c48584b1098a13242639037225e1fd43fd890d0ee64a84a7b952f26362414a9589090d5a1c343249512aa5754644845513a2b6166c3b78eeaaa3354648e18165120d53de293890b1dea54a47ef8ebd098a12ec26494f72a22544aa7bc5251dea54a47ef912f121a1fec950891108da09bc77680432112243a879c11d1221544e489812b2a2604ac8e18165120d3af6292952929ea149c25884c50976132426388a71d7a231c48454e99cae53a2864c2711dd93af677a8fdf2a62243489790371d7a54c4486912f206e242c3b2906725420d2c81591eb122209c488790c923a2241c78f9391122643cc246950d080e466275eceeb1d7a24ec95083450fee1dcc484890f12162444138910f26121c3487091d1120e3c7c248952129ee3bb275ec34725ba452c82285b106c14e463a99390a21f2444482815b08de047c7f591c31c623bb402091872566241aa94d4f51dea1494293890b0962131426484c71ce654a445388a51142443ca9488c71211443e8879531120239dc7398ebd120a11c4a95811f122154ae8778908a21f24343b5910f0fee2404950834b1212545c4888905023e09c40ad846f23863fac78c952b1c62477c776910100825274a8e94daaa6354bc13989109d7b242c9808ebcaa5353d4293890b098a12ec26484c712121ab4a8b890502b654a408f8910aa5354a4485552f87620d2aa8bce771ce6545c4855529a3863c64a9487b3115a54ac8f28f4106be240c8228907245254b639786d4aa5704cc4835529a3862304a798906aa4f4a843fb55258fc2478aa91d0e1206e5486487890700a612448308df52035547e4859509023e24242cd9517120954763898908aa371c3c2d091d8a5bb021496e551992165454a798906aa2f1c3498091d0aa2b1ab446388c0aa27244c71a9199091a241aa88c6b711be2302a87c6ad1211543687991c2a11324341509088aa1704cc8fa55098242047c48289090e1a1ab4a7fc8c722b5540677c8eeea9eb53d44838491121d540e3a991eaa9eb53d429385110a3613142649502a9d71c3448454f79212242c35694f7238638cca7593090bba240aa83c5d129df20443fb54e58e1e242270fc90d07624c6aa61c3b1298554163fa92a32a09540ea818165120d540ea818e1f1216470ca72890b29de1c3448454ef921619c48e886ad1211539648294e512121ab4a7781c5038e3c72a77c90b29d6474c38794ef29b1387e48589091c3e1c34a834e1f92161ab470f8e1706d22414a80871323a6438448392b3024e461ca7f8fb6aa0f242c33886b723a154163b7900eaa07242c2ee8902aa03387c70b949d230a38b47dd54f58a4e53d2a7fcde31f7553ae87090f4a9eb2424a7a890512161c34a7554fd92161c3435689011fd21744408859723a2419c98054fba542201c1a154f99dd63ea43a9876523d553de0938906a9eb11bc48854f38266)))) (q (q (ReplayFast.packedGroup 6 0x58fe2e18902ac7b4aa42569162ac77378c8c755278742549ab1cc5b3282558de1cb9635874a0e6c48f563392023ba49908f8aac6309e48e64fc5922613f47e2562f920e055479b562d8baa1764775562b835a06a448f56298b32452ab13c8cb23e5589644189a710f1588e489909b09320a1c4bd919cac4337946f89190ac3f436cacb91c2ac3b2c2c885890516762cf49d18b1d248d4136485904d1fcd3aae7878eaaac3723948b056198e923c3c8f5551f9dee39ec86d951f1229585eaf88fdf0fe95856870824b0db54bce39785c325e5584e797872f2c23170c383560fa5ba3e72b02ce772c0958362b391d4ab533aa4ad4560b9a6e4352b04c1b303763eeab03c7b3103e1fd2b02d0e32159580e81b881f1f764832b00cdf921f1497e397913ca4c7498c92f8b83170a2dec4af8b6eabff565c27391feabfb201c3d38800abf71dc443d4ea9a3aa3aa48ec55f9922a45544d89158abef17542ec8f32a4fb240c54e913b1ed53dc66268c4f22321e6448652d5920e0dac1b392bd25a95686ad08914a94324448d19185227237b48495279a4f2528278bcf17294149ee78b927a9f033e047b84f239e462cfa92bd25716815286a50927c9ecf52846895041a082328c65e52439e264df4a27935524853dbe7b7937d1ece30daafacf6f1865528e7b78c30a0834104a514f5799823d5aad5c0af2b5557ce2508906abe3178448155efabde24243928245120157be4828721121157b62ef8902abd724549da94c8abd344dc774912b2a55579e1de90372b9a240a9f9c2af063e4fcaa00c7a72a29537e38794deaa634aa4a9852cba59624129c6c913032a065c9c69400abcb0f4c9f9538f8ece4e3a98ac52926294afe95f890aabc71aac2cd92a6abc31ab448450319052245441790311221577e1e982852585439e873890c9e6b36fc79a558f9cfa563aa9dc3e72a75577615383e52971532e3da94caaa031144a8055db87b60c5c13590b6aa6b54d448555d98d4616542d2914aabaf072c057832d24394d169a2890ca78b0ebc9e255d587a60ca414290b2a6134c2448555d38d5219143359182a5ef4bdc4864f53a0563d4a885d25522155746870872f1f79573e18a83bd050e0d8aae6c80b0b8a1fea94ad2951201507618a941cab971dc43b78eeaab9323748ac55c7911e4fc2ae2c47908e6247aae1c8c722ad57064709156ab7f1ab48aa55bd922a149c8a955bb80aa459aadcc64522b556de65f8f569f87245441b8fc2ab6b4bec4149152ab67059cad8c055235d5046a088914ab5f2434447856d22dd50463d088c70d4a5042acfc7a12b3d56b697e93f31dd156ae0588ee8ab534fc477755a7815a03caad2c9150a52427aad1c8cd22d9564e47395931225567e799959eab43454c8de9596a7b707349ed559f918e53b635294ecab3b14a4aa0559bab1e3baaaccd1b3128246eaacbc3df07c23ba2acad2ad255e0f7c77450a5921242948ad559391d623848ff83d11229564605791bcab1f39e473a86a1282d563693c927aab171da448651b9807646e2ac4d5692ad6247aac3cf6d1eca417c9d18b1ca96752cc4835585994e560ea518cbb208156061509545221955fe598906f166555f659881bf166555ee4808fa3131a4252abcc72f0e0d55de950880b10220d04139890caaeb1ad43598eeaaae7374c6e89371120251d448155718e5e240aab7d13f135e47429b2cc9526ca3d5aab6d0192092244aab5cc4d2aca313aab4cc4f189a0c2c487556786160c3c48f5565861e243a946d28d1e25558e485876f0ee2557c77586b323a1558648f8489035a3edaaafc76f1e5d5576a83906b8ed641aaaadcd231a0a3432aacc91522a625d48fd50f3920e05a48795557aa7e3bac3b787f4a99f533c53994aaaa7b172c2cb86a32a7955560ac815d1dd1522ea458900a14b26a48525553a6a203dc07e9092aaa322c4904554f9caa3bb2aa6cb6f222e2ddc5c6546d920a15b4a365199922612348cb896d2331552e9269359a9424d62aa4cd3b2499551e89b82d71bfe4832863d0c7120d53be2e994eeaa8b201c4865543808206ac0c255418ffe266c3fa553f8f621ed4775553d8f6a16c48a5553b864a099c14e93eaa9ef05c46df82ad007a53daa9cc5dd2a6544265c9910916de2ddaa9bc3190a02421aa9ad14f12823f92a99c7b3103e44baa90c90f1ec625a4830552b85020c5c961500f92021c74a7554638f4e518aa7bcee9212246baa75c901102215b48ea4ec58f4e3aae40587f6aa3f1a9480650579a5e34c485790569e37241411d918ca2f32434883896322f1548e486846d211154366f78df3237543e69508811101643e44865529838a071c48f54d5a9aa192448254f58a4e242c25884c5098e53d4a94950d2a4624442368f1b2a3e047408f812112122414a98870d1d5642c4762950104e6469aa8fc4c52a46244423690eaaa03111422789131dda2194a804f1b8d5a242270cc3ad123d54c64639530a243393c8908eeca21f4a843fd551da9423442a91d50d29ea149c25884c7121a548ca8e910f1c2e38644858f1b12220474a8f811f29b624144838eed2612243c870805321e5443e486951d2a46131425885271216543478d952909922444887890b29d6242c8e893011e3e241ca7b94f32385443e482846f233e113c88750f389223cdaa8cd0451d79) (q (ReplayFast.packedGroup 6 0x5cde4149609108a21e2b9fd6592e7e5cdcb948904ae7b2424af68223040e089c10e80a50152240cb9a89112e765cf497e97392e3e41fca848906ae3f52a42059217120d5cf697e836d2e522444482811f29415ce697e89152ab2102cb638906ae770294054891125fa240c10e95ed2e7657b411380ad014a02a448892fd2e72240c10e890f2e7a5c7c486974112de46ac02389052e522422ba0d5ed044e02b448180a50152244497e9739043a5cf4b8f973f12115ceeb9d890921225ca4482811f242e241ab99c905008e5cbab8fd659122a13ecb8f573f921a46c4023972912095cf648897392bda240c3b987692362243402389052e522422b9cc0a501524bf410e82272e72102cb9e97390816029405492fd120602b410e95ed2e7e5cecb9b973312095cfe8489217120d5cf648a8f932d8e241ab9dc31720395ce605280a925fa240c056821d044e57b4aac83412e6e2414b99d72912115cde23e965912195426099921724465354a848909120a168438691bb1e4219c48b857359222241cb9a8317212204ccaf689030446087448492232e52241290dd64b10f55c76849843aae6b02b4b9a8915044602dc48180a5040e57b4b8e9659121a243c143921b122a596448697371221486e8488fcd24362442b8ed71d017202d480e8910ae6f5cbcb948908ae6b5c7405c80b5120602b405480a5043a089caf697352e6e4ad448396c70632241c09984fb2e661372b9bd0911f225cdc27d8f91050a5094b2c8f15121a1dcc90d8910ae6f40744885735a56a13ec18c91f8ae6713ec4878287093210ec2028910ae6340dc40f835cae5f241408f972d88fa44e2b95c31d0f4e0d22b94c72f2e4f1a7c97a57239c2637ccaa7571dae3a240caf6872f2e462422b92c3c121b15c8e34f92f4ae431234483571fa8c60c648fc4de5880a10eab8ec21304465c746f28df120a95c764828fbb120e431c24c890eae3738b479486b7284d38d671c8e35231d5c66486847d2355570e48a87a72b855c5eb8b89131b0623a46c257179b0614246c2525bae1a2d4c92d510996fa4422b04c9151052458a972d2e52c123c72b8ac4e7122a4aa496c89c522ad5c4e7d1898f1f395c460ab8906ae1f047c95b570d968e4ed45a4570b922a139c1909152ae13245419585012da14a6e626929b189d5b4648a96d123f15c1e6f88eecad6f348c65396b6ae0b011417f9178ae0709ccacb8dd923615c0665596d8adff547469356fd922a0f64b7dc9150a02487ab7ccfbb06895bdea04871b29d55bbe1d896eea60b058498256f5a46e434aa91c90d1dda010ca9156f3922209ccb79522da45a013448250cb811a0c6c86556f389ce469ab78c27322f95bbe02182d4addb405c94656eb86c624fc1b256e99f760c641a656e78246461ab72caaf155a18b43158920adc73baca9f91eaadc344ec4818a9d28ea3db2a55d4ab227744ec481567196ca2ddcb3850478a02411ab6fc8072dbb3c3c90456dba9463112b6cd5b72a955b5e3b3876d1dd55b5677496d3811a0d6ab68c97f213d5b3e35486ab1dd55b363f29580ab7b242c9da95bcad9716cc3e956c9ab560ef4b40550b92264ad4143950aad8f4ad490b56c58cee460ab61d0951f4655ec02695ef227152b6482803b29595b068019394ad7f3c8402391c69f97244477682711f955af66f9968ea19343247dd8eed212646a2b5dcf81171a2e8ab5cc3171dd138de71b8eecad6f560c68656b586b625cc1ae522ba38e4ffc9155159a2b2457ab59d4732b055ac608f91c4ad5f0d0c707834aad5b378c8c356ab826a488a7c0d6471f01490eb239242a1a7591c8694f83ac8e3e0a932d64724c93cfeb238f3e9e23591c7884f43ac8e3d0ab54c8e10d4a457a8acc9ad22b15a9e7768fbb04da0d22b52c5c510222002b51c9111dd2047cb4f56a18a0e022c1af569f92224bf48498feaad3b4b748a586b112115a6e7168e2b23095a667b393d71a0a3432b4bc90b04963f929dbc34b068e09b49db569592260a1c87f8e3123e95976408902d2cba1fdab49c4e523b95a46485852728e15a3e480804125315a3681b94252d0a553ab45c13708755a266fe8e0106b55a1ea598f36ad0b0d94704835aad0713ec2849162ad030e7418a8396a7df01549f7567f9fbe3bd4af4567d9202205c2b691d8a4db30b4623967b24d231bc9368c8124e23254ac68cab24fe56dc9ac9352acf7311ca2e4fc1922a1e9c7e05679922a1ecc8af56778b861c3c38353939722442488b9392a01313ec80456759fce4134a785471921651c44a09362ace72cc434d8b32ace32e3c5ac8f78acdf34e4682928eaa0334bc69888672a013c966268c4f1e4a4f728bad4191dd61dac3fe51eda3da26448ba54d5a9aa242298dd2a1100e4c6ab36ceff1ddd59ae71a91a6acd33c647e356538ee2594ab33c769100e4822b32cf191f7d598e35786b11dd5598668693d0acbf31348458c4eacbb173c7994e1987723862b2dc651230559663b49462acaf41fc23e958b10f5595635294269f8b3f1448956538bb6581ab28d5f308a622027e2c4991f89593e18e915eac9b4aa42739162ac9741fc48856498c5e18d48245647976257bc5d75257a4ae2c7c593564598ca0c7463155019a5e540469855f3abe6243a983c5cd260d590e48486ad118e1684a6a870f22b5590631186291ddd) (ReplayFast.packedGroup 6 0x511abd8cc9d193e5d0c1be83752a5146a617c91a8af5f1ad4909577baef634c28dfc6e5237d5eb6ac695b726a55eae82f8b64af53220cbd3d64b23895e9682f8f78af470c54bd0cfbb21455e7e6268c4f1ee21e54490579da4965e6e8929038af3330bc62057979ef25bd2732cc572e3631f2731ce631cca4612a2bd4572e355e5681988c0af27243c13d82f91fb14d6e5b2935aaf0b54746b89784a95f52bc482535b96de55345bb935aa1470d941b0827b21453e065d18f80af23417c5b28b76af1f0d94b4294b6af1b243402282ff220d5e2e543890112062a74a3a8f7caf13325493b929d2b1a5e1eadb927f2a3a5e166938d3b249a514abbfd77f12195e0e14091cca377240438791baaf035a147c353b3a7665c6abbfd17d126e45eabbed64b110548d691a90d2a6a749fca8e9357a6ae4d4abbdc44f08a23bb2bbccc7f1922412c653577784824632783c7090e2253644908f072c555dd68f991f12bde4d52bb9c6430c9a5b12bb8c1cf2e1d5dbe3239204aedb231cb2a576ba76a4bd44845769900e1da44005767919a232c49057658b5e578a788cf111e863d64bb1d11918455d8608f8910aa2b20a446e9514aebf48c47ac575d8e92540abadc7dd23c55d6635086a31dd55d5e48683a3236156fe48a88c72b7d5d565c186eb170938f67f28e3d20b15d4e48586710d5a4742ba8d5cb1d894f4e3a793d2a5e71adc979574f818a46c2ba6c9050ada223c75d4f9786563e5aba3c6b52e8d5d2e485867123a15d268709534a76730e4487890d184a44649d957478b6258a2b05d27f2a3a582aba2d0d528a55d060639740a72f413c8929396ae874e847768c9d06f2327aa2bcc39121e30bc6209456a2c320948b05741818a44e2b05cd271a1a34ec691960b28a5484e2cc9212aa13572c40f8800ae3f3bec777511d90e64552794d7131e523e8a7aac7230e322482abdd57b212a49262b89138a6fb4df4485537b9e223d6279ec11f2919490642e886312414d56a6a9184a89f173c2b191d8a6fb08dc123914e9e271a8c9095587a0964a329cbd01520724e5ab37cd191a4659ba928d251207144ee2e2881f0ff949b63ce881f2b9946ee2d09329237644e2b8bc5072c12244ab22d6452e2e49b2b4cd7172d315c36b86913b2b0d490eb22913b2e1a490ab23d64522765c34b238f1326fa513c9aa9241196d512eb8b944aa7af5c5c9eb5455ae2e5152a2cd7172c8a5162a35d70d227651aa9bfd71726fd4d4eb8b9352a48b5c3489d96452c8e491288dd6452e1a44ecb23911b26aa3cf49bd937d289e49247aa50cdac8a5c3489d964721993d66b228f58a19f5c3489d9647219d49beb22926ea08759148214f75a2763dd291dd64522765c34b23923a9e2344ecb868f109efb44ecb868f7ca46744ecb869232a47f5914b86913b2c8e48fa91ed13b247948d689d970d24693d9689d970d1ec93db689d8f6c9ed744ec7b5505fae1a417a917d70d227648ba92ed70d24b94966b86925916aa2db2945d6452e1a44ecb23928aa02b5c5c80a5039ae2e40e2b8dd64518d95286b868b52ae7f5c345a850b7ac8a31ba8ddc8170ae2476292dc91509be13bc8fb573b8b86425c2fa534f8dca4d3ab9bc5d10fed3ca69f491b0a387047c8e152d18252470ab60c5d10e0d3d0eb869645227630e47a15453ae2e494ca2954b9a7064baa9adcb8f16b63de2b90c3192c9d429e7dd9428a70f4e1c2468878a4fb243c93e95ed0446081c1138213043a02b405280a91222030c85383b112195cf6b86913b247a417c7ad8f64a14f0a1c95089030ed248243fc831d076a0eaca1b90670f7a429c73a88372cfe4d74482930f2e7a241a853c90325fa0c74a1b87bd1e5e0a1c7ef90a70ed25c84af489070266488cb4392ff1209429e85387bd0ed2223c9ae92ff10fa22bc41488a9120e52cc3038605270e44d49ad8f36a14f241498789072e7b4af4a1284f30a0658aa93ec0a50152244497e821d044e49f405280a912224bf4481821d2bda5cf44849729120a047c90b8906ae7b02b4b9e80bd014a02a44818207044657b484890a712224bf44878fcd2971429e96e891125fa2434b2c808312125ca4482930f120e24243568317050a3bdc95992bd261a4aa427390a70cf219dc7978fdf2d824b42853c4411dfe24243568769214e141c09b968b1e521234b9b50a78e5e510c83b85092d064e549a090a7106e5cec7ef527d922a139caac52d1a5a2452ab9dceef266f15d499b573d92225cf405280a925fa240c10e95ed04d64244b9d8908ae6b3c84793573bae522444482811f242e241ab9ed73d212202b410e80a9044e0294b9d973524fa2a744818213040e088caf6890f22765c34b8b9645050a3bdc48892fd1f2640646828aad24aa495c5a9925b196646ec18e87a70f7a1ecc9d293eb216e0d0c63a8f2f191224245ac87731f9a350c95484e720961ab45b38c231ade498cb9b8d1b2e522414585961d2e7e2444200840529415cfe5a8973f16c6141c8848b6f2a9a499439791171752499cb3b8f831512528cac3973924d95cfe83a8906a3770a1448892fd1f2646ec48892fd1f2659644868fcd2e7e24228ddd4a906d625cc275836706da242495495df0d3e4e543b98fcd2e2a1fdc4869729102224148dd80411f76424cb8d939b233638bc8c0911cae733de491cd2391f01))) (q (ReplayFast.packedGroup 6 0x615469758db80a60bfca9058d9921a15b444796d722dd635e1de8396b1ab1ab438698d09ed32d645b18f691211634e8ab89c522a963468e8899d22b9633e38785d123a159c6bde9670b19b2e347c158cba5f621e2a96c8e72a59632648085690c2e4752c3fc9010b9a61fac63c5c330c1631602383a32369630e2b491d4ac13245435b88df2c1163061dd962ab17f3734c5ecdcb1b9e4e7ac5dcc5b216d62e6bc598b7adea445c4845587a476561ac5ac9091efa445cb7a58b38efe220abe0d7c1120962c6ab9977aaf3f5e7c7809588b15f149c3d38914b15b3a3c8b7589dabde08ecc4e944eb1570abcbc158a99bfe0d6ac53cf251df6597a75ccf812a9b2d8caa657e1921e30e488c97e09dab477c76a8eb91ddd5e5e5b797969ee73dcc7c258a58e1e5b02c51c5dd308562862808f9109b9627e7d49510b13b1684480589ba76a1ab48fc539d920a5d0cbd8939cb1334b2c9cf5897a22e48e2c4acf8324c9624e9b590b0b123329c7ab4ffb921656ac7fd588faef23d5ac46d5f51889622e6548f56b0136024b2f5889a02e4102770cee1228d621e86d823b04693da67bf98269ef73dec7b456d38a025b4ac42cc2d310755347c05881955e5904556587f9202205c2b1951ab0fb167c2d591ceb0f726048a94e619cc2247ac3ccf6b248d61de62d94a0a8df242c0a8946eb0eb011c1d191b6a6172abc9858aacb0e7329cbf7d7ef1a7561c634f9676af2f24245ac91172f2d492e6878d231a7a49348278f731f0a5e6c9258d371a724064681928eb0df308cc33586d86323c741b0586ba17634eabc4d8652f1161a664b8caab0cf4344b8d8c392461449669b91249edf207c2ee87faae8f1724ba353b787624edaa85cdc51b82542ab0fcdc91b8a587ab63c1d31b8a5b1ab0cc7651cfa5862979c71525e55ede73997b6aee720b43549772a9ef370c6e094f6a4cb49947b74f3f9e7e3dba933d26524cd49be79f92669ee740547b94f7ba02a3dea85bd0b724dd619685b8c82a94342dc6404f239e46528292bd25729413e0e5d48f82ae7f2cf4b9f58638a1223a4489557baaf62402b81d70312195b2614f96c8ad1b207cb4657f7afee245292fd25f12156056c0a890aaeeb4304bba55ffabfe2452a8fce772a3d5f36be6890aa207440c4855861af9a242aa27d44f12015c16b82890ca08f411c48a56059ce65812c2fc3cf02aa11bca0152dfa5f64b7ac18d83112155f163d497c4aee30f84bb858178a26605a789c5971e255c4eb898900aca3592cb2853f387a64fca7f1cfe312254e3e3d6938eabbf0c5caef4f51a9663d42b80cc952e0161068319840afe75fcc488585d9e5e5b5c43e552d8ca254b281cc047074640e2920d2411a6154b62d9952c9eb348c47ac8c7ea39b09dc8e6585babde08ec8e85859aef634eac2bc153029e3ba2bbdd77b1a5d615642e8d30af0f563465597869f430ce47d058538d3e1c1a7d0cfa12b2e5dc2c28cb8d2471546ea8d8900b09f201cc26c81f0ff545ce8e389b922e5612eacb9152b093172c2e78eeab08f51448a386511d263baac22c4e72ab1610e40f9768a6af49fc9ab5841adae5d7477555a3902e222cad1505fa0be3dfaad1c7232b4560fe40387690ffd40f63b4881f207960f640f94190ff54e5e926924b272d542640585c52a1160ee9269124a7734ee47ab5839a5ba4872c1bc90508021014c1ad1851266461ac19d5ef261d3dde7bb973eac3b5874b9f571b98b25c6ac18c5c30e5e5f32c17c9151e6656fa9bfd51d26fd60b697d83d12b7d60ae482823b02b25ccac14cc2d2fc1609e88b8b8cb04b241c58f93a31e855f2ebe58364b047222c391949eb043241411d815120ee4e7a81ccf8705a95e061439780a00f0d94a149037200d4496827924b202a44947b990391f09607ec0f8910af6f39e4bdb581fa34e25248d05529aa523bb2c0ec72b23a5606e7979814b0333c0cb15581788f6138c1d2824323b94b361f09597270a4b32c0ac69f24bd5c3e0a7970ea4bf58b492f55e38b5a578a9c4c6771e5e5b5c9c45813a5e24c5c77758118a5245544638914b01f265c7b0580d91d2237cc05c91506565b42c04cefd1e49601e9a786dca1a75024b895237a46e434a85dcd2f1a624124228844f2175601638c9322a67b4cf4ad55803808a5c62b86ca8712022c2c4828903153a51d4b86577f85ba5dfabb8c14f2ee1600696481d11ebd5ffe48a81cd0a525b429ddd3bb2b055ff6ac18f6728ab51546828d0ca2071cbc881577783525ddabfdcf671a4d5fe691691d8afef565cb855237af4a48dabfac1cd208d5fce8d1897f23495fc6612890d121e30e488c975eafdf349c7ab951cafdb216ca0457eb920e2c7c9d19232af7b2c2c4828907163e4e8cbde57e9920a08ecb9657e79216424486f57e5921602b486f57e380762402bf0cc412f855f7eab895ed015a44f2beed62b261d5f6eaf6822722795f66959930eafaf201c3b487f6afab327464f837506fa247ab96c905008e5cb2be9c0fb2aa5400e41a900324263ccabe8c90508fa52babe7cba71f055f3634f870f23a55f2eb42954f9bea553abe4cb3b2e7d5b567a696d4af8f0be4a5d56d386665b4abe2c59b2f655f0e62b971aaf83011c78d57bfabe25962bded24720bd5eee7038e151d795ee6790804722dd5ede2e58eaaaf6b31f464857b38d46) (q (ReplayFast.packedGroup 6 0x3f34ca5d49b2b6165263b494bd0ff2240404194dc9cbb0d1c72e91fcb227241c0a89912a5f34be41a258f3a4aa241c58f8b2731e54e4e5b18b7d272552f63b494bcb28f380c7048344b28b24042d0880b1f4561362e2984cb28757bc9da820123a16506775941925fd64fe4809379253164f60b4815126ba24128a1d8311202242c39786a50bba450c83293092bde24149cf993b88de4b2a7c5c2730699461683f888f23094f2e1de8ec7850e5a12c13d093122148bea559255164e5f245b2922f304e2422bbbd777120964e669d9453a49a514a889c6ab22955cee74185692e7559c6b388f82b12f48ccc4b5241a48234bac1ad8351209553e1869192a89b0e9ca264fe7922a3f7c8aa59038d3e5ca495d8904a79f2cc45998907279e640aa64c9150d6e5322a0dc70f12113d7635b915eb26f0d1418e8345068255dc1c087f6a9870c7418a92089ea7240c1ec89151ea61184a618769326e20448168f5d019e035c06c80bb079e244c231845f08aa48242e2831d0f4e1eec9d2901d06d25c1c447941b21c63f9c82692a521c22424a21941727be4bc4a639337282b3b5c7775707a61e5304b834f5388be1184c9b8f5d01b202ec18a98d7121d3d767ae8902ae8324543d9909c9ebb11542318f5d08c2530cc9b83d9122a0f741ed974107b2245422f84611eba530c3b4845508c62424482993708ba4bec7a994151f82553aa0ac3d9122a3d74484993708c21714a6188110ed2505422f8461062a635c4875415a05a48247629067063a5054797870f30a55d0699080c12e825efc06483ff07fa52a2aa7c0e5285e4c3c89c94c1063a0ffc1fe951306da3eecaa78de72a41505623184551216523448383fd28293d4e9da86ad21bd3d76481890f07ba0f6ca0d890b2122117c23083d9122a64dca61941b1216507c1e78913111e4bec3b483db07ba20447ae87bd0f76438c4428899112e1e9c2e289070ada118cad8912b01024a9486589091e123ecca2194091ea657bc11d946d0d8e17d27a9c0f307623d4aa0dc3d9122a4bccc9b4f5da41250bc990831531ad40f640887b3207964de1ec8915079e244c23092fb1202530cc9b83a1076e1da47ae941b111e19c444288971132240c2ee900b103a24243568f091f66444c97a541b920e3d741ec8915120264dc1d0846129861da41db846308aa4bec48289090d5a3f04a0d95ef0476240c2ee942f31a2419cc9c51138e562482c9cc7bd1e5d59e648a88dd2cf1506e4809139298262fc1ff83fd2836240a7a8c31d06d2544aa0dd42f063a616e7dd95129ebb0f6448a92a5120e0f741ed89011216424423084631eba240448583d9122a64dc1d0846129860ec41e7891308c6115497d8ef30636616c3d387bb2196237cb2694151ea624227aed12b2b62243a7a9d0e3111e24543b483b72b1e505c2b290e71dae447c7a9874d1eba506c46f876920164bfc74c8f510c0e604aa0ac9051e36523495e83ff2a2564de230890107ba0f6c22f993712164244483941508c22404a61888f08c60f6448a993707ba0f6c4859091120e4a941e7891308ba4bec3b4993910de225c44c890f2b6244ac7798081063646dcaf7823b12123c247d9985b0f76432c46f9417288615947d694c722e2426481586c70d8645bc3f3880525fe444c83794b31d8e4f2aa0ac905282a08ec7c5912aa7974f2c8d6585b922a237c8af593987b2245423094c30ed2223c95283cf12264bec442866d0cea3f7c46f915eb26f64dc1ec891512020c743de87bb1e5e1e9cc9c846308aa241cc2d993912125ca4481585b920a2424356985b22725304c5e83fd285564e62ee8902b26f0f6448a83cf12264bec48486ad11be457aa61d4c3121964d60d5805320415b9e4828fbb257a5b9ac99c91325fa41d29dec47b277951062379440b2631a0433f916eb25f4dac3c78f3ab25b1774c29592ba12609f48cd51d79202205c2b691d6b2530ef402980551e9a5e3abc4d26b2cf6410cbc45927953a48f2c92d06b2d49648e2cc967ca7bb0c449ee5841900e41ac9044f959f2a6102c90ce311c565fcab35d66b2389647e7d4965ab1eb4384c7a591db23a240ac29c72f30a5647648485dd2e51646e2ee9728b0e73244c39924cb2330ca4c555917a08649c2c8ac12d1dd9644eb1590f4b2230944c72534b848e4d2a74fce9f1219643e2b29344b21b2c7c59355458ee60a84aa287feb21724543568fc0b2131414b925907922a1ab446398d2ad17141cb455237a46e619ab45c2872d15584638a9610ab83245435b95c0b20b05a42958466b20706d4776590180a64182bc3cc2d2cf6311ca509269192a42dc93b9786b1ff50e477650e5921a1dac87258fda13a244aa7ad4f5226d587e08e81272c3d63ee0fb9466b1f33bb47c3805305ed63de40f85dd225d4f464898d1b20324f428a1c5dd228556e635495b8a2871a7c3979142a6eb4dd448658f59e323cdac79d3c71eb65f22b4ac91309f65a52c78c6d7135e1b62c77c5b31f3e1d4447387d2a15b17fc85658ed8ece58b2c75d4611dd563a627b891eb1cf03f48c5550ba06e1244489950b1e95639627b9724a28f52cc8a358e3811a3af2b46c70d2d9e4742a85c91300aa014c27d82872a165a548468f912d19638623890e8a78f442c9e3973e9e5b1cbc79658df922613eca8558dd922604bc221939ab0ab) (ReplayFast.packedGroup 6 0x24146f581ab29be5ab4a7153a7a706242c9da85dd12124e9c8e886790cee1dcc7ef974b1de602340e88f331e5e3f9c8af92e71f5a40ac8f58f4126255d2e9c193b51216177448493a723a25d2c4829711120e06ac7748e21330a538c174890eb003600448a58bd8566243a9d3d5ef0e1e4e9a984cdcd21c24b6c98495ef0e1e62f44805889b1125a6296fd3a528563bb4b8a92df330f244c2839076b30b241c6f39663a9ce4b6a79dc50509ea58aa751cfbb2dd55e5687897949c4f17ecb894de19c92378471355639052244a6f4d1691bd2459a9f5c91511be4312c55c901315624143f583870ee657c49f5890b12121c3cab187690b2e24348ec922d25622442bbfc2672efe4b3a8c4d18912094fae480838f016202bc3b4890d27d63a8cae58ef51e76243a9f5c90f0ed224349f595cb1dea56ac13399189d47165c48453eb92061fc4bd98908b307242c386869f23a155be7ae8914b15757c43b8876f3156242c338956eb1571fc4c5599831206243c3b4890d071e1dcc48497b32b963bd4ac795ab27d6244ab46c90b0ce25a32cc1c76f0ee257c4cc180b1015e3a8c97e89109d4702bc0588ea30fe2598c46f8912acc74bec3b787711222565c8af96631211660e48586712d1a2422bc0c90f2f020a1c8b44ea3922a3a8c48580b1015e565c4884ea38ede1dc4af886711d465a344844ea392061cbc33880ad120624043b787712c225b3c48458ababe262ac48587710ede19c4b4689089d433e1c7215413a8263bbaab7c90b2ade55d438a97df120138de87a8de71c6d62aec5595ab1dea02b448087f12be2572c7508ea326762422721c90f1fb224e48b458ab815e02c41c78387315602b448085a1121162aec558ef725ba1fc497d8e4306861dc4488959725b2660c48a58ab921e1da448682673155660eb318908a7d7099c9f55981b1a624528b6c72722d9562e487877331c2562aad6c8291e66244c77895ad122165fe69b8d6f2e8965f61ec932eb2f744ac997546d920a438c447946cb2f30e7c1cc962ab2ef09c4c0f597582aa2412cb9c0531f6d5f4e2038123080a544cb5794b6aaa7554cbe980f5212551b6322946cb2e324441e793511fd565be1e7852b05665102cb6c3a101020d0a9bbc64b26ed58ee9598eed2c763eda983c76d1e5e4c1a76dcedf1db64722cb5c90702d212441259914b1471e74c5158c7b18e242a95ac2f922f646ac3b982a32c96655495a5915a04243d402999149c13385470481f49bcf43d46f38f36b2d344fc4d5913cb2ab655443e596792a2464270fc36d068d551681b83bd225d5b361d880432d4d5bc6486846d2de1450e48a832b2ffd4ad648992b504fa3f12b44d36b0d3e4bba9c5c671271544368258caab007243417f9802a88f1aeca23575392022044a064fab922a1a9446f8faab2c7658c48285271216240c2ee89090e1a5d4ac95c91332563bb2949d28f252553d69178f80a7cb4b749f28908a9f31944a7c54ffa9fe2422a85c81d12414c6e3d382711ea1658ecb18908a0db37d483654bb8f4e5732846c90d05f209ec84687f9254252ea746c36904f65092cb1c90f32c6241aa7cc7b329f1658e29399630f761ef47465963b2c6149c292931b1205392e95e93b69d1b242c48186ad1e5e440a98dc90b0d5a17743fa88772205658ecb1881f1205658e2489963098e12ec293890b0a4a260c98d8e8d32c6131c25884bb0a22146c293898312060a840238471206e055448585dd1c96542c832870d29b25ddc95981ad1c1e520497c87a72ed94c6e486931b116253d448185dd1c964194af788292a16637cb4a910d254240dc489950b050e523c89b96891bee4eaa98dce8d32c6149c48584c7096212ec48185dd26364194af7870d228612ec26399631c9640dc0aa8e8d0962144428d96cd01064e7c488531b9216177483295ef0e1a450c485870d2bde055498d98bd12215b3640892a109220554a6e92e51f760104029950d231a115c8305143922264ee0aa993aa637392c81b902b12161ab4bd08eed22061cbc3888821206e1ab4b428e0f050e244c46f94011f764be41b0904532b21b6c75886c1325e54443f6931b1fbd392e7288e4b28494c6e74791c6b2cb069ccb24e8db2c6149c48586ad0a4a2404c6794f50f761ef479754f5a9ea20444868273122153d648586ad319e174443b87f6b2c7658c950890f098e12c44c194f51d1a243ccb189070a4a4a8429384c709624c6cb57834b12060da48a189109d1b240440588112d5e24342388e8ca9eb4a8426384b105422434408880712020d0cb57808129e94c6e3d3931b2d9a5512cb1c9030a4e658c3dd890b0d5a1ef47979102b2cb04b487a59638a4e242c356852532c61fdccb2852532c61fdc487910d0ed2387acb2c90110ee633acb1c527121617744815961922211bcb58d6b11221657e0408ee8aff324341a191b125ba5fe2caed6af1d19656e48587090e52474acacc72f28a160ee4838155092264d2b37cd191a1e348cb378d3d3075655e4b7917ea77b0ed49de4fdb9fb665564e1887a9e7b24142378f3c9e773ba4ca9c26732a53b7e7698edf23c964bec97878d1e75654e7e69782b2a324041d88e0aaffb528464a8cab24e256dc78b8c7d1222324465397fc9c1f383c7018360b29f384c7028360adbb572cb6e507b921608ec83d594d9dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x610e3ce9842a8db39f4a3653079ce64c1ac9ad935120d56f6352869f2b795a2e24c968ab1ab635448558c5b18a2402b0fcdc12c3d3cb67968902b19f633c48558e185426382c6dd8db121d61d6c3a8900a497492cb3758718e5e61c2baec79f2eb954563d09514a9cb24548b189c122a965a6cb4890aa7170ccc0ea80a526cd4ef612193bca88f1ef4a23593bb27624129b0c2b526c16346c68890ab0472314c1157478f465d1abb2c7a32ec95b1e6e096c6ac3339dcb0c58bd921a0e7496255c9ab922452cc1cdcf1b964f3a9a1cdd51ba24f3ac00c90b0d5a1c3cc6853a7a74e243414f890e9c4b1ef499d53a792064e9c1c88e2530024e9c483839107261dcc4149343121e660cc5e8773300220a49c58905274e241c1c4838307220e2c1c982af056a539477492eb055e0ad4a728ee9330662f43b9980110524e2c482890707120e0c1c5903d25563d7c06e80df010653848c792b3257a461a7afc77307160e0c1c498bd274e6004cc182b5055e539477492ab120e20a49c589051ebe2444bb8990b12113d7e3b988292716241c7af8910a5d7240497592272ec2628c7af8910aec31dcc414938b120a2404913948b120e04c4bb099651c26653cc31890928021ab4b1e8346aec320a49c58905120e24042ee93112dd64af448486ad257e5d84981534392165a5ca18815126853896b848910aec3592cbb09834a44f241c098877310524e2c48285dd0106242435692bf32ca489c7129740a44f2424414938b120a4c4448396eb257a0cfc19e93032c9660d470e96b09c4b5dc44885965920e0b94171827b256646b2981c6ad120e04c477a90270bba20a4caa88830cf257cc7ef90f5235a4b9c87092db29660d6c3889303103a5e528c3c27b2dd53d7e482970f023e407495e983507f20fec1a152ab90223bd42ee92ab103a186cb528fdf0ac647543878908a5573bd4813882926224aac7af903d10223bd4414938b120a177448386190e1647542b185711fbe461caf9993512121ab496d92e732ca5e828c3c8292716241444189112c965dc408f91870356069ca42990b12113d7e7af8ef510524e2c48285dd2622241caf999351c4a2424356922725b62444cb28fbb280d3d7e43c86791fbe3d7c4844e258e1e24227afc8290d5a43c4c119794a55720a49888ef525ba489c4845027904222648134dfbac966552913c8110bba20a4356870f2e26513c30d86191fbe5a94410979521e2489a988c89726215396cc198bd0ee66004414938b120a17749d3890707120e441c58393011a46f496e94e5274e0e4c046838b237a371415a82af330662f43b9980110524e2c48285dd120e0e2433b86791fbe5784a5a807f25ce240448496a5207a1c3c74696d525b637eaa72d95510f25394771888b2be622641258235255664d4cb295ef12022424b89903d0d5a50247d985012f4137ee95982e3322955ee7d195ef2af5660ec5e8773300220a49c58905274e241c1c98151029e5c44487938529cb5784a5a98d129ca2402c00c907122604dc283890f2c4624429d3d3a7056a243a9d3d3a7055e243a9bfc9111a0a4dfa9d3c903274e0e2c1c89801317a4e0c4858909276a241c1c483830ee6177495f99831bf63ba47af8ef51c4a388470d81cf25be073c70d8e251dea4b744858909276a537c3388679120a3f7c488847d21de634c7f391571226661c799850b2996383c77692b3240607e4bba54df9c4a242c2ee93b53286633cc6a89012e66244296fc90d25be073c70d8e211c4a3bd46fd8f5f25ba17749da89070ee619c433c89051fbe2444a6f933f22be4b64986907f238a40ac19e92c90fa2532cb7152c9a0563bd433c8fdf276a4b9c0e7915f0ce224144838e0f06c23bb495992c9232a3cba96fd9432582633cc6a890125be5a1c4149135121d4b7e4888905120e3f7ca6f92df267e41fc9655983a7064ed4484890b0ee60e2c1c1838907226004cc18dc51de6074492f95fd27064ed4881568790f221ecaf9964b2d0e5cd489c507f9fce23147ef890729be4b648af85dd20fe11d423d88832be63b9496a834b08063f8c44b9795103a44b299fc91125ba20a47998913330e532c95385071c1e411499f8eed2d3e48349e69309240557f679986771e5e3f7c7f3915f25ce3eb481591eb1e821f44b6a512d9fbe3f9c4009517900a43c292fc90b276a39d473b867924bd660e9c1890b0bba4e9c1c58391300224249da890707060e4c3b98ee91ebe3894cc195170cf22414ca199692582633c8db89011e42011c793890d2966181c89695fd290a2442cc1c1cf1c36389477a890b0bba62f49da890707060e2c1c987731fbe2444cc189072d5a20a489a890ead5b62f433881cf1dea24447ef8e1b1c42389448383830ee6642ca428dd11baa5ab40eb8e3b1c6e3facaf9907f11055ab648292032992244acc1d9432582633ccc191b712022414023890d29be521480e92bd32ca4614af9887ca9bf641c89a890e9bd74accc1a5309892e07dc23d8f1ca32b386c7108e25276a41140ec933b232a24042019834a5933bd47ef8e25120e1dcc8f58f410fa20d6c0f09965225a0ba448753a787160e44c0098bd07120e0c1c98903274e4e0c48585dd1212241c3b98dfb1dd23d7c7128e211c364b249848829226a243a984c90b276a241c48893091bce57cc441962520fe) (q (ReplayFast.packedGroup 6 0x46ec486921121654cf6c8c890eaf5f089c7598e8f043a5c22759ce8f044e5efccdc8901043a57b4484870f1d66618cc06980b1226590cabc88ad27fe19e433b97af26793acebdf99b91202089c484870f043a3acc73c8e7d2c2666dcaac4eb38e5e66e448099bd044e3a3c484869f0e1e1684759934104460874af682072af6047c8e18f191e56422448693ff12263b4caac92a9214a202ca48557bb3722404bdf82271d1e242434f80af01620874ad58ef72af661fc77592130f5e66dcaac4ed38e1e584c3d6976ca7ff485c48354919fde1a14a485089920216843878817211261fca0696d729223bac777874927fe3b4c9c7970aaaf72434cce890ead875b0cabd890c9d1f66e4af689092a372404405870f2a36614cbe28e8f2c5319dcb6e59bd92121a7c48299b912022424338872f31494f1ea358b591ef252ac9e38f6912125d5491c55b9ab722422bdfc9152f7e1ab448457bf922a57b4cdc890110161e9cbdf98ab1002240ccde8223040e58a44808915120a590c23e9139245a546c4845629921a2424480987f305e44cc2fd9628af7f57b4cdc8915120266f448296431016088c10397bf121a11f489c922d2a362422cdec903337224049798914b3771cac7a759b9b372242448a87a7320e49f448959b9815a240c113821d01520294cdc99bb2bda5ca448459bb921e60accce59b9abda2434b2c97d7122a1eac2739152b36f139c48852d1823a4b42cdac5a12961638648398e10ce22412cd9d0e10496488448159b18ee23c9ab9ecb1f120e240454394752e7966beaf99520b35b139ca154e1f8106387a78dceed2566010478d589989ce4c349d29898b357243413998029c97392c8c659a9a50a492acd3cf192331669611f8234a98b4aa4a6294a8acf359e448959a3870a4a84904562fac5e0794bd059399a4e4a04c9c517b84da45eabc3cc7520965e1acd0d41920d61fe2ccfc907257a663acced5971dd23e44ccdc2692f053e9627d8fa4b3335354322972cb32f34642168d1ab32b02b40599328b0fb04cc7f151d792024ca438e85a11332475aba4d57723a94bfe739906b25fd6566cac974928a146fe32391be9f3f4d3c7cf987d1ddd473e2cf91ceaebb20acbae59938ed26632cc8c0a9007a652acc7c90721ea24e47fb598d8ce26552733d98b21c6399c3b89954b31720ac3b788829ccf438c8318880a16b37cc72b90b51ccd662648185b3103e1cbc2ee914cae3f4ebcb8f93ceaaf31adcabc5985a1b61372afdc7bb0f7a3f7c87195faa627147cc72574ba5ba52a28e8c7b32b9139863388f1f2d2e241a894ce0b22524bdaaa6c1cd12122d64aa64e679cce39828eec23f23b93fae1d09484b07f1e74c1f4e3783a6470a71dc471054250fab56d6b11dd15ce65b791172e714c2648a90db207d5a7e83e9976a25b0aa4c8256c59e325b1296ac91521b661ea772c5dd120543a689b90e8abfb3ba489591c2a4bf069c0918184a6ab52d47744fc7a3063f1c9aa5687a55212c48b151958656593a964d7112be664d283fd4ab31e62c2ca358f68a7cf244c1e793e6a67f1bdca725465a8ca3bb2887c39d221d5dd68379098ab932374ae489ad22bd3aeeaf7823b1d75383ea5a95e8a5ff19bc97f587b922a61ec84f598792220f44cbb58d395120324543597792223bb48499976a9bf3c6409b86d4a5bf2414b88930f257a241a70dc0bd01860d0a8e3c571058a471aa74d6492481422648085c326514c0e356870f25b5500628396d49ca3394472c91a49fc35bac1b190450e5e3f827a9c5972e253e767ce971329e748b448653fb921a0ab4962594f8a024b9c7ef8914a1b30efc86c5761aec21a7c48457618ce22414bb08907329e0c7418c891527f60c6c18b803b1dd253cc43a9863121e5324b115761b29e0c5443a8319063a4b6418d83172ec219c448389052e2211bc91388771ea6500448185dd24121fd448784912606374c138827b21125ac48d3913729d14c0e2ee890508de245496c8907244e3eec77680832aee4c0c482846f121e40dc48a8e1b2bde08ec8324e1ba312047c77491371bba3d2ca648912a60746dcaf7823b20c9500618e942f1205653e3388907120a5c4423792272ec23eec43a886d10ee19e433b994f120619c448285dd0e5e4ae2ca7d9652856536ca8992a1076a0eac9cf902b2f725ddc8c4918d1ea6101c0d6994f2a7e3f7c48a890f31d247dcbdd8fd70a36247ac74c4ef31d1653ea178902b2cb4aa42738fe6ab7b14048515761aec219c448389092b7a1ab44829711317e241c0d5996521c24ae42ee8902b2cb406c48755bd8ce224140208f53120e2424ade9711317e659448155bd922a139c18c95bcb2cb19c448285dd0e5e4ae2bb0c90700a6243a913c9050246069cc1a5187a80a3ba28c7c915291256fa84ec9151ff242727afcdd11b960c747dd8ebca5573a1c742988112055cde1a5951325420e74b9b8900a5d7658c843522fabde1c3c82c4f239e462cc492b94a516162c244ac8b32ac7758ec482577f853a5dfa7aec91506ca618c7ae5915b22a241ac81c72f320565068359940b12f625c48455098f3a5422794cf29120148ae9ba922aac271adcb0953ffa6ea4ffa9bbce7926ed3d967b2922eb297370cca5591f9cea647a7a8c7a71ea153d67b294f4ae773a04b9d4e9f9d3e2412c4ec8073139) (ReplayFast.packedGroup 6 0x81c7478901015202b405292150ed249f4489882912121ab4a958ee92e9e57b4bd495ed23864924b94891311be1cbc78c8ef50d5a409c41487692bda3cac36e86e31daa19e4bb08fdf2c2e4c4490b989e9dab1cbc356891311be3c6436e86e30dd24bc408f896704e23bd481388290ed255e438886c12c12509c18c8fdf266e3b5448395f3112e62fc093963b12423eec40e9948af535ca4482574fae9e02f40418edb023e470cb9488df1e7a4c3cb2697a91c5a241caf9939f03163d4413d954522cd5d3e7478901014a02a4bdf80ad242a54ac774876924fa244c41489090d5a57b4ba7947901860edca9390670f7a3cbcb9488df120a3cf4b26811f2f4e6552a3cc3431f5a139cb044edbae522412924d70f120d485e40e90f0ae9f0c744b995272e2a0d0290ac9091d1e2404c7089052bda5ca2c70c90d0762011c9584e8f92124bccbdf8e8f121a63841ce80ad04e6241c3879215044657b4103890508fa5e349658f2925ba5212c70ce8f121a09cc38792152bda6384c3886712abe24142cb847d2e9e3ca270bd2e532296636682951ca67f139c18c933ea7ff4094ae558e1af7e3a3c486827331c2241c38786ad242a089c11195ed040e4ffcaf6890d288209cc4149955331a19e433b890532ca3f7c23e978d24124b2cba78fbb2aee3ca29ffc91325e655e4482847d27fd55de96e9576a88311b424884669d1f3a3ca208907043a385c96b8907043a088c70b811f242e244c414870f2bda485405697130b2e5c3cb0992f30e5e470c78c8ef52dae1674c7086ad10224c5c92498c908fa3bbc76d874f23c93a3e3b48e329c2f4bcc48258e18e1e4854b2598e1111e26e47199249815a241411195ed040e3acc40895ab23aa047c9244e338e1e53bc3de87bb2c254cfe28084dcb1c3592c38792152f7e088c10995ed121a09ccba78f2925ba165cc7082ff267e38cc70b8e8f28f20e748d8817325e62412a3cc4e725520bfc38786ad2af25824435947912253a3ebdf890d04e61c3caf68fbb326e1dbcb094e17a67e088c109998f1c2e57b490a870f2c965efc486827331c20bfcba78f290b2e4b7410392f3120a4c3c15f94a92552139cabc96132c123bdc48995ab1d1d43ae3d9984ca347593c7dd92f89c6738cc715998ea67f2434139964b0446084c99f8e3123454cfe486933f2c9643aa99fd5ed242a1c3cb25890d04e66384ba78f290b2e0bfcb2590ef040e241c38786ad04460874af692f32af2584cb04890510d64cfc77b89132d5a4b5cb41949cb1c345f49f498e09e533e747944e319c7238c4cc7574f921a0ec4ba758e1921a441c91690fd23a9485690a92f312094856484921510526384cde86150c2e088c10e95ed0d5a1c3c48397af242246ec99e95ab04d61ab47d09782a423241cc7097bf242a20a4356964d337a592c11182132bda243413992112efe09cc35693e9073a407cb3b86012f060c74887577fa2fa0be47d092cf2d5e5dfc16f98a0a42366f4c7097bf242a20a4356964d121a09cc908964b2d614846ad5890d04e61ab4b26870f2bda55e433c8677203e3f7c950956f258a52a46fc999ca67b470cb878f190e5e55e44348ed4a3771ab4a5e88110c02407cb3b58a1a5663eda7d0c3312c9d5ebe48398e12f7e485441486ad2c9a66f4b25821d2f5e2434b828fa1314224341098223120e1264863870f0d5a57b4ad591bb1c0237e47dd92f8a3773ba496292a1203e55e2c50c11f242d3e86af2953b2c9d4856c7099bd2c96244cbd7890d2e0a242435698712d5b5efc13989132c96088caf682070ce221ac747964d016202bc9f996acaf5f6384cde861b0c32089c10e888712121ab4c3886f510d25ebc878882124295ebe435964d1182458c18e8fa4a003241c0d59972b1c3638413583172f05638610e890725ae5104c3182230426638424c90c711be2384cde964b2f7e088caf68207050e41d497986b7293a101c484870f30a6407c40893ff1219638646f8912a7ff5e34747549da93a44e47dd8dd91dd238046fe8ebca8833accad552d7823e485c96b59bdb37a51049ff98e1120d3c4ec388908b1c3087475995ab023e02b4113932f242e244cc559954a7ff242448386710dee1bd4a2099bd0c2a186c30b97bf0446087410982071d6656acb87811f23864ffc0938f191226237c41498131daa1b74b268eff2be6226444b936b2c76608c486836d21ef09cc87b4eb384d6646271dc31526195106cde97bf044e088caf682072882244c71d890d1d661bdcc7089090cf219dc7ef8829204e186c30c95ed203e2054bca889711063c4caaf4eb3abda24243879852a03f19e433b8fdf203e48242fd933b2abd38ee408876920ce40b47978907265e6552a20d4411c763acca5e88110ed217fc833902d260e3cbc8004eb388fa09ccbc692f31d1e24243879852a8832434a5e88110ed217fc833902d260e3cbc799944110f53a3e23e86790dee19dc4838fdf259651e47898f32a8f3241c24c86790cee3f7c139996528f23c4caaf5479ac0e1fd43fb903725420a1ca3c96b528ca380ca544f139e262422cded2f3120966363388829331a221423695f308cd532e2cb94caaf7f5efc48159b9834e4c3abdfd7bf3372089c111821d2bda081ccde8e8f01623accbd78909120e5c3cad58901120e5c3c7d09643314246ec204933ca377))) (q (ReplayFast.packedGroup 6 0x498c6449993120e63ccbde93931ed23e0c93297fd120e664c48293a316162c7c3b48d43196657b41d880c301720edca938c23155a419c3de94a3312e3cbccaa8d0527ee59148899138affb5ff418e94c8a7af24349eb89092bda5ca29ebc9052e663f34c7057fdb17e2414bfe80bd261e069ca1583f907fa44e2bfed01d1f76489c1fc83fb2951444e1fb8d2ea9df4becc85870f01920304a7787bd0f76584aa77d4ef22aa5314486560d921257b4480870f2c1a204488990672c2558368258b59299e495492b8b6712122404c799393163e241ca3a8a8724b2498c6598c89263e4bec4868c2524ce58341ee83e11a8635bcc85890f187231d488c926b20865ff49798900affb241458597bd27463da47c194a3188a316cbfe97e1185a2a74c4b560da99e495492b925916b22d9c931890931e64e4c6129267121a412c6598c89263e4bec11382230426081c54e973d1ed23e0ca51960d07b60f7c6a1990b121e30e463a9119188a49ac8218c5b24e2528464a8cab2b6e34149eb560d921a09cc48489010e1e4c7c11182072c1a25fc26584bf121e52c448689070446081c9799462a9633af48228dfd2b2e3bc4a5887a7114a3f7c1a592f927d24b748ad95b929aa524448254b192021c3caf6933b29622404387880b1d8a5734899955f1c4d52c61a592f92e6e4fa488792dd2abe389ca58560da63e4bec484990b209631d46128b59299e495492b8b6731e64e4cb9e8f691f06528c92c926324ce24346598c89044e088c10982072c1a081c486931f25f62424c85904b18ea35bc6128b59299e495492b8b67120263cc9c9973d1ed23e0ca51925924c6499c58f890728ea2a1c6598c8904460f3c4be846108ba346496592f312014b2e4828b0b25964e8cc4b8c2d2cf6311ca509269192a410c93b8cab2b6e3c5c682951d1a4e4a1448798db2fc251ccac18d0d1a464f54ba28d371a5e0fdc1f997d1293a44acc318df9234558366a1890f18724464622926b18b6410ca509271192a32acadb8d0527ad5efe78c95d2a8c7241423e9462a7af243c48692fb1212642c6b78901184a2c7c3879475150e2d646598c892bda5634a8e93d72f7e34341b683692b064f3ca3997e1185a625c9798b0aaf7f4becbdf8d192de23f349ab8273120234bc69883f707e20fcc43288672c1a425c89c8f29245a4b74ba456f19c0237f46fc92f92c9a243cc318ebcaf7f108c20f8425084e3cdc6ee92fd1c0237f41af560d920234bc69883f310ca219c84b8f2925ba1674a54956d27d25832a31d4631209389e3008f4ea227240438787bd0b2e444c713912ea63f4c7c481507389ce0c641a5531fa63e2424af69728a63f4c7c839890d2f7e243cb7888290ee657b414f8223043a081c482847d2e9e5cbcc1591c3008a0aec15c89012d363eec4848ec5023e11f435690ef120e4b5cb26916306320d2aba7d073121a241423e931f2f7e243cb7888290ee657b414f9607053a088c1038fcd212238046fe8df912023b1413989090d5a241c965974f326e3af4c31964cade35efc3b9931f20e62434487829f044608741098207122649f448096f10ce261c448456f1920a5bc423e8fcd1c0237f44849871120e5ea433b86792596580cb0b5463a5965d3e95e8fbb008a4c3a98fc21d044e245418c84e722a541cebdf839320e53f4640b8fd0a0e7243c8398903263e1bdc81b974f2f7e1dcc1138223043a084caf68207308a518c9078811205a419c797520f920219c433c8677105224144838fdf12126594c5f9527241e5efc3b995ed0cee08741138fa7308a19e47ef95270ce2081c1118907317e1bdcba7882932ca2414a318f191c8a47e4093942a9c8b42447228e471c823f8470d92dea41f470ccc79091034e391ca154edb863266b298fc903263e2424af68edb043a089c90798452f7e38cc15890912e9e57b48fc8f3d0e1a614a79ec2b121223cf40619482a63f2404c388908a3f320a4356831d0632457c96b8906a41f5efc71982b120e6377c3b9822704460874af694632b02483c3d287a9063a242434f91f90e5e61c498f98631202241405290912bfa3bd479e8f191e1e3c84cac86051e4d38cebdf8773044e0874c228e332f7e1dcc10e8227308a5d3c41488792be6241caf6946333262414caa888b110e592c839881d1042088c109820712124ef435698530e125e54490831d1f66626498980c307563c1a719c9011c662422839d74f2f7e377c3b9822704460874af68207225e1fe478a831d25422044402880f120202944819073225e664c76a967f2c7619bcabc8ed4a0e7242434f984520e61eeca418f2f31321c24c295483920a02946ef8223043a081c15895e908de57f479e969b017a0104a41589990526554988964b204e20a4483892131323ecac22d845122958ee3868908b327223ccc95217a96644c27d3c227043a240ca9c8fa712293b5648a8319207d49267ef9506af53241c0d5930f1bc64152ba7c90312265d3cbdf839312261dccaf6927d12022044833902d1e5e61c44844fa786323e9aba7c915044e087427d831923f148562738fa4af7f5efc48154ef8ed253ba6fdc46d28055bc648291c30266241a8bec90d04e645f4b788dfaaf7f089c10e97bf122a139caac57bfaf7e243a996c8371e663fe49964e8fa552139ca7257bfaf7e088c10e82132bda) (q (ReplayFast.packedGroup 6 0x477a96bd3c52d371404b4d50ef893e6392b4dc3192f415d3e9e289069bb337644825749af1e466ab71c7532dc5468e23e867112095a4e11e851509025a4aa4ed7c510165b72934d26918723112b0eca9d1ed65874bde9738afa32074b44574584e22442965c2652595491ea559246acf7100c2039834af9b1744be652cb9baa373cc2d4f81839a474aaa6c90b173655347c04e27964e5f227c1d7cf1f0655345cc573992122d647b48f812e7207345cc55cd9a5e0fd448854919e3a544aadcc7712c093e5e2928f96a96302048de4e5392263bb47dd827f0696394c83a51138f560cac904522d9baa373c916564584f6243abfecdd31baa373c48884e7330d44a68da8e4f225153be0e6946eb2231474c885007a00e240a81ac901212e40d2b47cf1d1f76090407d968eae0f46d47059706af0f245429292c71f2d479e273891512121a944148e8ea3cb244c8f289c323cd571e486856d2b8d48e6485872f23a5637e489849931bd5fae48a84fb07a2408ab21c90d0ed2590abaac7692b96243c4868ef52a763ba2b21c905121a223cba65079a0f2509283fcb7b17214b5648a832109ce4fcc96a55a99bd25e3a74fd5050ff61ed4ae557058ee65c12a1bc915063250daba6c901121a20442b6974d1d3e56a2a57c3bb06ce5baab86c7290e0d4f5e1d892a1121a1fec83387bd33415c7eb39971e9d470c5475156f1a63e24426fec80b2f1316842fa53c7a9661dcc14383bd0932459ac64c70f2c26506e2cb94469bbf022c7af5073a5ca65ca89cc907121e12446e58dcf00a665ac8369520a6b73c5440587711e1e1fea916cfbb04da46a295bc7a710161fea87dd0fb256d66ee38499ba9e57618c78c81f31e554b3e14092cea78b04b40d3998ea99f1ea49094f139f2e24529ffc053035606926ecc04503564632ae4d5c91229377643a9870ad831c54b604ead920616cc3978eacad8319c4b605413aa7a3cbcc524eadb312207c7569412a13b1cbc2d98eb6a8cb241c09984991e6d45de482856d22ed473613291cca4374bec22a921ab203243c7c3849932025192c7ed6d710f537e637891269c0357cc6f357039e32663a8bdc2f922f558064878c391e4a49aa724d4b32be63cdaa87c8792be63cdaa82c7f9137e1fdab06c81f2996555a8b0c8e30e6222648b0531fabda4c7cb069505122a0f7c4bf83e12b5642444808903103e52f448689092a1e240c23e97291209543ea8787731c920c64b0087f8aa1f57b498f960d2a0a24541ef83e1212256ac481890124da207ca5e950f121a0f44489970327d2443c3da87f92b9654b410e9505263e24544bf8227208d5c0e486827312fe5c0c7008df90685543e98f9505122a0f7c1f095ab2122240c480960d24da57b440f94bd2a1e0c643d898fd27d21fe43b89574b1fb2434139897f068637e4acb8ef12d9e2422a87d5ed103e1fd43b787712d9e2422a82d60d263e4becaf69505014a38040578df91202240c3d9881f0ff643e4a878e8eaa0b4c7ca8280b125fa244cacb960d25f647444845505920658343d9931f2bda207cb0398f70ff64a84b29950531fa3bd41ea83e1213a244ac7ed31f2c1a1ecc3b998fd121a4bec11190911dd224046ee8dd904e64b148d889050ce25844b2898f51212574c9ff58fd87be0f4cc7e560dac1a1a7c484560dac1a3c4c33c867701624c7c0579597122a4bf448992fb1fbe5322bd1c3bd2f453a86487829f1d4158f6c31963c9e27583448180ad1e262402b06c903263e089c111821d040e583448a83df12fe0f848488901299e24349e2931f2c1a24541ef83e1212257b4a8d8908a78b0c6413993c5213e1cbc27784f72c222414484870f120e518c97c834b25ba4fa41d48fef2c5648b498756118ce25842a67d31f2c1a24541ef83e1212257b4a67951b1211533ea67925524ae496498f960d122a0f7c1f0909112022a74c798b6924c60f4448983d933264becbde8b65221225fc10e82272bda1da418c909f0a024d6c7c1926509ee13bcc318905120e4e8c58f94bd103a208440893111a32350c6b88cb30446081c63a91390e5e424448095ed0ae224243878fef23aa17ec36d96890d8a222ca4f5139a61e44e495e83fb27ee11ec8398345110658ac6fc95f31cb639246ef9596a2731cbc5b78c39121e2c2c4809475150e322489c941b07ee6324682890916b24f1c6979813222e48d4afa929b185e515cbc44ddf9bba5482b06d31f0446084caf682072c1a244c1e7927d12024bcc4828ddf0ed2204480894bd121e530c8169067050e3cbc84095f32f52431c7dd960306ca37f421092fd1bba3cda6efc223263e5834489927d12024bcc48283d525f657b4103890d08fa377c3b98e491d8a5bc4a3189069bbf241cb068913040e088c98f927d12024bcc48782872bda12646ef93d72c1a244c103931f24fa240497994cf24aa495c92c8a8728ea2a74c798b6924c63094b868b652212499c4868b0b120a0f446b783cf1a86406468d8cb3191252bc83f890916b2590c7c197552fd63414a5192392f0d4f5e97e8ef32abe61c44844ddf921a241497d8ec528c65bc497e8ddd258a51249f487f89c9339246ef8ee8ac1b088c103960d014a243c9eb82070446089c98f89092c1a02a40529597225653bc54492fb3216412c63a8d6f24fa346454e94cf24aa495c92c8b5916ce) (ReplayFast.packedGroup 6 0x483e907890ab17b62f44865555aaaa5aaa6e3cdc732a55ea6bd48904a8830a84a204dfb879e37ea74ece991d3a52faccecfcd33393d967b29896ae2f1404b8b565788de595a84ac2b3212962863d3976c9c8f1ecc7235537aa6e5bf27cbcf9712295f36be6890aa9df53bc4855911893e64427e8cfd11219377e3d98ddea98b231ca6257c7af8e2432ccdc29d3335485618c9214a03f1744a5e4e3787c238dacc8c2a333214bfe73a92fea3a3474448a53779cfa4dda7afc7b31ebd647e35c991eab0f561c48a5223829e488aaccd59912016356c6a890aa2b3456448a52138f5e484aa05d40b12015a4e1d79692a45b09ec916516d911a20548b652a78b5a1ad4953575d8ece5d72983ce77260d51b673c946cac3f058cb0f550b903e54fc4005285aa7e63dac79cf1d1d796256c4a8b9b163e3c8c54e8f6b31e64a145b48f3f2f9e2d649c95895b12a646c4814f698bba1ab47d98f69204e542a7b4c9212f7b20148055895963e3c8c7bb928529766254a5597bd1ed152ee7bb8b1f1e4652eca5597bcb0235224c08577fabee55e2b38cb1f1e463ddc5b4928516de41fca55967124c949263b492489f431da44088fdf24114cf6487829f1e9139169318e44a4235f3c79f4e459c8a3cfa853c88f2f5f1da443d57559ed64952a5dcb6916ca4422bc0c1372c4541fe5b7911720fd59be34f8e790cd61914c8f50fd84de43f2ba8c9150f4e484c7e19750a497495c942d25916d2498a92fc47d24bd3fe67fc947aab0f20a4a64528ba956495492b925916b22d9c931926731e64e4a967c317259d505e8958910af2f242cc63c72f318d51769f99320afab572c4425975b23a65d2bd8d7b10382070cbea5717b0c65c5a9bfc12f31f162deaf7823b31a1488e0999222a46748ccc5b53659a0a49ccac6936526fd5ce640885d12a0947b68f68904a3b724041db91daa2e745cc486573d87620d0c1398910a247222489158ab8bba240aafec36929b5491686692451a714c1698295fca5274a4cbcd4f13a5f620a47894f838e2e47baba5c07f010e0c8c0e59590b1ab19c4c6a585b8632616ab46cc8928e53e961958fa4ae1b1a7c384970ca67724547998fc09d5324042b68ea8b37b1a7c39792f0a4634e8c4835537b2c654da9a3c90d2dae4d1aad2c91506565692bc3cdc91b82371448a908f2f0d5c6eb8d8c3924615e0ebc1890b337a24043b987690ee21dbc99d85e312125a3448298e112214cee9da97831216557c8818902af0766f448084c9099e130426684b70ee607543b4890d2f066614cc88906af07243413384cf099a1dccbc159bd920e66f426784cd0ee64cec484876f3192240a99dc90b03aa074c3b4890d33224b3c77459bdb37a2a1ca55925524ae496454e890328ea63cc5b4926326765d2c5ac93931f06499448481cd222e2dbc0e981d5315632cc26484cf0982133425b93b50ee6241c58f973d0ed21dc4b9c876f2b962434612945d276630e4bb198c9223242dcc328b9b2f2e5fc463f8c9724ee505c4828b0b02a2562c9d18d43251632b4adb8f172b0e243487592a112224b14cce558799125de4ac395831a1e3d9c6949285249659bc68d84990ca2237cc6d86d521c2431cbc0903729765d547dd80551d7a4be48298e031f0d505e7998fbf282e3c6484d59bd950e52ac92a925724b22a7448198f316d2498c99d974b16b24e4c7c1926512120734c558cb3098213349da85b3132e3224483973d0ed21dc4b9c876f2b963ccca2e93b32ec6632485b986517363254bcb9277253a5fc4adb97791e2e560c7b399bd1f7e505cbd759bdae960734c558909099a13243b989070ede63245cd8769121a446461c8c252b962c7c88b8b5916de0754a3a8cb3099e4ed44828b0b02a2562c9d18d432b0e343c6949285249659bc68d84990ca25d54cde890f0932237c36a84fb050e636c85357af9e32426acdec055294d5d2e485955f2e954cee48185ad0f7a240c2e293b526762422b56c4991e914516480940b1d2a4512ba5d801121162ae2648769121a62ac0e9974b1b865b22ba5d8ab03a607543b4890d0ee6667448858ab8ede1dc44819575099a133c26498ab0ed224341d189031212242c3b784b71e5e5d2c1398910ae971ef4be2974b2f6562ae3b4890d0ee662ac1ce98d6af4f21ec3b98f48a8f33ba401f994ca4271aec90956cb91ce5b2a716c08128ed3b5696e90c0b13302241af5575921655d48815959855214942335483ade2635a79ec2a102d25102ab7c45908be0824113890f32c61adc489960911be20a4954956f0f7a1eec797891104e64714a6a965b1fbe53447788f3d12125ca44814f3d920a658448495e9120661c448080471f19642e48a990b138a570ab55d3832d563ba284ac52b283d502ea059094b36b240430c8719336957b6af696f1227938ce44b8887110959167dd8eed2c8a0d92a2ecc3928b962f6488847d04e65ac41ce98bd1f1e6572cb3d9671e6d5d8e61c890f24d249acbb194a2a8bb57d4622945cb2735474c9c4fe1a122652e77491370076652a7a4c90f077a3d22720d02b22dd6436c8697c89c8f0c741b496eaa3f3243c14082b122cd39169c997cea78b241c0a893c4afc71c3438797e312093e9ec3184bb22bd483ea4d9696ac2f204481650c391be1a94414958f2185471e81591c6b26f1da490451dfb0c6)))) (q (q (ReplayFast.packedGroup 6 0x469c81796f133ba148428b8957043e149c48a8fa9121209eca9c8209063a52bc72683dd2256383c046921d12023ee496e870f1fd23f3c48294f32fb93936817827b33ba149c48a8e47206e0c74b78821f1f522424cef86ad32160da413885dd0ed267843fc89012542383cafe972b25c64aa472651a7b3be2454356836904e209eca9c85dd2e2a5514b75831b2256469c72b84651c856586774912b32c1393696e8e4ca01b1164cee4fa99f522422ce0c90d08da67027d4cef133ba149c48a821512ae677c3568fa93302241c24880551e6e3c6446f872f201a4a9c2d686c50dc13ea6cef99dd0a4e2454356990b056e37047788dbf2bb6085410489570a2e1484b78831d0f7a3f7c7d495d31de21ef47d48fdf1b8236fcb78890709220154ca58f372f7e2412ae9c9010e1e241c24880552b62385c79b902129e63c64ae9890508de51e40b9890d1f9e548496e94071cb658ac27a84e91bbe0d141389100b3bb5bc4cee895b03960724cef902f12124ed40e6990b2bd2240c89b99e32bb6245410d890709220154ad88829217a3cdc81097e32e82409c7d98fbb03ca078c75e831d33025c5446295772ec253dc7a7890d0e563da2abbc5dd120253ccabb91bb0c32186ca0689050ce24d7cbba5577920253cc7ce957728156776cee85dd1205677648199dd21962404b7e8ef32de20c6c90e92dd00fe6754486846d12121c3c15082731e52185430b902f33be241c248816904965dccc8a92b32e522412bb9ceff211a3bbcbb995cab3ab2424480870f205e46ecb8959ddabb65bc4a4999dd226e3ba4cea97291211675648289070922092c02a95b133aa08d2a06d6f1121a51e44834f69a04e1da47198f68b3bb576ca4999df205e2424b7e86ad33ba37041ee940d0e1a241c248824b25c604c4b878f3d2262535487a890d29663c2497f967f330244bc461881d104241bc33891eca81b0f74482970f120d43f648682f921f940be484902f212a2404159940d0a560c54a4199e52e9a2414cee99df1052057c86c99e90e1e4744cbd8399073e51344808315120a0ef404695d72e96665419d94f32dd60d84a60918d04f613d4a94597bb2f6677415983bd33ca5034b78831533be14acba6882923a240bccf1890502be241c248824b00aa64ecb178234b2f765ec483502f85665034295831529060ef4cf299dd33be5d3448288291212474481795d72e960cecb75827b120e4acccb5502f85665034295974d120a07f40af902f33da375c0ba901ab3db5bc4ad98906a05f65ec483540d8a5650348179363120d67ae4869467220d40be295974d120a0acc05880af32f6241aa06c1c90396503405895e8a81b072c0e4974d120a14ac0af82b3209a57a4483849100aa56c4ceac175204143662958505049a123c86c59c1921a0be41379106ae9b242484a890133ba0c54aed99e50a560ef415999df0e3a5d3497d83dd2b565b241cb890d289a0e7c2b699952256524ccf189030b8a6704a7592dd0c3a241c248824b00aa642481e99d51e6e42f470b97a11dda24fc0ee91fcae9b67a4c828906b32b575c96e91d90fe6237c8ac590585661244c8259e98a5611b4237897d08d6243448299e9016202b4057890312022044aed83152bd2524c484999527fa4b74483849104964b8cc848e17081610341a259e9920614ac15999e925420c54c6b4fd1921a41ac7e88eeab3d311bc482846d121a2424cf4890908de2414236890d08d64fdccf2852b077a677c22d845310521da4483824b321267748e88315212a385c48096eb0b8a1c742b695c70b3a3d04143974d281a3bbc437902eb3d342549fe59e781ee4702cf2c9150a02450acf1c171287167862e288110ff144ee408913ab3bf244c2839781120d67760e69536b3b740dc1de87feb3b3149c1ec8466b1e31b6cc7a98f0b3af2444b2b969eb3ab09ec17b8e552dd553ce2b894f2a95752acb9f8b1f248d674e95998e71dd9659ecb38906b39f673c48459d1af4a2c7cc3c59cfa22e5aea7accf5919216736b688910b397010c97b59c9aaf614ac48498d51205385e70b8906aaf755ec48459c792062a74a3a923cb38b5f247ad8f6aa8ab3d9ca2a8910b3870ef46e7827b1d45385e1b683691c2d67061d099c0aaf755ec338890b0a5219d486150d3a1a62402ce0d44d27f966fe40e880510014296878903322c54226bd28f5b1ef155ee41490a6a68357cc2488880b36f06ac0d397a2a96f0c54a154edda5660dc41bb962aa22344448a34ed99db23b748b55571aae2474a89ec90d0ada204488f50659216177483251a184de46a28cfd19f12ca4682c55c90b31561adc89e56f3ade659aca5b5781af02244a7b5cf6b2e7e2c7cc3c5231a2165eac9188b08a16741fcbe74e45a4ba3912908cf7f2f4e498c83f9210a56b4ad448652d7a5ae241aba6d74d12095a3eb4789009eeb5d547ba54a198ba5282c32cc5d30c942de62e90b6a4d3316cc3255f5abea49a2c4bd5f5188d528ea519268a97f528c623595396f62e4a791cf2316cd3b4e7918b68a4b33c8c92c5257a4ae2d9abd3d25716d13dfe92b9258a8d751ac7bf4f79a8d63de2885d46b16c952aea55910aa4ab52ac92a4f6b9ed6442a7e3c6af1f8d489691297a6a7af0e849eb5213a4263b4aa09c69f28253c6e0a88f1aa5bf19c496f56ab929e243c7a481332709) (q (ReplayFast.packedGroup 6 0x1c1c0b5890f053e5bc4488831531ae09cc104867128c65c52b7ed7752f121ab4387903b121e5bc4486829f0a520ef4b4057898e1e5dd4bc489150d5a17443838e932dfa244ab8ad01d2e2a0d2ab7ec915303e3f7cac34ed3b14a3a4ca09c5d1303e3aaa6e0c67132d14bd688b98ccaf131744bba98612f12243c486852702d258ec488578992265dd4c0f9789122a1ab4c528e931fbe561ab93c90d22b666ac7dd5789af12243448797750d3e62942e897272f9a5bc44888dc9120a055c18c92f51de639ec48194793192370471b8f2b2bfd4bd66a19775303e4bd434f98a51d26504c88b85d12e4e3ddc58f8ed320fe2dbc488890502ae1c3cae596fd12055e26bba981f12064d6e2e8935b101617fc30297891e8a3a2cb6e4dc9863237241ef8dc6adfb412c6448c75121a243c88c8c3924b24984612926724d6410c938890527462c2c18c8cb309ce5bf44868273120a11f42e88fdf24121fd4bc6973721f217fc7ce56fd9ae25bf45bb98cd2db661dc64a8cab2b6e420478b945530a2560c9d9968ca1032a74c3c8b592f493e767ce96e6a5eb1744bba92f50496618297ad775121a243ca0992f5120a174438790811de61aac8e996f11222370ebb8999d1b8651e2840c9112eea607c486890f28264bd42e8870f120661844868273120a11f4ae5815131c61ab47a78e931fbe1fd4bc6903725ad638e0e6890502a25bc427397710a020c64b688fd304120f7ca3198e328f14bd62808319303e174497a976b0ce21ab435599692b96092cb78891109ce09cc90f96d12102147c28a82252be6385c75e92a7011a53ccc615413aeea607c2e8953d2826572c3d887f5103e240ac0fc6a90cee6292cbec2b30a4a65f272cce59303d4f6e19084e727b567c6be19864b3df35c44888d052a3a4d5c68c849920ba10accb34dd7902242fe3b4950aa537243cbe19457253642facf6c7692e71384e709901c9ff33ccc7fc596bb1ba64aac14d82918f93e7696e8f9cac1f583c87c56f384e6139cb5758bd921a0a7cc5e5803921a244423e84e704e6600cb5796f2ac5f3ee4a94c3b1010253daa60d88d28b56656bd59882a89b30b4817597bae3e5eaa8e8d7ab20bd67a60ab815131a13e760238f9ca1b3244c2839780b0db0234c36574d826e1264cb350bfa17e62d2b94c3df1d6547a63c78887112e21648f4576d8f4e5db2bb9c4fb07a247da817d897205d38b67168ee89e532454a449906b3ab1ebcc8356fd96b22d8abbac72f120550368658fb8b053620cc1458c387be0f84ca6890eb2c350dc48953fb9222243413993fb32c13a5e74b98c2ad630f84b584eaf82ae3aba8adc27309ce0d2a757c151319d62ce3ba98b2ae2b4b7495497151d5e456a8ddd3a731ad3da61dd91c09d5f3abc7ef54f784e6139c1a15577885210b4cb357e3920e054495e9054a2030a7c4874e5ba5420e843ff578daf1a41bcc0157bfa5f65c442318878a9431e9c4605649ac9255b431b9240a8b761dca2d94a0b273346c9348c95209649cc655958d2b6e64e2ae9c27305a959e697d83cf2cf14a9e1a59513068a240496e93e90e1e476272bc90508de489a97fc913091a4f9a90bc91307a241da8d3c67710f53d4e3878f52a3db1dcc81b83890fe941be3b992a107061fda87ac1ab00a6462ab87c4ef09c247fa971d07f16b64e4aa5fcc2d297d5e263879788ac770f64a204e4d86ba25d41b1565b9dd63cbcb2d55078b8a54ca975c31907b24bac90f59a58a2a6692973c90508de489ccd6540382d2500acf5cc2f21a13a5674a916ab38343843978fe49e1b3eec7865131855a05b46fd59a99ece349ccd4517987625312846c4e7330955be489919d1302465ab5cc31b2d71578629287f49fe34a841ce87fca2f745ec486561b9132586a8f9c90123e6456c7f89712ac633ba47c79630b2b311c4cac577999125de2763c4fb1d8d597eb2f890d2232243a792cf25121d42de6f190b6b03b170c385981c9c1f24347768f8733970e8cce54fa9a4e230b4ac6989728965474adb8cab192a40bea508de398723102cc6d98d28953d8e7b1897122fd37b66f68de323213ee6cc88ee8a01b240c8068491120d4036cee8527122a40343568908a01b6774293891533be40344868fb90f4e0c743dd882904e640bc6ef836d2c7a544c48498c9120140be806890d33ba255c81796f10a42145c10a821f0a4e24547d48fb90f4e0c743d987bd1c1e11b415085dd2bc267742938915201a2434283956eabc3578477a92d12b963e1c84691791dda378c89855e1abd2023470b8ebc9c1f2434139846d05424bec1ee912b1c1e0234af0921d1202242496e807f0e1e241c70b8ebd09ea58f41a592a11fde53ccce0910733d664540d88f869f73677ccee85272b0d40367d4902f33ba149c48a821f042a255c28b85212de240347dc92e72a0e3934cee8527122a087c81796f112ae3ea410a900d1f72148428b92e72a0e2424cef86ad3302230c2ee912f10422074b1d8f09120e04c4971970f21ea5354837867123d93936482970f120d541e70789010ed2541a973d53925f644ac046831b2bc24b9c70b8ebc9f730c747dc83dd2256383c726921c9f730c747dc85dd1dea3f7c8d3921725fd3ee6af48e0f243a393696e807f1fd2241448392b33229469e482970f120d4036483902f33ba149c7d48909201a) (ReplayFast.packedGroup 6 0xe74a41890ea0bb2434408876912220c6427d905d242a3f7c10788012fc655dca97503b9fbe1fdac4dc69f31362434bba981f2b7e62947499249286e2442c4dc9112eea1744cc483192b7e13ec38794b307a2139c90a8273313640ecbb598a50436083c100890523465f8cabb97a92d3e651c1af59898ba26624bc4890d0d3e5dd4c0f98a510223a4c85f8902af131c3c34f977523a63d1448753db87a24f6acc4d53d0d3e1744bba981f314a3a4caab89030bfe6622adfc5d1122656fc481890f0d3e5e24765977524263b4c48889150ed2646ca67997d1209533ead1869f299e607cc528e9320c647e498897d09da71da476955bf9d965e2448997750e1e56fccea96fd20d662bc2939906b3ab3b2c48997750e1e6754794890f26b65dd4adf870f12265e24cc989052f1a3b2c7c0931512ee5c548e9915d1d261aacb678f951dee48744884f299d965e2448997750e1e61fc79497752b7e4d6c29498609e53245479486ad24ed675648a99d5320e1ab43d690f8a0d71c3c89f91d31d261aa4355906b1d555bf62928dc72df9487628083bd120a4d84bb893212daa3ba413d921d27b2037c06e97d8a3f33c3cbb4535b9d965dd49ad8902a267092c11d96f1039a08d2adfcecb121e56fcc8e890509225dd438794b32266240c9ad83bd26c247e4a5c91d3276a1ab47cb89152f0e423c99094b4a2673b2c48795bf2f12205c48997750e1e44cc48185f912226774a098dc723a556fe76589132eea1c3cadf97751d96463c481935b12265e24cc989050e1e3e0498a91d30d5a5c24488518faeea244cbc48ecb102e1c3cc3f9133120617e44889413122a1ab4414918f0e0d56fe48a86ad10521c1cadf8e930cee52229add81f26b5463e33b918ea82761fca0985a10e1e14047c0980b1e261ab446390ab0f4e1c1c9c48f2f0e9e47caa09c76928253d4e48a861b0c324292753d9351d453b2e2e88ecb122a1ab448997750e1e561c3838e930cee3f7a739d4f3261d527ec0f9248a03f52cc78c91acabb357647755309a0be673a765c69f0ba23b2cbba870f2612149c8e957d190425f42984d789121e3b2cbba870f23a66294b60981f1d26241448883192bb60f64cbe932f24920adc9844ecbaeea1c3c765901f0a5217448e9501f9d96243cbc489132eea1c3ccf6901f0ba220443b498a523a61fdc0b582150412147c28a949f3326241481b88110ba2240c96b85ff035639caa4fc9112eea607cc528e931fbe1c3c2e891d302d65e244899993120a204418c84e7293e165c75392ef0dd6240c2ff8f530bea57f4a79930f25be06b40d492d32a260eaca1998e923b1527e2739775303e62947498fdf0e1e17448e9816b2f12244ccc989050ed20c64a598f2f20c64c4448185ff0c0a2084be892ef1116527c375998b0d8a57cc7249713217a3edc8008f19335a4af40d681a930b65144a19986323b35c3c1fa8fd69ce72444c5f930f29e64752765c90f2f125dd47658e7323b22442739cecb0b925e2438797750ed220443fb8ea7122639cc73c9249203e664c48299ef25de6294bc699ed191232cc2cb83191222240c27385ff2e763d4c2fa934f257253cc98792df035e544c8f4902b208d476618c870f0b92474cb788ef32e52526c48196c1120a56c471b8e211e564abaad8cef31dd236fc9c293612b6224042cb94f310224762cf7c3191f021404b6889109d97174476558859882491cc42592596b25e9297acf191c6d3b2e4878ecb12225ca42738d0525ea3224bc4870f2eea474cb7887691a8630e418c904b18ea346448994b31022664cc52890516165e347498f2f274652948318b1f1eee3dfc98897a724c664445b7907f222e3d146119267120651d4cde99251ae22a74c3c97ab16ee6334bb196db208649c4cf781fd041e6034aac93172cbe61dc64a8cab24f63a5c1d092cd317e66b4cb683fb244d3a5e68289111d2e5e2cab6985126ae30b4a8e8c4128723d5acf7cb1f30f24e8c6828c891872243c63a8b592f4a6144a2d8c95195649eccf79361310d67be58f93a31222243ca598a871d2e48d4ab6945733dd50e6be1968cb24b607cc1190270f765f44c9259efad1a3d5ccf75911a3a65bc41de83191f021404b319911274e66dc96b82351f6e50e411b823d091261b4aca52f5aeea5e2440898a5303e3a4c85f89029d9f4b748694ecbaf12244cbba8cb333da407c2e888110ed26294c0f8c890fee3a4c7978ecb1d9e49249889046afa31814be85047af12244ccc98b0b294a3dfcbba98a51eee5e9c9318d71163e24149d1870f0ba2474c0b587691022350c18c8c751a32244468284e7208e2dbc83f9117120666f42ff88210c0a207454e92ef2d1261e4445949f2f561b145bb97132e762d6497a92b92f7255b4bd292652ec64b7c987985120864edc611910ca08f3e04823571bae3631f2ce2cb2733894fbe9f78feea4ef19dc383510d98ea513464a910d24ee5eb27cecd2f2b9a5dec1f996aeb10b5eacc4250f99e5e1c1abc6c15102ae65a26e3c6ad12293a2e8858f5b2f55672e486829f05fe672acbad9752c755bf629591d2a2bb1aa433b915c9f034ed47c05483853e520abc4d7892dfa24542e8977530c224344878f458a520e74190829f29055c56294913eadfb1744bc489132eea1c3c35687071d265bf448686ad32160e74387903b0ba2))) (q (ReplayFast.packedGroup 6 0x12647f1522587420c549d28913317e424c48292252c96489c9cf942b1fd609fcb1e8081326641d401d83fd2311398ec5f83a1062a2414a42901d034e048c91394a724064154731847b092e38faa5dc91332ca508abe8c905120257bc11d9064a8472414c5f93a52bfa50ac95981232846529ab4fc91327966082a11d18528453b6e3568903120a2404a5997d3305e62dc48988c70f4e4e54c16907722063b6c9d6890f2d5a0e2c9e55827abaa4d92c17c679120a055c48986ad118e1e9c9ca982d0bba240439797c5257260bcc5f832b121e4f2c24c982721fd4d9648289010746011c23e973326425c1abe9c9033236244448197d326ca5a7c4878905120220a4b8c87692f5e4c4444589052e3220a4b2b831d0d5a62dc81385dd0e5e237cc81970d2c9a62fc913931b1f763bb4ca49037103a5f44b4d90a4b3771ab4cdd57bd903a5ef29b2d69f2fa62404488890326ca243cb8c8904a6cb20a481385dd0d5a4d92be9c9112d3e2404481890f0cee19e47ef890502ae20a481385dd0d5a1cbc46f94272b0e4ae446298bf2e321da489795452622181440e97d12f2a4dac96b9615257d5a7e488890112261ab4481969f0f761ef4797910324fa1774c81872f222e2414c5b87a7209631d418e8b0b29564e8c6598d4319124064be992fb106e22c445495cb1a0a35bca1a8b1f2976243c61c92472e324364bd58b6f2ce22ddcc669763208649c4ac6944b2a3a56dc6558c951bf2241448080473056666c7c6994c9bf3308cb6d98771e4a629c9d28eb70c0a4f5abe9c9010d5a240c482969f0f761ef479798b70bba640cc5f8913203264b4388910324fa5c3488b87a7209631d418e92551efe2c2ca5597a724c64e8c65994b31a863224b2b92272fa6243461187691bf25ebc9c38d051dc62c7ca5d924724ce5eacceb8d6f121e30e486c8b6f16ee6334bb196db208649c4ac6944b2a3a56dc6558c9530ee31346278e871d121de43ca934f0ff2401430298f0b3af3eec2ee84fb07a2139cceb907932915f4e48098bf244e3eec4898905008e0ec4b9695312e0e50acbe9968304fe0ff483a569f920a240c2ee94b30d5a5a7c487872f32065f6ca5989031d96412c63a8a8924aa2c2ca5597a7120a4e8c58f92472f5644240ab85dd12262a74487828709323dfc9318cb312021ab46a18c89222e1cbc95c978125f621c489a942f0fea24446828b6f32ae17fc80c98bf16ee308c55797a9319a499c7be8d6f2ec661448218fa8af03244448986ad2632240448185dd120a1cbc95c911729663b2c63a8a8924aa2c2ca5597a727462c7c92397ab2212055c4878499294e2a741438c391efe498c6598d4319124064b8c97812c4662fc3b4912f16de3c64a1799570c0a17fc5bb8ff52f52308c55798cd314e35bc9338f7d2ec65b6c6829851208664e45ac8c2d24255f6ecb497db1e9e5c3410a871121da1ab448085dd121e1cbc95c8913050e1264b2c97c5121a011ccab8f1525460ec43b9982f1c16414c2628ed2a1db244448089052572244c14384992e3262fc3b4912f2a8a50d4a17860510422074bd490ed110e21ec43e92fb30c2537cc3196b5288a64aa769d6951f0d484e91a986e9d97244c487828709326102bc4d81f1fbd526696e9498a86b244c913964b243650d49e64dd59baa374c7924e899cfe3a04b2f4e879d0e3a24b2f59479b963734792577dabe65df276dd8dd121d5a7eb4f89030bba640ab4fc90332365a7c4148903204e241448785dd0d5a244448097190ed244bc9889209103a181c302880f2f2a5a2495f91332b0d4d963b4912f2f5e4c4440e860711165e543848f4ead3f2a2492a8f7f161652acbd39263120a240c61c890f0bba32cc64486ad1a86244448094b31226436424c828716de41fc88b872f257262fcb4f8911121e436488b8a8924aa2c2ca5597a720fe2dbc489828709323dfc9318905274617746598c891a862404a598b1f294e491cba197ab16ee63349329763308231d4b8c9043225e1da42ff9957285e2a745578c231efa6144a2693651db635bab4fcf4f2e1a57b4388976b18ea412cb8c8769225e50bc40e85ff1042655c54e8aaf1846442c9338b77319a5d8cb6d90432f5235bc87693651ee261dabd4c91307a25a5476d576b8d5a24042ee890f0e5e4ae44898499118e60b4b339395279a2434c9580470762382ac20c6770bba578cc20955f121a655c3fa552f817e4c3aabbc0812e5559b6b3693cea907308cc3790d130c95de6bbc9582b1371bbc40056ed98ea412cb7658899e2e5d7cc445699aae66022c44cd7118ea32248259888ad1b35c4b4695832d3141765ac9234a473177491c56e786320ec4023847d22b662fcb7358a5921e244c27d832b2d5a0ef4c6f828731524e12b60c3191f763af270fce1f1ca53a56adb93539ae24d4a748d53b1f71655e487903732ae51229aad32126a95c664868047076209ccc70896f2e3153666e094d8b2b30f8ccac4e8b9d162dda75ccb591d715766a9f95d8b2cf07bc0f99966a9cf539caa24e939d263a443834e999d323a52cacc15532b16186a5995f332cd37066e0978d120966262e899892b7e5dd4c30976d122213ec1e89022ad5b5ab448759898d3e66229e3d3c7121d6626cc495bf2eea1c3ca5985d1303e5b04c5291d3120a3a4c82e870f2eea17448e983193136) (q (ReplayFast.packedGroup 6 0x62fcaf1831507425c649d287692126511497d8837106a57dc83a8fe3300e3cac7975445921e66341de99872fa6240448195e3062a2414b8c83a10ed208ec0a898bf0d5a51149d29435285658f4b2255e39202241411d81512de24d84489828709321ab446395e32d1e64cc97d8837106a57dc7998fb5279a49f4797876d1e4e5a7cc038f210a064c3cb1a8e0ab2671ab44829361118e5a3caf1823b02a262fcb7883bd12260a1c24c94a12d06503c9e5835b2c46424c78c812f308241d4c9993ad22aa37fc72a87ad22d245fc79787730316065490d930f046a3f1c790981b302158d60d681a92c69606eb168f26b30f2444481872f331a2404cc383a1062a241448793611226126435693f3274a606c356890f12062404482998d062a605c1de8913050e241488190650cee19e40ab95ef1fbe62fc98c8f5d1f7604bcb115987b31a240cc178910b31b244448185dd153a2404482998d0476054448796f1196630e448984991616529454494ab2f4e41fc88b8b6f1efe49849d197d30d5a350c6449019317e5dac63a904b2e321da4682998725f620dc41a99511846499ca2593cd120617743978901120a08ec35686791e5e3f7c81d85ad285a5a74a9391db252e3fd2a25d8072ae6442c5bb98cd2ec65b6c82192712b1a512cbd483b72aa1512e6b7944b2a3a56dc6558c9528b6614458f8f7cb30f243c480891312061774482998d04760544c5f976b2e325ef43b497d30d5a5114a1a992d33765ebc7dd8711110e4014b2699872c820c64ceb5641a2c6593c87888213291601e9e6890504760544c5f872f1226424cc108fe330c63cacc0393371dd53fd6314982130c6601acc3d64d120a08ec0a898bf330e4eb4b2795fca88b240448297190ed208ec0a898bf1206177439796f112260a1c35686770cf23f7ccb293192a8a549cb1196b51e3204bc0999045288a3fd49d6942b22923bfcb5c9641007646d2bb5c901120a08ec0a898bf2de21e9cbb5584192260f4487f598d98722c2ca5294ab2f4e41fc480890527461ab45cc92112f9e5d8c481910320ca2c7caf792472f56620cc4689110cee19e47ef890502ae1774659890f122612646a18c89203262fccc686770cf23f7c48281570bba244c14384990d5a231cb2c9841305a4e54486909b08fa011c0c5918cb31b31d482597192086516c9388769192a549c65597a92b6e35bc78b998cb00f4f34482823b02a262fc4899093275a3f8c77f8f19300d5a3e489832f1e9a4e540999622b0374becafb981b279a640c95c8ef3273e3ba4220987cb02f244c9f9890126c20ef4143849931be0f44c0b84fb2d2a43fca2e8ee9283a5ad421e8dff2d1e147490a581b906e20d4c0d5951920224140a8823b122262fc48983b1008e654423e925f261e5c1c7e5982104fe13a4275850321920c4cb1555e38f5e578a93ec9111202241411d815124fa1cbc356890d0746011cc3a98c524be609cb99847d2e5a4dcc8948eff04de51f4a6a91ab065a37dc85494ff1caa1b94379920d2c8240dc8a0582f8d5a60bc88156118476011c92f57d3afa61c3c35697751206170c8e9890f2de262acb3b816b2c22241474995bf2966440448696ad055e5f8c79995b112215f8e48197d30e1e1ab4bba8e932cee19dcb088905121e52ccadf98ab050e0ef424c917f0b86474c0b594a712225f2c7ef9318af970c5414383bd120a5074be58fbb2fc637bc0fe930eab6356c4911820f28c94406be995bf120652cc99e98ab8e1e1ab4bba8e932b7e52cca4f9789121a243c24c828732ae63243b79540afa75f4cc8d8902afa7240c48297d302a2055c39798aaafa75f4c48789012202465476d8829121a240ca5986ad28465e4c4885423922252ccbe994232202240c76d86ad232a20a448288df121e24041d08315274a5934afe97d1278e4e7c91396572c963c84cde882911be1ab4b26872f27be19dc33c8edf062a0e84afe92d326c220a448697290ed2220caf999af235a422c0938e9922d53b7e7ef9586af270e8418a8905274a5e4caf7823b316e19dc76f99c3025a069cbbe98ed29c55e4e18a83a1274a62fcce187692ef93b7e499824304820ef418a9935093e122478e94772dd6033416e90f4aefb241409681a7244e5df48d659c3b3863bb274ccee9205665b2a11c9112202465476d882911be240c397890f12025f4c35697d1062a0e84482964d2bfa4b4c9d28773121a52cc9cf9423278e489c790964b110657cc8d6901f024e4e14cb6902b1d3245ac76f9812a2035db476d51959db65f4c8ca8902a0730a7c18a83a3120a11f49d2922704e640e2725c905008e392aaded5bd29023b728cac90512024654af7823b20c94656bb688290d5a237c8ca8901120a011c1d194b322025db441486ad11be46544808905008e0e8ca598157121e0ef414f9793278e2442880d1012fbe243c1de98d72f26440c1128911278f2414969930e9db75f4c48189131db61c3433893c729665f4c99e8912a78f243444793c72efe21ea76dcedb12214cf6487849926793b6ebe98edb120a240c356922512062404be98edb07420c54489890529661ab433b81570cf238fc9e397d129763ccc73192dd288d38fe48289012e32243a912d22502a2440a912c905120262dc1d08315274a244ca5998bf2126489497d93c7286a3fac040890f2d56) (ReplayFast.packedGroup 6 0x514ca3997eeb19f1aa433b98cea9b31cbc34f92390bba5362babc2a52ead58fe482815104765b9acc6d1811e3966ae045836d1d7940e681c89050e1a19c4c968902b3d366441d88319333a653eb0f99aca0731ab481c870f329e67a4481594fb29e66accc690392c7e598c18a890f077a4b6c38786ad2e9e3a9c96b97a133863eec751891330c65c5c27a8505050220a485092a9118a230c488890321ee170cc009677121a5d2c398872b224e57cc44b997921a643c402a94071e063ba41cf81313225653ecd5998d207258fcb318315121e0ef435686770cf25d3c75397a1122620a4ca75979abe6225c44c902132f2434acd5d663121e66346e699ab2ca23a9cab159abb31a243c6e696631d4e244c414903900a619e433b99ab1fbe1da448893112b0e1da4c1185d110521c3c3568903204e66fcbca981d0e5614a4c88563fac7e4c0ab28d9352be6594443c91272e09598e81c966330e2240ab31d0390e1e1ab4cc696631d5e243c33b867924923f7c7128829329e66acb6095869c4b436448856c18cee19e47ef974f0ba21ab496b96c1206e4114aa08e252abd66ae48686770cf23f7c2e8804505fe2444cd58273234641bc88352dba0721c3c487998d0d5a240c2e199e925b65d3c6ef8ea7122620a481d86ad20721c3c487998d120667a433885c325b65d3c6ef8ea7122619e433b9981336540ee81d8910b367243cb8c89109d4f0ef424c82871d4d377e481903930e240e448789030cee19e47d09719122140eeb8c91272be64d54481993520765d3c2ee92c0a0770e8418a97a33386618c85093a4a07340e4480890f12225c6481d998d1bbe0e8418a86ad120662dc2ee99b32066664c9d29903317e5d3cce14ddf92061774c81890f331a24044819039204e40eccdd85dd10521ab4c5b89112e32595cbd799932f7a489c44588872f2a43c4852971709ce377c98d939ea073243ccc690d9122140ee480903b121a40e4bc486790cee19c40ab998190520e8418a890f331a240c35685dd1fbe1da4813994f262266dccdf998126aa2442cc0d90b3302244495490f11c765e4c9d2870912724b6cc8a5355a6c25ca4bb892c726a95e264879789331940e681d890d02ae19e43388677121e663448089030d5a17747ef87692a8a5ef489792091042203cbc4882926225e54384872b257e4b6c95c93c520725a6cac35039b17e2442bc4d0d9122140ee33881571202243c81d978920722442bc4d98d121e2404bc48829008e0ec40ab86790ce219dc48186ad0bba409c7ef94e10cee19e47ef890f331a240448185dd2f123fdc481903b0bba1ab40ab867121c24ae4b7389109fef3fdcaa2971912213fde0ab882925ae014cc9a92c903560bfc82a8ff71e3204c4b698fd91e82237c8f054e1b30224448bc971904e6468c04180812f7a1da498892271f0e43c416a92bf1f9a5384bf456d385c65b4abc4d0d9122140eebb6903aa1eb3e1c87a8eecaeaf011c23e82692ead40ce4149127112e1ab446394a10f4e1774cdd97692f5e20744459032a077663448790d912215b4e7e691ed2da54f6e29493dab2f365e4a0357cbaee23e42cc6d98d3236240ac3ec91307aa61f2cc6c911331a240c356872f2cee19e4be5903b2f12561a81dd7cb331a241481d890f293e5f4c46f976d10521ab4b2689030e5e59dc33c867727be66f42e18fdf204e63243b78f45121a50849888eef1df25d4ca9393612a2252da81dd98d3062240aa4fc6ad2f9620a4bb688df2e426634482890f0ba23abca4f89030e5e59dcc64981f0cf239ec3b787bb2aba40ecc4f94c9121a24449f492a908fa09ccb9b972728c664840fe999ea93f527ccc657cbb31a243cbe595e2a30f4e148c357cbaf9620d4c648902af9724444828913062a527c3568eaf077a0a1c24c890331921eec98c941d2d0a588c1b4812f1dda014cbe5917ea93f60c448155e392226634af188353192240aaf1d98d122617444878287120a1ab4af1998d120a243cbe99719260e527c3978902abc7240c397967730626324a8d981f0cf25bc477b876f0f76492481d99652a824c6448693e9206e588cb5a8273295204cc6fb9478b31b2444cc6976d1202578c1d08905121e4d84356882911be5c84be9964d2e324e94afe92d320ca054411d8769275a240c98881230e5e4614caa91a7110619e437c88991fbe5446b7886ad11be5c84a6495112e52587c46290db1dd23b8482294b09dc35a247709148a0cb2404482998d121e5c6441486ad0ed24c4448190270bba440c832995b0cee19e43888fdf2f2a201440e989aabc72444487998d1052240448297190ed24c4448190270bba5ef4af1890f1202663441499872de21ab446f976d2e42593448297190ed2240c2ee97bd204e1cbc9888151047662fcbe990090bba5ef4813872f0ed21ab441488df2eda5c84b2695fd120a054411d98bf0cee19e47ef903b285e203c9e3942b2d1200ecb0f90450b5a3cbc77b951f24323ba2804d955325a5c34b2b888b244e4dacb4497951f7650ac36e90450b5a1eec75e83ab076a402477584f72e6a3c1aaf1d5872c121ef43dd90f11e5e66eacc3c911331a20a44808905121e5c643b49311120620a435690270bba440c832995b2f7a19dc33c87111fbe5e52cc6c911121e2404cc699871206241411d815112260a1c24c97d30d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x656648895a5091a2414cac85dd02aa5054b1496e72eee243ac63c911318e5694a0a89030d3e5d8488156298d3e1cbc95c58c7922a240cc639629121e5ddebe285dd2b4a24140aa941508de011cbbb872f0d3e395c24899750542146c288981529b2440cc6d92b9100e4a8488289bb253e06b489088771e5e21d4b96902b290e57848f582fb28ce101c2078f4131d23f5c7039730ac535694482891532fa243ac63c903121a631c4039815af8a1a7c88198152c51631ead28905122a65f4487503996b24c22a0ac9013062240a8b8d4f322e15696ad2991b12055186486888f28c25052b36d991333963eec7d8f86ace74ebcb39966c9b87241411d831909ce57f49d655a5ab4a370c48855a5ab4a243c81c8915318e5bc448698e312215bc6480870f318e5694487824b120a4f14b78890302a240e448a81cd06321404cd5891122865b44808851f0a2a082496b90a3261e53cc82d8fcf307257fac63d8c7122150061439400b18f370cc6358f3903a20143fc4dc3921e56944818905207224546e185dd0632139cafe850133561a7c397990325724e7c913974f08ea11ec124825103da63cac63c901318e240a94ecc892539428e0d590a2a1fb2414486847d21fa489c02390f51f0e4e7c06a92f6adab424cb4559d38612674a6e1d039122a0c64ad2890f1b86241448185dd0e5e1a7c81c890f2b4a5b54a8d92b932065f14b4d913327221dbc3b895cb20c6596cccc8910a2675a6c81c89152daa243cad2890512061774c81951b2266147cb78872f0d3e4ae4cd289109b87436448859a5920a011c0e6824b334a14046e19611317e4c3c9c590a39dba428ab4dc9032b4a2414b6a9039122a243ca8d85dd0e5e1a7c95c9903049624343b4939112224f14c5f969aaa37177448a85012a36450c48856d5a072245418c890f2b4a5b5448198c71202243c9c494e6adab43644885391a06e0ef478a54e7920a5c64488538992065f14c0a90630d3e440c7978ef70cee3c3c2ee98c71202640c81c89152b4a1404482890f2fae4e24a7393611e824e44b6a835b026207b4ccf4e35922604bc71a956eab4b2444ad28913120640e495f890512061cbc34f85dd2576243c81c89152b4a244c27d83d131ba485c24c9841050e0c64bf584e7318e48e448098172bde62fc9cf8dc12f1d4afe95f89012fd660c2c52d92931494afe4829719121d37067dd90373291569648895a5196624146e08151257e08ec4878903337a1cbc58594a51efe445c5b792610d3e4e8c81c8d71122a350c644970d18ea5b9c82583192e32308c58f8f772f4e41fc9338a9d2a3261e4bd58b77319a528c821927118725b6cc3b8c95195656dc78b94552b0651ccbe18c41185a61445ac97a4aa333a24a8c570dab4a241495f8903121e5c64be285dd0e5e1a7c3b488072fae3c543d28821103a3cbcc96970d1fb61c44443936b2ece248446a86dd0ca25b7499b98131fba5d6aad2cdc1257e243cb789039122a14a44829361122a0cac0a884e707425ca486d95a52ab25fdc9c5808124320d541a697451bd54afe88b8b6f120a4e8c5858a872956240458f92472f562ddc4878903257e372481c8d71122a0c64c92978b1eae614488c8cb3294a5e9c83f8f7f24c26334932904b18ea51d46a18c8918725d8c8219271311a61dc64a8cab2b6e3c5cb469457153a41727abc90527462d64bd259259b922c2ca5294ab2f4e41fc7bf911716de498448293a3163e491cbd58b77319a499481c891512064afc18c904b18ea17744878dc12de266f4397869f1a863224b40890d18465d4ca519519208649c4c929851185a513464a8cab18723104be194731eae62245438901163e240ca3a8905222e2dbc9d18b0b153a2d6491a59259616491c48293a33249372681c8dc112064afc48a84e7063224042ee890502a2243cb7893a3161635c4294851504125e2c6e4827328c60d2c95392f9075253ccb97930f28f206b40d48df72d315e2e65994a529565e9c83f8f7f222e2dbc9308b1f248e5eac5bb98cd24ca4afc8258c750bba66f4397869f1a8632244868c232ea6528c61c90432db649c4a8c9877192a32acadb978b30a230b46208f1728aa5f0cb5955199d0e597cc04981320520db4c3195189bd70ffc1fd8deaad030ef414f9680a57f2404c3886790e5e607c38785dd0d3e5f14ca28f0f1016557c79790630c2e20049e9934f0bf64bba94ed29d1bc63252c32cc89209649c26f1cde330c937066e08910b02b39d473b86793029370648198c712022414487971917322c2ca528903318e2a24a5597a720fe5f3c908890527461a7c58f92472f56620cafa872f0bba370448092b9220648e438892bf153a66f45b7890f207235c448a8d43191247e463a96e72096410c6119271185a5134c4b8c951956393c18c84e7317e32241d094b7274a602472697c328e63d5c78b8d051a86514cb8e8d43025e3464a298c3918815c7668c8499050e13ec1e8971c9c9f32ccadb8f171c9e55ccc5a94589c9f3224c048e4d2f8651ccac19454a6cb2404482890d008e11f49b2829f0746393a726cc39188147e63b486790cee1774397869f2f8a3c3c8fc9063337e4e24a73882126225d9c490936b1e825a2446a90450dba393441f9524ad3363a475e529b96de515cbe1929b316a3a14b4c545399125404c04927f2f86) (q (ReplayFast.packedGroup 6 0x498e7bf9262a50f35bc94352539ade494a928cd6f24a15e6e6b89286ab0735c4929573f9ae249428a5d2dd2295446e88d8f23294a2c9c923973f16c64424be796db30ee325465595b72a3a349c5bb96bb185a3104be18c7d1922329cac18d0d1a4634f486a979b24b2498c93394a3208649c4ac69283209e3e1480a8d9ab2c365844885561aac2241a852d0a5122940367e6900c9cdf39bc9e154618cea5182b28d83b2ca15d26ba48912ae9b5d344834e2b8b8a375ab71d6e31dd5467e4888443233e38ac9cd5571aae2242aba8c5c52ea1408681091aca187430c48a4f1b9e362412b08c1512c215c3e18c970eacf30f64b3c5773aee62452a69c31d29a5377628b8ddcb3c70adccf1546ba21651aa967c29d259d38de0ac8e36b32336fccc84e799cf2647aa60d4c1121d442ea55910ab26b24149b08041326a0e84b88814f316e58ca747d2fb25fa3a3c191996cb0532d8cc14512d879e123489654db9e8e3e0acb5c913093265aa6f5c2711bd5396672c94da9c3f660c9a18e1e9eeb3dd4be451cd814e4d8419083a12ee2139cacb9321270a47341358e1b2d5e0d0c959952ea63b4c740fa5853a08649caae9c47d2ba558b6b169852a5c363dc3da92e131ed5696ad29102a5c31ec47979102a35b46b47db8f1921c25142ad2c5dd103e19dc43b86792a7e1fd2796c9030bba3cb2b58d6b112215e36bb2981f2a113a4e0e99222a60f1c3c98397751d255d3624c8053326a5d34870978cac9358accc754e9a9d218c4b24513f8ba21c3c33c9775227d4ea69d495a525c2244448993fb318e59bc9d495a507b21c3497d94c90f7a1eeca6893012af2240ac63d8c7120a632411d891327f61ab4958990b2b4a3b949d492fb02d23eac46f94c92552231448897210f7a1eecafe897d1cae62fc9cf8e4b1f7650ac041890d2a260eac1d083b507fe5234c1a94ad01a206b40d4912b011247f448789031ebe39a448f8f0b2ec16326480891327f64ac49d492fb29921eecc648902a5634ea4ad283d912214fee9d495a5122a0f64488500da59e3ee29d4c911318e56949d4900d121d5d86356990b2ec220a4cdd93fa9bbb11ac27583b523b94ea69d4991b1205584e488966b28554ea69d489112b4a631c0b489052c26395c11d98bf1f763774958891330be537cad2961312224ea44828ddd318e05a4958891330be12349de976d2b1608ecc5f8e5732b22c2ca5291170d5a4c7c481872f2aba3fd4ca894ab18465e9c83f890f16de52947bf926124ce2a24a55872f1222244c80c848d1a3608ec6598ee5209631d498f8d051912576cca582b721b62d646b78b6316ee6334a51904324e256349f38083153a3db48449851289a30b464a8cab2b6e582cac194732d46530cb5c91db30fa3884aa985032c455a8e1438fbb274a4a843fc8c39206e580c620940f208a5f0c75b98a6a7cf244c14382b71222576c2468fbb08de4f9cb5190c902660c6caa354df921a60aca6f52b1ab4a631c0b489112c26395c9d48905047662fc7dd995911be4ac4cac88df2eda56944828ddd2b162444c6381692c26395c772846f27521ab4481872f31e65824bb08829204e370cc968e3327161c449b5890f0dba4bd487452b1921a6384958982b076209ccabb8f9a9bbb24446ee95a532b2631c10f81692c26395c482823b317e1ab498f89030e5e652c48754df87620ab47cd96b92b0d652e4899223091a576cca5831b24324d9c822992b27ce618ca6f4dddab4a631c0b489112c26395c9d48905047662fc7dd995911be3774ad299592eda240ccb189112c263b949d4876931e658226eec90d25626384c1583b1063a3e6cac3c0812039582635697611052582481399bb1c6623148525613aeda2404b0989112b0e244cad2890132b25db4c63890502d2082410f92231bba2404cac976d1dca1da4408961720ce240c79798709bbb2434a318903121e1cbcad295dd318e1ab498f828728f263246ee98ab06361eec98c9006ac27557448158318752456aac3d76d2b0e2404481955db2b22444c6395a50e5e6324c0f8e7b0f765574c185587ab4a6564cb189010e1e561c3de87bb2c26240abb6d5a51222241423798c7320a243ac8ed0db24293fd65578aad2ae63fd29d4d3a9323a631cad28ee532b21ab4c85976d0f4e231c488911d12063b14bb5576d92225694c63991d12262414cb7890ea25b11b489653a9a7525694cac87a71dca5db4ac0890ea7536474482576dab4a6564cb1891130be5db44895959b2b2646c4815959b18e56944888905122a149c487932f05620adc86d9844a4431da4c18c90d1e7a243a9fdc6ad0ed23cbcbde8e332149635669d8e8921755056cc783b5075658aac63d8c7282a63544815975a2f257e2a0ad5a5318e50544819975318e1ab4481872f2b4a4fecc18922132b24ea2c18d5a5318e5054486983112061774b2c9974b0635694a0a98c7306265d448157499dda09fcba45831b18e240cc189777305e24429d4c6ad118e1e9c9d458158266426acbac6ad0e5e4884bb08910aeef2444c6386ad12061cbcad294152eee5d849105777aeda631a9fdd3fb318e1ab4481872f24422444ad2976128294feec63976d12254ac61d880470d5a244413992ed256252a4153808127f55b9e976942f285548e60659180b18f631c34f89030e1a48e2cbdd97b3105) (ReplayFast.packedGroup 6 0x57c4a0c95d10ca251428a9c90b240e454c05480a52b2d5f9648585292fc94c06980890ca2c344bc7ed86752a7d612e273984aae8305a40b59954aaf31714a5e4dc78e5a1ccc49052a38bb64a8ab3cd53b2c5d4d967249940aeaf44dc9974f05a6163c14b7252b99e425662bc6d6531e6563aea0c98eaaaeb594cacf56e989ce5ba298fc90b02c6074ca9a4fdb911e1da47ed5129af6e51a4acd51cf8f96473aaa5d88d185a6194620958d2f8649fc94e954a9eb35bd47ac9584b16f41049fd576f8dca5dba8d5c26f23553dbe0db918aaabf06440c991f4b207223c9fb995ca9a3405c8205279ab6e561493c97fb24fe53429fdcd0527f54f969f291809dcb34147728910ac675634b195355a6aa4ea4481881f0bba640c78a876f0ee25b3c3ce97652abe1dcc7b7880d24da628c4868911316e646c48158b7920a11f402398b72312048c894931f2ae9640e9aa93a91206628c48685dd12221a7cc8d872f32062414bc692b92eae4d9448751479a0a24444898d1b20325e12c39cc7d30e54d5648893a926aa451cb3c83d91b8d451e8a39579120a24449d4974109ce240c2ee881f22c2243cb8c831931ee240c9d491472e8255e44828911121e5c6418c916126aa0f841ef83a12642384c408872f0d3e170c9d4981f260e42fac7bc36d329145869d489030bba24448a3974109ce4d5497d9579120a243cb8c876906324584c7b89030bba640ac7bcdeb2a2663dc273936132da565ac7bd8f72a0a1ed43d894fb1e5e0204b2b96512b2e489c77880551dda4a14b678e5125825354b62950ea2c3240c2ee93a9228e5d04abc890512224d5448797190ed20c6497d931122c21cbc2d99903222237acb4484e732da4b32b44d8f32a0a203cb444deb9bd624129aad1472af2241448893a9121e5c6448185dd26aa05543b4974132fa0c6472b95051b964a849734e57a6aa55e44828155121e244472b909d09ce0c6472c983b1dd94d569d48903103e1774abc89051222243cb8c91472e82139c18c9355258e54e49aa89030bba4ea4abc89051222243cb8c91472e820c6484e83a1262a4734709913f319e375a963c36d329154e6abc909d2752451cba08911120a4d5448185dd103e243cb8c831909ce54e40a9977109ce0e84b57826b258e4c849ec9856aa730db4ca45355aaf2241448893a9228e5d0427389030bba243cb8c87690632396484e93552a7263dc3da87b11e5e6554b25994312061774c815943a44e4e7c7768f1b12660904121994300a665a4ce98fd321c213e42789560a6ab55e448289112752451cba0890f26aa4272ce9ceed00a6674aba0c9150d5a5d0284ed579120a24444879719228e4ea434f88e71206177440f872f0b66427436d91112a5a055472b84910ed240840d5914d1e5a3ab477f8eed010603e4abc89050bba58a434f914712224ea4ba095a532fa66248ce55a5ae8265f4ad2552d92061cbc9d485dd121e16cc888914711ce1a7c36d909d2a5a207cabc890512225c643b491e72e8258a418c8e5928f6453475693e1010603e472d87b50f623cbcaf68e1323b60e84a8253e1a28e4ea43a89579120a1774b14990327c21da42d9881f11ce24449598eed20424c3c09195f3008e3c848c2998b1db261743da96caa33b541498f91daa8f74ea49838e2aa2ab40acb7154a78932529a72cc91104e23962cc4d1472af2241448893a9331267b423298e0a28f55e448289112752244c48185dd228e4bec1e783d112f60f541e989150f661ab48aa915928f62314c318137121e1264b8c919d0ed254e481e99bf04fa50bc9b0945d326a3bb49598e8f02460fecc1a81572f7e66ecbd78ee31fd9451e4879135228d5176a2e8f8f1c25451e4819579120a244448797190ed24ea48a387b3285e244c24c85dd28f64f84bd45147aaf2241448989152ffa2444273890f2e321da49d489030bba1a7c39785b32c52640c8a3931f25aa0c64a8291ff25423e6437592032e72384c9cf5147a752240c2d9890f103e17743979147320655e448296290d3e244c48a97fd12225c6424c97cd25c2529c1d08321273e522c70952d5922a4d8429492d4a8f71ab4470872f0b6651ecae086db106a20dc36286c12c5a19e499653e18bba24144889629320662fa75cceb91859522e1ca94369c27020c709948aac5f66447c4962eb23f31f493f8c91250e6244c8f4e5b9cb64e92b88d27f2e214a0694392809dcf3b9c9f08fb0a3fb0c2c8e0548d96665c7c33e93f09dcb40549ea924d2e7e440e8818f72b2173d6c71352b1ae7e3dcab37d79b2cdd63261d894f6aaf3646c481530180860bfc8d54f759ed63d6c7ba53fb9a1a4fea74ad27126d2563474a54d1af3634ecb37d66f1ef553261359512a7374a0c9cd526198fa4982aa5d79b2b6e552c7bd5785aa3a5e12b37d24d2e7d5b66b6c8f72aa97552cb9f5633a6d258cac63d3692db35b64b9f53fb9a0a244480a93d5249a5cfc7bd9103a09e54be941951d2f93406468c597b9a1a4052a2dd87728b63a1ccbd5261a4ea3244ac692612c6749fcadb9711a50e647eb7f92819ee634ec94051ada4fe5bfc9cdd2871a763dec940d24d24a141066539040a51f4a3c69c4f679ece4a029e1cf671a515476a8e9280a02b54746944f85992e32b293acc9524e9498664a8cac9eff3dfc9305259a4b2498292ed25d24c1))) (q (ReplayFast.packedGroup 6 0xdb49e791b51a0a31d492b907f16de445c7bf8b9b2f9e499461194a32086412c938958d276a435c78c8b1f333e389c584954d30f2513461697a5277546d6a80927f236963566829355121661140e9890f03aa607c6598c7529f62d6492b907f16de445c7bf8b9b2f9e4994b368c232946410c82589032cf2563c811890d1cbe3224938958d31aa1da444784f7286e3464273970f063247f49aa890b2cda243444781d303aa607c6598c230632139cafe9863276a50dc68c904b18ea59e4a7d890302d205aca4d8d43110209aca89835706da32249e792712b1a485c93f979b1ef65cfc9268d3b2dfe56dc9b4944d2a9a2c7c71351fda64a47f49aa932509ee618c9da84e70632240c48586e725e25744a64823f091263a4a488f1d28660eec135901d21b6036c06695b305b247028fed5752afa49fc8da91371bba57a499595b331d2524478e94331e420eec815901d22d6032c8fe53bba6d25bd4adb986f27764fea8dad04b18ea350cbcd8f7b2e7e493469d96ff2b6e4da4a26954d163e389a72fd3b509ce0c642d983572a2609ac86d8ef12a5639ec831557d8632660c9a1957d286666b2a95c7690b660d5c73d9155a2aa544a90bcd312a0220ec86b58d598ea4d54a7d890b16b2495c83f8b6f222e3dfc5cd97cf24ca243cc22966d1846528c82181d303aa607c659902330c64ed4a1b8d1909ce0c648259679120630e458f98d5242e02a41059091153a57a4a95826b1a86544c1ab836d30ca322472f8d31236a540290bd3552cf22e6ca7d890b16b2495c83f97cf308a408c487966d1846074c0ea981f196631d45b791171efe4994a51904318722c7cc6a8d05121a1da444784f709ce5c3c18c9325242e44dc6ee95e926560154ad998e9292266bc790902b061645aa90bd355264a242cb368c232cf230e4b6d8b1f112e22644868769111e074c0ea981f19660c6427395fd09ee618ca1b8d192b1e53ec4818d43242e1b9c372965f26ea203ccaa92090cea5234a9f8e272a9a55d4aa55217abe64d5448581d303aa607c659966d121a4ed4a1b8d190632412c63a890329924bbc97886dd0b66546441e8c8930ee485a8dac83d21ad55d6857950128664e929bac6e50dce597c611890d063259e49aa94fb325e4dac4029375223e642c815856b2a9a544c82483572a95485e6988e94b1ab341418c84e72bfa242c0ea94371a32412c63a94fb02d2526c6a1826b2a260d5c1b68c89279e49c4713958d2a9a51346169369188256dcb7f93fb25065614bcd8c911ef631f4b9f97c3249a651cc6a4e5fabe62c7cce2954d289a30b49b48c412b6e3c5c93f979b1ef65cfc9268d3b2ff656146488c7d2f86313479282db217953269da84e7063243844cb95d10db208fc78c98f5331e015497294c921b559e6489967907a22442b3cd67912065f1472f890f0f4e4d5448592170a52147c28a84c72cce55d448691b5106e3ccc48895cb28d20ec4aa951b59cbe240cb3c87a726aa242c2949667121a5f14aba84c70a2a147c487891309f6426c78c86a51f7e572ccd192091016554c48852179222244c90b9214aaa76644489849921fe0a1cc6f84fb1f6a10f4aa9999d014a4e2ccb58043236a56649bc8df707760d6a6faca9d1ee9397e489935512165fac4885679922659e41e88910a13f1454272909eb2e74b94cb98fbaa0e70c64a89907330b55c961279724acf30c6490b891309f6240c9aa890b1222485490f85290a3e145448798df09320a1cb4a98412cf2554c48686a50ed2397c4588835115620dc451965d285e5064b73954500a637d48bf8239048e06dc9f2950c9cbf244c27d921712224bac9aa890b121e637cb3c890d0ed2223c90f86a5242a145428f84993082554c84d8f192d2a0c644818fbf286257eca1799ad00a637d412381b720a937d621e93511e3a0eec18491c0a6df4a8c79954eda27a566290bd355121607540e9891309f6240c48883d1242e243c24c828721365a54c20966d1f6a10f448694ed116220d441b941926de599cc2199292d554dbe9aa890b12ba13ecb36890d1162240c41a8837283255149b788ab099e1da4143849903aa074c9da96e7303e014cb2e87f522fe50946fa8e5f2e4637bcc9f820b042e4152a76d355121624444ae943712254c1e3ce984ea42f4d544858903242e5f14489891107a2074c9da84fb121e1264143909b2d2a610478c8fbf2b9659b44868807260e1e9c46394ed314a4822983d3551216244c488895d286d59b60ea81d32cd94976aa68c2ca42f244c27d8911242e40641e88d0526aa242c0e68b5929f6495c83f911716de49745cd97cf24ca07540e9895d1a36240c63a930720960c6427397af1e3e19d43368b1f1fbe243c24c96952f063a44c0f9371285e24346118cb31f425ea470f94a31512651c71390432a9a513461692732b1a49fc54e923d2f4a5bd4c338c7d30d256dcb7f8d3b18725d7c94495851a1a4f449cb8d43226e576caf4909128095ebe489891107a24c1c2739355121607540e9895d121e1264b4a97831d226104486888f2f5e50c489b95db2bd250fc84894050806616a73dc5d71cf654fcc1e914b29b953ee54e9754a17f181430386deb217642ca55530792264d54485895d286e2442c0fd385283d384e6a1924ca6430f4448858ebab1e572c87198eab07f14a440f983eb1ef) (q (ReplayFast.packedGroup 6 0x3bc402a99e3235e4c9499599af1fbe45aa9f1d3e3255a54d427b90e131ea534c3dd942111824824c0988c3100a3d1c838892126d63e0aa69d6790d4a237c98b93551216223c3b497411e12240cb0d958f28325ef49b592ef0dba16b4775994128c2407c30292a125ca1fd4a6988a5218143c6b3c958f1cbe20a448793551216223c3b495f3236a308c61c8897163e5d0478489032c361a9446f83191a86429cafd8675285e23049d288c31a0a5b948788c7526aa53ec5b791171efe2e6c937831909ce57f49e78e272f4e41fcbe794a32086242c352904b120602b4759941f056a4c9486e8b5921b66474cc28b0916c64f8cce092071a3213dcc418a9d25e208fcac4944d185a61e4a80927318825e94be196f5247d43c6904880521e24dac6e392ef0dba16b44238eeb2026604c7a38ef89f43221444186750a4e42546ee8fdf1f423cf4659942f118234145448c23274a230cc85926f279e5e9c83f97cf2946410c61c96db2a564d5448585271e7a12446ee95db2e82139c35288df0632240c0e981d50982436c84891372e4a0154cf191af264a4cac8b59520aa5748549f192ad2a6a346427b952b21c2091cac48f0519124bc454e987724e24da4720923d2b1a56dcbd5927f2dfe620c69d8c2d18825f0c63e8c912b0a34346918d3721aa413c7bd9293251a405cbaf96f516b25e92c64c90d319254a4cf483b104e6666c0418dcd260251fc8ad949b2a4611cc23c877306ce0dacb12934b2be64c4c839516badce3c84a488efd217a40ac870916b25e2422a77cd0711f0548fe63e975f30d24a24c48927b2dfe547469d93971a6e348c6869041202e48fc644903d151146d69aa890b2cf25d0435288df0632240cb3698c92a5267a48da92dd1df24ab497594470a3e1454afd935d23fa50844cb98129cbf397c48854fda5ca53f29bac3511c85397e9aa890b1cbe145428f890f0632139c9ba998b26aa242cb878e5f0a3e55f418c84e72bfa5fac68c90230a5232cc2938d430a2a243ca7d8b6f222e3dfcb3c958f209631d44818b9b2be6270c61c8b1f236a308c937890d1c4e223c3b48fdb2f4e5d0433a8d0520fe5f3cbb196db2086561c351975922aa3224938958d26164d54485890f204657ccb3c91b5121a341472f8529196631d4a7d8b6f222e3dfc5cd8c2324de2c7cb87851f2afa389cbd3907f2f9e5d8c821904b0632563c27389c30ed2149c7ed86750a2a350cac386a322aa3224938958d135230e4b6d888f2e8257f4c3197eb1a32240c77d85a72556479441e86d721c2621454485c50e3a20442b693bab10b341458f9885163e516c54e923cb10b4da4adb8ee52dfe343494195852f3632447b98c7d2e7e493469d977b328e4004be18b09310947969558efb26aa242c48790232be659e48da890d1a0a397c2948cb318ea53ec5b791171efe2e6c611926f163e5c3c28f957d1c4e5e9c83f97cf2ec6410c82583192b1e139c4e187690a4e3f6c33a85151a86561c3519155191249c4ac6975918725b6c447974130c65fac68c8d3123ca308c9aa8b9b29f65e9c83f97cf2db634144859679163e0c6427395fd2fd634648258c750ea63b2464490b924e22a24ac6927f2f363dccb9f924d1a765bfcadb936928b62a7491e51e5a4fe4794bcd8f191ee65cfc9268d3b2dfe56dc9b498772ad255ac7929589269606c4cc7530ba6162434a809049274a15ac9508ecd285d4c2e93f979b1ee65cfc9268d3b2dfe56dc9b4987728b655acc04958926164e9499298d3324d662e9aa890b2e1e397c28f957d2046618cbf58d190a5232cc2938d430a2a243cb3c958f209631d4a7d89031736223c3b48fdb2e82399ccc588830cea341477985d70b5a1a8c58f8e272f4e484483f97cf29924d545cd94fb12165c3cabe8b1f1c4e5e9c83f97cf2422408cc3197eb1a32139c18c904b18ea240c77d86e721ae576490b96151e323224cc792e52a2609cc61194a3208649c4ac6927f2f363dccb9f924d1a765bfcadb9369289a620c5ac8b62a99347f461194a32086532472092732b1a49fcbcd8f732e7e493469d96ff2b6e4da4644881f22c14dd6486952933d20ec4139805305fe010c980915b08e64b94a48918b81f6462a720c4e706323902a64cc23289a620c5ac8b62a3fb139c18c9355121667a41d8827300a60bfc021915b25ca40848c5848901f652429ddc59d0c2a17d28aac35722a9561e63a935529f62dbc88b8f7f1736242caf99679236a308c9378b1f2afa389cbd3907f2f9e5d8c8218c392db624343b4888f2e82270cc3197eb1a32139c659958f0632412c481952b31ea3224938958d2a3261dc9b495b72dfe4a0cbcd8f732e7e493469d8e419a5e34c4a80904908a2372c9d2856b30b64a847205519acbe603ca8c557d96622ccc0dc957cb1eb57cc18c84e72bfa240c9aa890b1df6169c37390d725e2585478c98f5331e380402a92e51dda544cb0f81b3036209ac77494332b0d46d618c952933d20ec48ad805305fe0d3c1a8917e9cbf397c488561b8e662084b0d58d5a89a61dcaa68dd52e3e389a72fd35529f6242c5ac925720fe2dbc88b8f7f17365f3c932890f2cf2563c18c904b18ea240ca1b98452046139c68c81d303aa59b4c3195fd303e24346118cb32946410c6828e5f191249c4ac698d50152082c10b9091153a57a41358d432a26) (ReplayFast.packedGroup 6 0x201c4478c3918462e6ca7d8b5924ae41fcbe7911716de3dfc9379763163e439c4858f931a3250646a193bf014a565cc2253bfa10634149aa8b9b29f62d6492b907f2f9e5b6c481911716de242c903823b047e08e458494ab248e2d8cc418c2d216e31049df930730165fdc1ac8f34a77f3224c3298e926d249ecc988cb330160cac81584e707425fdc040959106aa0d32c74cde32f860c64ab4956b31d25b42c98cd051d2a4da485d95b73306651c9fd97a52f863d62bb7d3551216243ca108e5f12065f14b3c959b1de25dbc05295973089481692b907f2f9e5304c418b63163e6712bb7c90f2842397c48197c52cf2566c7788f8ab1df207c3ce98eea69f43bc5b154219cbe59e448193551216074cb3693391dae508477b9090a8432434403888f121607549da958f2f8a572c76b8ef70f4a20ac3a496192842526c8b7934f2ede243440392f12ba257bc90299311102211c42190d6aedf3bbc327976f2bde1a0cb3a884311014ce64868807111e563cbe295cb267263aa76bc90d100e223c0ea93b52b1e5f14ae590e32b36650477890e71dae436cacb902b269e64649df8eef0c9e42fc8ba87c10f8643029dfc5a725e24efc2fe91cea3df1cb48f74f8b8632612c7c596d09f2713ec24c828707a23e4cb6381331bca47ea922d24522353e2e1d884e70632020479a83551f15397e9aa890b0632397cc6a824b039a1404865909f098a54d40b395951221427e9aa8e5f31aa59e4481891106324bec485824b0a020734b4890cb121e427c27383e107be5ffcb6895fd2b2e58bca4d90910a3e015448693251faa3f6c3b4866d2c4a57cc70b8fb71e6e42f4a89902b07ea0fec8b099ab1d7a41b477681db26da37c49e0937928663da2c6ace5f06324d5448598d5099a12fc26284b51c822434b9e8081121e6644aca89109c8324449aa8b9b29f659e4c6a890b121e2c7c72f84c5099a223c18c87692e8254d454e99c52f4e41fcbe792110d4a43849ef890325e2597c784961b096a563c88b8b6f25f6412c63a83d107b20f841ef95fd1a32350cafd93112c5e5f9c61c96e3284e50bc6118e4116122d648218d0511864e94c3c8b632dca59ccc6397a5310649ccb7a9457247d63564888c3926aa242c48794fb222e2dbc7bf96792b1e397c97d8319209631d44818b9b07a20f6427383e107be34646a195fd212258bc4868c23111e1da49378b1f31aa34148a985290a3e145425c8fdb2e8232cc33a932531925b8c82190ef2f4e41fcbe798c724e6563493f979b1ee65cfc9268d3b2dfe56dc9b48c892a7e4584a7e942f20560154a5480812bfd53f672f83d90ed24becb1295f326aa242cb3c888f2e82145428f852909ce563c18c89032b2616cc8b094fd2041454e9aa94fb222e2dbc7bf8b9b12160f841ef962f184649bc84883d91a860f4468c84e70632412c63a96d122a613dc277823f04722d64abe958924ae389c935907f16c6410cbe79883298230b49398c412f8631f4c3499e8a1df2a74ce258c7abfa31d4b6d94c130ee620c743971f1c4e2d645b156e3987249acbb18e872f9e5c7c83f8e272f4d45867ed86750ed2207c8b085d72dc5635672f93551216243c1f083df2c5e24343b48b1f29f6445c5b78f7f1736308c937888f21220f646a183d11a32139c61c96792b1e4bec18c904b18ea240c9da895d03aa12f486d949b303e2d647788055264a32cc92b907f2f9e5d8cb6d90431a0a6354939958d318e43844cb95d121de08fc814848929223c74ae6502999661da497d83192096265c81490e12ba242f411f9972a0535734a8958c79966412c9aa94fb18ea2e6c4858b5924ae41fcbe78c232db66354939958d12ba4ed4486967912064bc472098c724fe40a4bcd965f1ef65cfc9268d3b2dfe56dcc348c7d2f863104c85925cab9b40acae6927f2f363decb9f924d1a765bfcadb9369191239ecb7158d5b1aa3a1cc3b59e9a4f64864b7f92832f363decb9f924d1a76632685795cd2921486682595b7312232cc648981f1e624862c63c319209631d482285b319123af4938836d2b1a59cc93f8e272f3655347bd944d318d397e48893551216397c86581cd2d221404b3c90231052243cc648e5f0a024d544859023039a4cfc294890f0a2a147c865824b063257cccf496792be64d5448581cd2d22243c18c84e72bfa20a41258903111e1da485397410cea19b470b8fdf285e48249d2901d100a645496e866d0cea3f7c7848769112e226441486a52caa4daca2397951186438c38b872d1dce1a5ca10911529b63bbacf4c90d33d2666c8068053293643eac64d6250ee61da448699e9076209cca3f4e5f922259e472f882906324d5448584e72bfa243cc648e5f26aa242c48789032cf2586c18c84e72bfa1a9446f882929f62dbc88b8f7f2b1e412c63a8b9b111e1da47849741163e3e849aa890b2cf2223c72f890f0ed25d0478489032c361a9446f88292b1e0c64af98897236a149c294851f0a2a12ec7ed95fb0cea230490488c3100a4dac6e392ef0dba41142d685b3108e3af477591eb20264b943bb877d3026407c7a391caa36b59e4ac78e5f1052243c9aa890b111e1da4af991b5112e5d0478489032c36139c35288df063243c484a8ddd10de4f8c9aa890b1bba576caf987692e82139c35288df0632240c0e981d50982436c84891372e4a)))) (q (q (ReplayFast.packedGroup 6 0x240cc5f84e72fd6237c71a8dc31f765b9ca1487bb31ee5094ca44e35825e110c21d5679a6aa242c98f89050476054448996790ee61da4486890f008e0ec4cc8953b31be12641438e3522f63ba4c6d97e6acf3244cb3c83d112215f9e9c58eecacf34d5448596790a52244c27d8319263e24140a88903121e637c24c82872d2a43fcbf384b11cbe084405295f121223a44b0392cb1b82243272fd6792fce12c4489890f093243fcb4a84fb21364d54485895d263e241411d81511faa06244889421b17e59ecc2d57e7a6aa244c48597eb122159e648984fb06324d54485931f120a0544b3c97e72842243cc6f89112eae07549565691a1224372bf3c4cd07d20f9cbf35421a63e24149aa890f31be508448689132d224d5498f8905121e637ca108c232cf2242c489849921fe5a5427d909b050e2e6ca7d8b0b153a3dacbd3823b29de41fcbe7831918ea054448181d52c3a12dcc0f8c2d289a397c10595f1212254cc9658dc09cbf31d49aa8b9b29f64c7c5858905153a3dac485823b29de4844bd3907f2f9e308ca519043209632cc5ac8f191a861a9488b8b6f1a36244c0a893a3120657447e48b1f191261e49b497a52b6e5bd4c378c7d19222444682901922495a4690a89109b834004bc78dc11dd950864858151201a4b3ccc880a521b959e69aa890b12265fac4884e4b8632241411d81512d26392c161847729214496b7f8d3b249a49ccac2958d1a1a3d9c6919124a63f4c7c4868769263e243444796792b1e4d544859421039a5a441258e5f12065d04a9a85291fb54c7e9aa94212cf2397cc50890b039a244498f8ef7281a0f84b7d540d921e5034485531fa6aa5084b3c8e5f12160734b48958f12065f14ae5931f1222628487198cb1206397c9aa94212cf2563ca0c97c52b36572c48585291e2a37f487181cd2d2265549fb890f12223f6ccc898a10a0244a43d599cd014a57face6c3b1339944a6481967926aa5084ac78e5f2f8a572c871959b12160734b48995527ee14a4a0c890f332224447ed850104964824894880d339a088405292b5333a022c09881f51c92384470692b93361632ec6596fa9bfb1c74adc85610bfe37f2ce6c90f121666440e6850104966734098961f02c6380472499b11e4246ac045931ca3573e1c8d58eecb39b243c48590cb33394ad6cc8824b04420294cce81312c3e38047248eed336209bc79092b4a63f4d54a1096791cbe628448581cd0a02092ca9a931f02ce3e44ce654219cbe59e448898a126aa397c485890f284205a429383d92c764884486888f100e4ce477b874922de3c84ad990db30894ce69aa890f2842240cb3c8e5f1216149c0b4963b26720f6476b9844ab6702a415b95b2a843243cb3c958f1cbe4d54a7d89031736242c6a18c39284214a428f851519665f14b0d95cb1a0a3f6c4868c252232639c9458e811cfe3a0cc75926b310239dc3d2882b293a5b745448803101237d4bd3926920fe5f3cb6d98bb1c32412c939958d2a0634149b495b72a3a5e6c7b9973f249a34ecb7f97eb1a31639ec738d1926aa5fac4854e199a5e34c4920844d1e0238627edcfdb0cea5b7ac73c90f22324d5448596791cbe508429489032f8a563cae58d052c3632cc28a851f1872350ca7d8b9b31ce39dc3d2882b2dba5b7c4018809184a3b9c945904b163e49acc8597a720fe5f3cb6d98bb24d249ccac6927f2f363dccb9f924d1a765bfcadb950326d1639e9aa890b121e59e472f94210a52240cbe2958f2b963414b0d8cb30a2a147c61c8d4329f62e6ca0c90e31e2a3f6ccaa881f103a2234644904b1dce639c938958d24fe5e6c7b9973f249a34ecb7f95b726d22c7c9348a9d3389540e644881f0b66239ca8187530f921f4a934cc25223230e4bd3907f2f9e5b6c93493b331062d645b158e7a2323094945926b31765b6cbe7907f16b2495a773cd2f1a62412485d924110c6014c17f80431e021cb477398e720ad508648793551cbe59e4481890b28425dbc99c99911f160294acb98449f174d5448599911f1558e640f96389c33519c857950120ae3864a4083bb33cd5dbe48794212cf2563c72f89032f8a572c6a1935512165dbc4158f93121a223c403975d0e9258648b798d91d0a4ebc8248d052392193c424884110fe19f48df51c99a32472405480a52b2e61128e4cc8926aa53ec88b8b6f1efe2e6c611926f1872242c9038b59047608fc11c9257161241fc58f94ab248e5f3c5b197a52ec65b6cc4196f5185a515ca4190b7253a49d493d93532b6e32ccc0584f709de5624baf988eb1b3397c48197c51f26243440396792b1e5dbc3a498d9151220acb0c8f412eba3224ae5888f23924d54a7d911716de3dfc5cd8c2324de1e949e98ef7121e508461c8d431216420cc408df52f4e139c83f8d052ab25f3c99083e12ec65b6c68c9091163e481c5ac823b047e08e45b18b093106491c61690b7188249c4c74936924f664c4659832b077a602c27b84ef2b12559cbe18e4307064e140408f35153a0d547bc834d2dea09c4baf971f18fe48ec6489219316d3e4e9aa890f2842242ccc88f93014a565cc224f93a6aa243ca10890b33223e2abb7c90f284259e472f89032f8a4d5448590e32b363bc4bb7890d111e15947c98ebb240e0294acb98449f2759e49aa890f2842397c48197c52b363bc4bb7958f121a) (q (ReplayFast.packedGroup 6 0x3d669aa890b2c7e147c98f890502a24c9428a84ef2b1253ec5858a9d1ed65e9c9318b9b2f82308c937907b049641fcbe794a3121a30e4b6d98bb222e2dbc93c89030a52201c90487a70a4e60fc644823b1966350c9d1930f2f6249c458f98792f5640e46168c412f864a74adb8f171a0a3b945ac8d0d2f4a3d6274dd6ff25065e6c7b9973f249a1f1469d8e9b21755f06487935512164c7c4828151047658fc28a851f2c2211f4be0999131c202949c5907b275a3e1c76e818f031a09ec13791a9089658ac1dd917ead2b4d54485963f0a5249e498f89032d2a1e9cb33890d122260ac4875695a6aa242cb1f9279263e240c487891112260a1c24c969521fe13ec28a851f120a08ec0a898bf305610fc486983f100e444c8ff978f318260dab1fd355263e2414485927902a2240cb1f8769121a5f14ae5890f1dea66447c8969133362442b48d691121560aec6f9991122613ec482823b02a262fccb5938b333958fe488963f121a4d54485931f120a08ecc15890f2cda664490380a5333958fe48892792c7e4d5498f8905121608eca77890302a21e9cb3380ad2ba21a9419598a112265f9426098bf121e588c1de996b1e323f24763563f86322444273935512164c7c93c890f2c7e308c5cd8905047653bc5858a9d1ed62d645b19883185a53ecbd3907f2f9e625c90894a3216e496c48180ad2be24c1c6449961196602940548151317e445c5b7955923ee5dcc9da81d30416436cc318d192eae350c61c8c411a0a59bc6208de32f863754b819518acdf59bc64e8c9f27421f8cbbd954aacdf5dcc68c93691d2a56dc6978d312ef642ecb7f84512ae63a24b3797c3192231fcbaf826b1f76020cb7a834d31a63de2aa5d8092a95496e2739355263e243c92d9279120a242c0a890df100e58dc6598c39276a240c11d94ef2ba241eccaf92f103a60754bab8d43049e4c945cd94fb16162a747b592112f4e41fcbe7963f1846528c5ac8b63310630b4c4b90b723ee618c98b965f1a0a3dac5b198832ee63464403823b277a607cc27954b215e4124a80905728663c7404183bb01ee0d3494a80f323821e6c8e356379216241483d824f02a2437c992823b26924d841de963721ba06b4c8c8281261e40ac72195652d7d613e3ce984f2eba16ccc7b595f922613ec1439773213641d40c49836acdf49ccac2958d1a1a4a0c6918d3d2cdd58fe48793551216664498f963f014a6384488563fa6aa242c98f890502a2437cb368910b1c360accce5279a4f21dcc98f89050ed263844885279a6aa242c98f9279121a58fc4885279a4f24d54485995f01520294acb8910b2bf4d54485995f24f212bc28a851f121e4c7c4828151264a392c4888319120a08ec0a89421292237ac1fd8e1ab2bf49e49aa890b32be029405495971221657e9aa931f120a242c11d890f24f20544992907b240e093c0ea84b31c96244418c8905277a5084acb949100760fec1ff91889c370ffc9c594ad2b2d49e648892791c3612ec2589355121614a428a851f06324c7c482823b02a2240cc5f963f121e657ca108e7106d6524413596792be24244a99961f023e370ccd697bb01864f042019188acf34d5448592790a3e145498f890502a208ec29385291c3612c4b1f96790632243ca10995f1ce25244815836b10524c4425d890320f61a94870824b2c36237cca785d70bb6545ca7c8fc8aa2f3af482298f72c2a1eec37194272a2e4822ca7d355121640ac1b58319263e241411d890331e654cc75e90452c2a1bac9b593c11116203c20184072f72462270dd3551216386c9aa890b2e1e49e498f84ab121e657c4884e1ba0462442cafc90b0632241411d8151317e58fca10995f264a06a470d930f04d6030cca79090b2bf0c64afe890502a208ecc5f85150a3e5244a198f1d04d64f1ccd6901d0076587ccaf5421b17e0c64482848908ea06b49139421261e66b4c2d91931e424a84815956522e549e69aa890b263e49e4cdc891101520c64482823b02a2139c846826b1c3566e69aa931f120a242ccdc8151098254d493c84ad12220c64482823b02a262fc70d826b2122587c71b99ad0312030c9874e1bb17e0c6470d8904b3734d544859279263e66e448857039df6435c9599702a4f32444b3c890326aa242c98f89050476481c9da94ef02a25744978927927be597c4878c75173653ec5858a9d1ed65e9c83f97cf24225874afa9043209607540e9900d18465134616981f19662d6483d824f264a652468c831927465d5c6a18d0518723104be18c7d30d26744adb91251a5e34c42269574a4f324449aa890b2e1e31d45cd94fb263e2c2c4828a9d1ed65e9c11d94ef20fe5f3c90892072c3a57d4821904b03aa243c0e9900d184651349398c2d303e32ccb3c8903276a0544ae892f116b241ec12793253292346418c93a32eae4ef4aba8d432b1230e462097c318fa61a4ce89278b37302a418c890504760544c5f84e7308a436c1358e1b9c3666e4c2d5949a6aa242c98f890f09320a1cca48e931221674688b8b6f25125d7cce896f49d2713ec482823b02a262fc2738e931c6a4244135985ab29324449aa890b329214a498f890520f6092cbf586a5285165269aa890b263e241483d824b121e08ec90393b503a60754c0f89112853243c143849926aa242c27d967906324c7c482823b02a2) (ReplayFast.packedGroup 6 0x387c6448e2726d22d8c93d988324fe30b49438c411ee65f0cc399250a7ab34349e193d5249a494488154c7862a4e92806d00d1229539648a86a511c25394b278081298d5a5e48581c92d2d40363d99158ad9b244498f89152d9a20a4489900d0f4e231c7f9890d26aa242c35293951c1e557ca4d8ef31e66243c24c909b050e240c0c899572545557e98f89151052244c3d388c70d4a4e54142955f121e126448199572f8a4dba707d31f122a20a448987a7118e1a949ca9077282224349aa890b02ce058c7a6890f053e63749e58e0ead9b403498f89150f4e231cafc500d92224d5448581631fe62434c87891333b60ec40b396b9274a4034040901d06860da41b58367121e126414393cd1dda3e1cb66930100a610048cd8fe30a06061c8c595c4a01b4d5448581631fe62434806890eb21f4c7c48a93551216243c806808122f21a94a215975922a0204cba59db84e62442ae4c9150f6620a4ae44ff3a6aa242c0b3816302d605a4482931f122a223c3b490a710fa655448895f312264f3448782870d4a3fcc46387a7100e50449ca99db2abe459c8bf896f1206599cbe28f4d27963ccc9ee990e9fe74c7c48a8905111e4d54485816b0ed205a4caa890f10fa57cc48893cd1226429c7f98b091d4253b275bd4610c0a181c75b54ed996630e49aa890b209631d489a891302d24c7c48a89112032346c68288370ed2350ca528b9b29565e9c908907f2f9e5d8c821890324f23224938958d24fe4a1c7b99251249a34ecb7f95b726d25304c418b5916c53a860b381632d720a1c9f983bd0742526c9d280811d423fac029917f1bde37cc18894eca4f35064b035633a4e258ca87ed89124f646b2b1fd2511ee54c7e9aa931f2c7e24443b9890b0ed243f4487563fac7e4d54485931f120a08ec0a8927904963ef405480a52b2e244293cc91124f25fa4486880726aa53ec98f8b0b120a2a747b597a724c62e6c611926f20fe5f3ca51911716de58fc97d890b047605449d18903317e0f641e883e107be350c4898d1921226284b0d932520f65744c70824f2c2206b40d39743163e61e4bd59883185a625c85b8dbf1966243cb4888e7309d5a46644969130ca1454261931124121e94682958d18723104b6c938b2902565c75e8ef1208a380c702975925de46e42e295a321b95a4648583e107be0f4468c83d91a86241411d815127462e6cb488b592f4a3414b7a94831d2a52b469750ddb1e64daab6cd77b1e4a49fcbe1979b253a5b62a56c3f107ee52b26dfd355263e2414485963f07c20f7c0a885292d224d844875611a6aa242c98f89052c7e0f841ef909120f6093c93c83d11226628468c83d91a86054411d98bf12065fa4486880729f62c2c54e8f6b2f4e498c5cd8c2324de41fcbe794a3222e2dbc9d196111b7e07549c590dd2fca5dec28a983f196634149048c89299a2c7cc3c97ab310630b4c4b90b730ca563493f979b1ee65cfc9268d3b2dfe56dc9b494832dea2d64bd25611920a4c3c01d9596afd324449aa931f120a242c0a8963f07c20f7cbf483f7121e242c482909120f6093c11d8151008e4c3c23e961133223ee4b48938b0a2a3c6c76e827b2341638625e84b9240d56f60d581a7035a06a4ade563fa6aa242c98f963f0ee61da4487891121fb2434cc8890502a243f49c598e0ac7f24449aa890b2c7e14a44ae927912065f04486880724121e9c90f927926aa242cb1f85292f822434403852712063d64af88c39121e4e4410892090f4e444cc1f94fb263e2c2c4828a9d1ed65e9c9318b9b184649bc0a8823b317e32cc6a185150a3e12ac27d84ef0a02346483f97cf29465b6cb4a80c3018a02dc5448aad1a0a442cc418c2d216e6194ac691a92c96489c9ce81a9035a58ac0b991c52056521c8e096bea73b241411d939d1616461408f8b59212262c414095891e4a46047038e1506c55a56be08c2324f24d54485963f0a522434403852712063d6461c8b9b29f64c7c5858905153a3dacbd3850120fe5f3cb6d926324de528c27d8d1909de48243d3983f1912054411d98bf2d2a32cc6a185150a3e4e8c98781a9034e5ec4ac498bb24e23414ac690392c9646245ac811f3162424454498d3018209acb7450399a0a1e9c48688071846350c7b58b1f30f25eac81c8c2d18825f0c94e95b71d35533664e8c9f273a1f8c3df8efd244e4fdca664f59a4f2240c9aa890b2c7e14a4be0890d100e48243d3895d243e4d54a7d931f1616241454e8f6b2f4e498c5cd97c1184649bc485907b049641fcbe794a302a24c9493c89032c7e14a4486880724121e9c293983f191208ecc5f8cb31a86145428f84fb09de3464ac48c392db662ec7ac8d052352592c913939d24e256347bc8ebf15122d64c584f79a6aa242cb1f8529196649e429397c1121a201c7ac8d05120660fc644851f263e24140a893250a2a13bcac494fb16162a747b597a724c62e6c611926f20f6092c83f97cf294630e4b6d98bb047648248d4964b244e4e74938958d09f634643d3890f317e350c5ac8b633162620c5448c2d01c6034c62097c3253a56dcb7f92832f363dccb9f924d0f8a3eec69d96bf20ae4706ab391c0b163341488b8b6f19123dac5b19883185a3104be1929d2b6e3b94b7f8d0d25065614bcd8c911ee631fcb9f975f249a5bd469d98b11ef146a640387c52f71))) (q (ReplayFast.packedGroup 6 0x237cb2696129f874c7c48a882911be456275cd31f122a387c9aa890b1226243c1438499279a1a9475c88c70f4e50447e093951f8620d484d919b0266240cb3397c528322434ae58f1527226644cab80532d725e3a75cd31f122a243c89a86a51c3e241475c8efb1206374c18e87bd0f764e9487183b1254224343b49665106e22a4799941933423adcca056659c3e3ae498f89151ba60c749d283b1121a24144478c2307560ed495087b319121eec3de890f12261264481836d1df630e463a91350d4a32cc584966530c6140cb1e95131a0a40ac87390c51f7e4ddc58f8f192cbe4d147f18b31166606e49a8566592260a1c84d94252cc9374e9aa890b121e244c24c93cd1d72240c0418c39209631d458494a5226a445c5b78f7f263e245435290191a36387c65989051736374c41a88371a0a5064c0a890d1846223c78487692cba44bcbde953324de4824a17882119124e94a5583172f4e41fcbe79763208649c4ac6927f2e624244099909b30c64e54461957f20a22c7c9a25731961252ac410836d2096244c24c93cd050e44d4b988b09294a5e9c83f97cf2db6241448a8f09111e341435289132032346cc31939511864144c3b93692b6e5bfc69d92531ee6494486a93d11a1a56145ac982919215cc684d81332d720154b984dd3a6aa242c487891309324f3475c8dd312060db40418c39209631d458494a5226a445c5b78f7f263e245435282871f6a406468d8e1f196624145cd900d259e4c6496c8c89121a308c84d919b1a0a1da49378133241250bc40894dd29520c5c18d96b9080652ac84880552f4e41fcbe797632db6410c938958d24fe516c21e8ddd226e500c8298f4b0a4242d41dd9378a8b7350c9438b1f1ee6491c928945b2e0141464828c4f1ee2629c3bd8faf1b8e4142c0ac083263e2454352891326aa242ccc883b122f24e949ca98152d714de69bc9294ae635124b988ddb1c0a46ca75cc913121e12649e69355263e245470f8cb31a3644d45848eb90f663224952904b18ea30e479294a5222e2dbc7bf8b9b184649bc935904324e25a5c58494a5163e43bab4bd7a720fe5f3cb6d987726d256dc825931f1226406468d935517363414ac6927f2dfe34ec9298f7324a243549e88d0d2b0a324463e97c3188230b4c418b5916c54d1648990191a36412ca52911716de3dfc9aa8b9b24de49ac82192712b1a49fc98f8e272f4e41fcbe796db30ee4da4adb96ff1a76494c7b9925121aa4f446869585192231f4be18c41185a620c5ac8b62a54b3c9461c904b18ea126414390191612529498f9355173662547c3926b16b22a74864904324ae3dacc6d927120fe2d8c15097cf3106350ca6093692b6e3c5c93f92871ee649449268d3b1a0a5bfa75cc91309324f347928c39209631d4a529135222e2dbc7bf90191a364c7c48a8cb326aa2e6c8f6890d18461da4937926b20863ae441a88371a0a52acbd3907f2f9e5b6cc3b92732b1a49fc481927919124da4adb96ff1a76494c7b9925121aa4f446869585192231f4be18c41185a620c5ac8b629d73244c24c93cd1e4a529489a911716de3dfc9aa8b9b24de49ac821904b263e406468d8cb3201a322468292712b1a49fca5597a720fe5f3cb6d987726d256dcb7f8d3b24a63dcc92890d527a23434ac28c9118fa5f0c75c8c40a3db244c24c93cd050e4c7c48a8f87259e240c8648835106e014cc6d941923da45fa967d2cf263e2454352891326aa242c98c9975213604cc7dc5665acca6682c81cd0d1a764f4492990d524a23dca70fd31f122a387cc818829254a3f02c81d31f1c3e243ca0889150d4a244c24c93cd050e0ef446389053206243444787a70ed24e5484d919b026664a4b55917f1de60cb499d978f0aca0c449a24e1fb20624349aa890b015a5b34482931f122a243c70f913521966724b4b981e9c3f4d5448783a13206531c63a8c231612529498f891517362dbc88b8f7f24de387c41489131a36341424c93cd1e4a30e4b0090431bd20e44b394de9922612649e68287077a0e84a638de92d5a424c7768feb00aa61f413880812c6159ce58f9019263e2454352911716de4d5448590951a86412c63a8b09294a24145cd8b592ce6495c713907f16c65f3cc41944d185a49cc62097c318fa61a493d939b2dfe6244944975f2dea491cbd24e1fb206308c9aa8b9b161252945b791171efe49bc98f89151216243c84a8d430742243418a8769298e412c63a8905201a429cb128c89163e19d433695f321863f7c9e68f2521de5e9c83f97cf2946410c9388c3916b2387aa5bd11716de308c5b19883185a513493997a52dea61bc63e98692b6e3c5c93f92871ee649449268d3b1a0a5bfab39c3a1298e660c9a19673296e3fac37392a91da9403648a88e1201961ce33695fab2074d54485931f122a640c414891330e6231c48783bd33220a7c1438499279a1a94a089103263e2454352907730c6570a881d8f932aa4f2c3d39394b2ab244c1978f4d272a6052c39d31f122a640c41483a3298e243c1de829f30e5640e482931f121e640c48a86a51f81640e14f935512160ef41d1931f298e676c18a909530e63eac86192a90cea1dc4c819954b0e7244c1438499279a63e4220922c9c3f31d49aa8b9b24ae41fcbe796db30ee244c80c8d1b263e2454352904b22b24c6496c88e11a0a) (q (ReplayFast.packedGroup 6 0x3bb49b889030082674c793846f1bba553c8004f27a56605449d18d43122a20dc41a94191a0a1da46598c39163e408454e85ad2eaa3ccc8718e270aca3c9c90897a70c0a580483f99e120865f3c5449633247a6654a60540f921e647cb8c876912260a1c24c931f122a1a949aa890b047605448ac964d0f7a1eec98d92b3281e529c489540fa73e3bb49ae804108de37741e799d31f6a4004aa7c499049e091c9a593512a9d37a6487991f2e32244c98f89150d4a4d54485823b02a202b41d0936132de0c543b48de9062a0ef448993f326c20e84143849930c6503cb118369026604bc7748eed010201040298df301e537a66f492fb25fa458c8ac8ef301023eb43dd935d1bd537ce6f98f629bd3244c24c93cd1bd146ee487991f2e32244c98f89150d4a4d5448588e12376585497d8835106e37a43b49279120537a648982871bd2395416d95a780a6432272ac91112264fcc9b083a109324d54485823b02a23d8c72a81ab00820c241868df32b4e02047748133023e465c0d29543087e11ec9a54e559222244c8498eed32ee465c72a92ed02660c7471656158932054490186eb120616ccb0a90c6a3774c7c8064dff9bfe3f5280dd34b203550f6a1e96b8b2ff5474cbf4eb9a94a2d6492b55bb9eee2d645b156339912412cb194f6b953a2c2c7b58b5916c546b668d89131222341480c91acb23f647cadd8eb925f64c7c48a94a1918e1a9446f94a0b23f56ec482931f323e1dc4861591f9d724d54485890f323e432c8dd890d3322378489589109bc3244498f89152b763ae497d8de1063a237c8ac4de19bc22c24a5291bb121a2d6492b93551216243ccc88eb9323e432c97e8d1932124c7cadd8915120a5724644904b18ea625488c8c3924d6410c93892fb163e350ca638cb30762676c612824b17364e94711947f1f3a3414ac6927f250e3dcc928924d1a765bfcadb936930ee5b6cbe793930d4a237c713968722b23d449e74e23a5f65894af9891533b657247e68e231c3a379c79b82e705ca5bac35288df21863eecb4386751c62486c8d24de1961252948dd890d16b2495c9aa890b121e664475c991f21964bf468c8c75263e625488c95bb187249ac8218b1f1a86531c65983b133b657246448b9b02d6058c6f0921b2d7251fcbe38d05274a3e749e790ef153a4e4c5b198792f9e4c249d994c124c16426488991f120a3ae497d96252be64d54485824b121e6424add91bb121a0ec498f891533b6432c48186a511be563c7d590c322b2593cb2695310cea176cafd921b26024774a158e1725ca04b46f09191210a52ccb9a54c79222243cc8f91bb121a0ec4a6395bb120a3ae497d935512164254b1295f3015a2434b4085230a324c7c48a93a7062a0ec412588df2b1e3eac8619159298a54c433a95fb06d6385c972917d210a63ec101923928cd46ee9aa890b263e2414add890f323e432c1258eb925f6223ca1891bb08be1174a3899091c5224441ed8ddd2256424470b95b3209a038406d901d063a3f0a8ddd0a70cea430ace4c0ad07420c54ce491bab23f412c4878c752b763ae497d8b09294a241498f891526aa2e6c35288df2c9e458c4888d05255257f4ae490c319123bc433a921b323e4c7c48a8eb925f656ec46f915926aa242c48287bd0f764d74c9e90952681647e4868c25312a4464ced83b1298a4c049d28b5901023e749e79257282e4bf483f8d431a325f3c61c8b1f29465b6c713904330ee2d8c9389369310649ec9d9991eab77244498f89152b763ae497d86a51f8156ee48790d92b7632cc75c8913079e350c80c8d1b25f64c7c8068c891f72308c6828b1f161252945b791171efe4d545cd926f209631d498f997516b2495acbad07f2f9e5d8c82192712b1a49fc9438f7324a2493469d96ff2b6e4da45ac934e9f734c7c75c92fb122a1a9448983d307aa0f3c487890526aa242ccc88fb933b60ec4b5c8ef332ea0204a5493a50f760fe4b1e90e32c46429c09793012d4d56eeadd98f90ed22432c7cd31f122a1a94c7c55bb921e436461c83a118ea4d544858eb912260f541e99091079e243c68d92fb16125294482931f122a2e6c5b791170d4a3dfcadd89131d720f4c1ea890f25f6241498f93551216387c48694e51f7156ee14383bd298e0c54c7c95bb121a308c7798081111e4d749378d0528ee50c473e8e7706d22c7cb7190430f763f9c98c8fad2c4640ac09790b91fd63c949d5805325d259cc0fd8ffcb1f30c541d094c7121e0ef448982871d7225ec1e983d509324bec98f891526aa242c14f8fb9245a676cc7c996d025e58f4b114e1f922a4bec470891122b20f3c3dc87b726b94d3e9aa8b9b289a4d3cc4155bb87aa126497e93852b753ae64888eb91c3e4c7cc5089149c3f4c7c48a8eb91052387cb66890526aa242c4878e750f7a1eec871990f121a223c3b4935d110a4d041258903219659fc77880551fbe59a48794e75a63e3ae448a882911be4562b3fc7bb0f7a59fcaf48e7502624d929a0d31f122a20a43de89050f76438c3b4888f110a22649a08e331e121a9446f958f21863ecc2b2890332825064bde8dc71f5e24849b590990dba1a5c80f590fa63e0c741d899db321e0a8423696ef2c25643e98f8915063a0ec4ced87bd0f76438c41490a7321e3bd4afd93f72602584ab77c2ff2ddd584e48a88290d4a) (ReplayFast.packedGroup 6 0x245435291bb1052237cb2794a122c64aa4afe890f323e5c648ac9355121608ec0a883a1212a1fc49d292d30f7a1eec3f487ef0fe64d749e393ad008e3c8477e8123244e461423a847b27f25ee49f8902b12060d2c1b5836726963a74b818eeea40741fc74497cf24d65b6c82198772c66346490190c710961baca784e89989a313c7448e871ee21e546e39812a37724444878913263e46eca0882870932245435293551216647c11d81512532588c099812f1f821e9c97d8835106e41d448197c528324cecae593911e2a3bc49aa890b1226588c09792fb050e41d498f8915106e04cc24c8f4d32525a14bc79821339615944038f63267a4f749a34f15acb24824ba88f15121a4a84023847d32ae014c0c5992b030a382c20380a51f9a46c294cd31f2376245435298632b85573e9f9836d1dd20224ae751bb92224d54485890f237637444818dcb12260a1c24c991f04764c7c48a97190ed24a6497d8835106e3ed4a0c94250a0664346a1846f1bba3fac18e8fdf274a3bc41d593d72c56580c70280891c0e57a408f9971048e46027f5d3551216647c48791bb2e32372c6e880831fd61da498f8915253220dc481883528325094c868d431bba244c281927919123414143849925f63ed465990192ae6412c61c8c751a361a9488b8b6f17364e54c0a965d0fea230c4628c2315122084bcf925516b23dfc54e925724de3dd483f926b16c65f3c821988324e25304616958d26d23104adb97c32d6f5bfc63e8d3b19225adccbf5425ae324d54485890306da244c143931f122a588c099942f063a4e94a1293d6b21b4d54485890f23763744481931f122a4a6441a8dcb01063fac41b9419323e5c643b492791a0a244c143849925f63ed46599019187231d468d911716de08ec5cd8503321a0c749d283b1076a0eac9eb8c232c56580c7028e07153a5d547bf926f241655aca1e9588a41749ac821963330ee5b6cbe7907f16b2495ac86d1bb1b9637440418feb121e647cb8c935512064c7c48a9299106a20dc3b492791a0a4bec6598913203230e463a8d1b222e2dbc9d18b9b302a308c92a8b591efe495c937907f2f9e5d8c82196332982620cc868b62a533243cc8f971923761da49aa890b1206244c98f89152532576c905890f12260a1c24c9299079e3ed49aa890b1bba647c23797192376372c6e880831fd61da4481836d263e2454352823b02a2618c28193192d0658f4b9087bd0f7645e4a8994dd274a40ac1d5962b30fa40ac48983cf323e11bc3b49355121608ec0a8931f122a223c87297b91fbe06147df8407334d61f6b3d930f306a61f48cc803b2f725354af48f1910da460c04496033341482eb118133285e3f840448f5ea5334c7c8dd900d121e647cb8c890312260a1c48a86a525324c7c8dd900d121e647cb8c876926aa242c481836d12260a1c24c823b1f6a482c4878913222e2dbc58f92591a86647cb8c91bb1b9637440418feb0ed232cc80c904b18ea346c98f89150d4a4d549d18b9b26325a0c3de87bb22f24d746118b0b1eee49bca5297a720fe5f3cbb18b59248e410ca5b520bac4641d4099843d285e0c749d2836524165eec1da83ab078258aca1e9350a533372c6e880831fd61da41b693551216647c11d8151263e24541e983d5212250bc18e87bd0f764e949ae83b507564a6427985032c7a58aca8983fb07fe60d294cc36524166264808929900764bf2a1ed34b230150be6e58dd101063faca179209274a2044a1e51bb9222243c4898287187231d424c8d1b263e245488b8b6f26aa242cc8f823b17364064b8c91bb1bd232cc3b4940f30c6588c099812f26e24bec41a8837115265ac68289032cba47b402994191846551492a916722fe3dfcb5e926f014a580454e913716b2410c6a192052c654dc6489890f281e618cb11812f1bd232cc8dd93711226618cb11812f1e4a406461c8c751a364c7c88b8b6f26aa2e6c2209077245a0f3c6118d43163e49649379601208631d4682963316b261dc79190b2a6e33bb40298913121e503cc319623025e04cc78c991f2e3237a43b48cb32032412c63a8d1b263e24543529355121608ec0a893a317363bb49b88903273e01044478fbf163e674c54e83d3079e5d548488d432bf6389ca17920924225e9c408960120fe2a24b5e91b720865f3c91e905316b202047e694b6b3a7244c4878287281e618c83a843d09323ed4b11812f323e3bb402099d31e324c7c48a86a526aa242c0a8823b273e3efcb8c888f1bd232cc8dd901918ea346c9d18b9b163e400454e934b2eaa37747138d432bf64844bd392cf1a0a580483f8c2316b2410cbe7934f2c6542ce85996daa81f243cc8f97190ed246ec489828709324c7c48a86a526aa242c11d8151281e014c02a9093120661f4b5c92ff25f64f349c68fbb21925b9c16d82e10f7a577cad6920d212237fa97fc90f281e0154489849900a6424cc3e96b9323e5c643b4931f122a1a949aa890b02a2458c8ac964d0f7a1eec98d8eed025e4f34b1192ff25fa13cc281935d010237ac91390c71f5a11d41239432a81f243cc8f8913050e12649aa890b02a2503c97d93cd1f6a3c9c6e7907732ee432428184eb06060c14b15934b20a93c9e4878913050e1264a0792fb1f6a4f346f491bb323e5c6480c8c751a364d54485823b02a24c7c5cd92b3273e))))) (q (q (q (ReplayFast.packedGroup 6 0x651e6828911298230b49b48c412b6e3b94b7f8d0d25065614bcd8c911ee631f4b9f97c3249a651cc2c50cba0564b743e78344a8d34a44cbf57b78f4e21ccbdb94691e65648e48085cb324543f66448c7d253a43f2b8cd8ef212d61aec35924ca6c32a1c9b08900aba70114ae9536192062a749b0591fa4e65614ac6991eb3533d0c80b59c7950e671c4805243a48666a287ecc9121f9647e6869280aaab5754aaa59039222341480c9902b2ff34eccbf5361a8ea3d0aafccd0f27854a069e18f6725015c4e30a9712a6ab02bc05897f6a63f22c4b2e56a9922a1eccb545163922a23848b151bb922246ec98f8915121e4d5441490d8a6ab4c7c48a93550f4e231cafc5355921e46ec98f891526aa20a486c5355921e46ec9aa890b26c2240cc8f9719049608ec0a8931f122a432c045942f1faa02a4a0a831d1ebe59fc9d2850509ea0eac1da80c32fb950568dd890f21b24c7c48a88df22b150be8dd9361121e647cb8c93551216240c04587690496054498f8915039250bc18e8f5f274a141427a81e528294d8648791bb263e24549b0882921b14d869b0890f323e5c649aa890b2376092c11d8151263e245482680a9014a57c448195331fc259fc9e298bf063a57c4b8c939f1f7609ec138931b1c8e52bc27484eb206e0f04805962b25424c3c05e972a9fc346ec487931f122a436446f9158acff1eec3de8769111e4d74871967f11094136487991f2e321da49aa890b2376092c11d8151263e2454352904d1faa07240e590d92b923f84954831d0f7a1eec9ae974f317e4e7c7dd827b2636391c7d394af06be13a427583c103c65922954c90f323e4d54485931f237608ec0a8824b1faa57ac86c4fe1abb63f827d3cfa72c7a4c6a9b0d355121646ec125991f04760544a4a890f26c24e0c14083bd263e2454954971933925724c5f93c51d454aa68dd90d9121d458e3d09156a377244498f89152376237c414890f0d4a4d54485991f047652848b191592c9e4aa4b8c87bb0ed245e4afe808306da4e94a6e9513205609ac87290950186424477a811f27d64624b2598ad2cad425698f91bb121e647c48a882929425c6484a91792bfa020c35288df2c9e458c954836d29ba544c81590e51616230c46293551216240c744961b274a0ed41d58efb1846572464487691966412c6828c75047605445cd8ee91a3259ecc1a81a9270239b475c907f2f9e32cc61193551736445c5b78b0b294a3dfc93794a3208649c4ac6931f2b76620c616944d26d256dcb7f8d3b32fe4614691538183524d545cd911716de2c2ca528f7f24de4e8c98f890b27022a741278f6b16b2415c5bb9883163e495cca98c2d30f25f3cc4b902f2f4a528cc5d927526d25bd4ac695b730ce5adac1ad91f08de243c248931f2376245441494a12e3242548bc95fd01061a9446f964f22c64aa41b694dd2a2640ac87293551216240cb0d876922b21eec3de88c50476054498798351e425afcbdc94d5325e21b473c93eb28326684cd8901f217d59ee7748d1922f2308c9aa8b9b222e2dbc98f91bb121e647c48a882929425c6484a95fd01061a9446f964f22c64aa41b694dd2a2640ac8728b0b294a3dfc93788c3118a242c4818e892c364e941da83ab1df61da4ae48cb31a0a31d411d81511a863ddcbd3907f2f9e528c821967b03523744736963330ee30e4b6d4dd1a6aa2e6c88b8b6f161652947bf926f2946410c98f890b2702093c7b5905731063742b3dd31f122a46ec41494a118ea45e461193551736445c5b7890f323e5c6484a95fd01061a9446f964f22c64aa41b694dd2a2640ac8728b0b294a3dfc9378f772f4e41fcbe794a32086350cae48cb31a0a242c0a8967b1a5e58cca2695bb310539b68158d2f2092415c2018407078239b48c4922b06c264bc79c90450e5a1b6a6e8d44d2c653ba698f91bb121e647c48a882929425c6484a91792bfa020c35288df2c9e458c954836d29ba544c81590e504d64e941da83ab26aa242c48191590f761ef4ae488c502a212641438ee9079e37440d481ad27924e04290962b09e65eec7374ee9921e40648bc8c2326aa2e6c88b8b6f263e46ecc8f891510525284b8c90952bfa020c35288df2c9e458c954836d29ba544c81590e5161652947bf926f118623144818e892b923224659904b1a0a31d49d18d43163e3ddcbd3907f2f9e528c82192712b1a2a74c3c97ab310630b4a2693692b6e54749438f7324a2493469d9015230b3434ac28c9118fa5f0c61c8c40a793093c9a5818927913746143961b06da37446e597190ed2242c11d930f00765afcbdc992f230a047c774808926ce6264b01842b3342663c328820d2ce9439644790e5218557f68bc8c23121e647c98f8915237620a4a509719212a1da4ae48cb30d4a237cb279163255257f468288c5118631d488b8b6f26aa242c11d815117364acc9d6890f323e4c7c48a91bb10525c6484a876911be45643dd87bd0d4a458c46288c326aa242c0a8958f111e4d7487184911c662214481889928325ef4ca0936b1b8e407c36e53ad961662fc9d694a52ef6048cc9d8f7f230a350c937888318723ddcaf997a72406240a8bcc90f323e4c7c48a91bb10525284b8c876911be45643dd87bd0d4a593c8b192a92bfa4d54485823b02a2011c1d89179278e0204c87935d282e3bc48615095a63e) (q (ReplayFast.packedGroup 6 0x308c5cd8a8724aa642cbd392e32f9e2404a3a8a9d338e48c4c41944d26d256dcb7f8d3b27462dbc88b8f7f24de528c82192712b1a4a0c61c8c2d1882243494d96b31a1a348c69b90d5209e3dcc949928d202e2d649b0503fa486421c48585271202243481a8811122240fc18e87692412240a843c909120240d4486890733da4ea281ac9031212243448092430b8a1494408890706421da481a997d122140d6482871d0ada223cae389112c8640d4843921510ea21bc7618eb523bd5dc67979870a4872424486890124865dc4482871d0ada63f49ae8501120a223c18c890b0a522444b9492af267e56ac97d87691cc221ea9aec8111ffe24449ae931f1ebe240a9aec90d0ed22044447856d2df64bec9ae90690b8a240ac7ed771121a241448098fd328e2424c7e86a5121a2404c119771120a490c485852912224854489882912061da4c3985c52c364c44a1399bf11865bdaca3d31f1ebe240ac7ec90d12025dc4482856d12121c74c7e8c8924862e6c4858907163e651c483890d2ee2241444789010ada0c64921890b121214a41de891109ce5c2cc05935525f613bc27b88110ed2220ca1895af223e240caf98e3d20564ff496e90cb06860d541cf95a12ace0ad402a9060b28f20443b495c7328e4ebc81a89029fff24042cb8ffea63f1da498f5771b1fa490c485890912225dc489296011206241c86c890d0ed220a4480824b02a2140440890112412171496b81ab2ca25d34964998f1e3250ec7a081f12d6958064888909248663f4bb891251736242cb7d92fb12062444bf58d1906321404cd5890704960544ba7890d0ed224046598d051846495458f990b2f4e498c93793a3209632246a18c7520224b5c61c96012ca24b24821962524e22c2cac6924716b25eac9c993092f9e5552892c90b120e05449d18b1f19122e6cca389032aa32434480982318ea308c5439255120e2c7cc8597a724c649bc97197cf2946410c3b488111966341448893a3209632246a19011241255e42e295511ebe22b461c881d10425d4c58592472f56620c616944d18824da4adb91251222139c48383192ffa13ec143849907a23b1ca4792b31c6a65dc8228053204144964898d19153a4a6c63e8c91224a55b4c029240b28f31d492a990b1222412c6a197eb122634644818d051966308c92a97a724c649bc97197cf2946410c938958d121a24042e297531872651cc4199c72f55651e6828911289a651c9b48dcb2b6e42ecbc257719222490c485890702a214a4b94977120b263f48258c8918ea490c5cd8c2324aa241c58f990b2f4e498c93793a312160544ce397ab22125f3ca51904324e214a448884e706323e9448995b512065ca46828d431212243448098830d4a237c616944d26d249ec40887690b8a5d4c917871d30e653acae396a50c02604a917c909121a240c48085c52ea6204488b8b6f121614a448884e71f4a3464682904b173631d46118b0b317261bc63e8c9131225bfc941922f16de2c2c294891109ce3e9448988df0d4a445c68c89031a0a412c63a80af016256acacb91c31e32435cab68d3b272e34dc6918d0d2082405c5ac9360a45f48bc9918b592ada4d8469d9660aee35dc47fd5661a02e4e5c8209660a0b363f48258c8918ea490c5cd8c23150e49544838b1f32165e9c931926f2746242c0a899c72f564424be794a3208649c42948911063224044819475153a4df46828d4312126794b68935516de620c27784f720b2445c616944d047a2d649b49589211249ecb7a986f18fa3244c4893fb2082405c61c975eb1fb243448098fd2802240a777ceef0b3a3fbac7ec9011206243481e9243121614a4190891109ce2424486890126aa5c2c97d98fd2486242c48899e5120e490c4848321121614a448884e730f6244cb68986326aa2434480816b245e3f9448190e11de6240c2d994511d62207c71585c51cee611ac7ec907240e57bc4818ef331fa45441258c751736308c543925512225c2c97d987b122624344838b1f32165e9c931926f25c65f3ca519043153a24044819475338e48c4c41944d24e630b42d9911716de242c9aa92072bde30e468c96d130c620446a19151274643845ac94512f4a193c32896f52dae61bc43d888f161638ac2e293312c726094778944f2cbe3b447c297f725ba3cc4ac858fd920a51b444798fc9de714a4b8583e112020c849aa88111de6165cc25938527dd490e48492432752241a921c9011212490c480890d0cee19e47158902a48761c44815869a09661a2939d04b24e553469b094d09f0b31f46488f8531223c5c80b904124854cc6481881f26615fb642f97eca0af415c7809240afdb425c43097eca14f2a1c54e99c721115fb6bf690969ccf223c73352f396122a1c480947528d62414b5d92f3173544f64868769111e44f2bdad4c12f693d26487849900aa0ad47a4533582a20a7c02a80b126695bde48085c52dee2482c39c88f30e6429a9d2d9b7331d59fe2e296589ebf17146e258438b8a610aa0ac81f0ed250543d896a4a82b207c3b496a50f6a4d72a00c81f2af148ee91d904b2081555663a904b328d3cf62938f3c9b8b204483387692c2e4d7279ec3d91e795756aea8dc52aa957561de95d5280150be92b9262b23f1744beb55d385fe574abdacc2d26d23104adb97c32f6a647ac2cc7a72cb9) (ReplayFast.packedGroup 6 0x5accbfd8fd0abcf2e6c6118b6f24aa445c7bf926f120e2c7cc8597a720fe5f3ca5193a3338e5eacc418c2d312e42dc486890112061714ba999e5122a20444888d430ed2579c89e91d72b8e341463a8efd301e51344899229050e12649118cb31e92573c9ee95a71ec5579ecf28915121a2404c1187691a862e6c5439255120e2c7cc8597a720fe5f3c9d199c72f56620c6118b6f222e3dfc93794a3185a625c85b986512061714ba99475153a1a94644881112222c2cc5a986f253a570c63a904b18fa32449dc8f172bce510c41488df2c363414461931122b250243dd87bd2816158c775865121ae4124a8e92871ee649449268d3b202a3434820901716b26092af3d04b18ea2c2c6a1911716de32245cd8c231226346c80c927f250e3dcc928924d1a765fec820901716b26092ae1c9151216054435287a7118e3f04c50967f2b86579c80192fb1226618c778989d050e126484d98dd32aa5254b42992b031206549878def1ec53a8e63a987724514d0e8858b76b307660c9a18ea2a6c70acc4859363292e4cba914c9131a364064b19512b862a44ac48381690496240424888112bd264149fe813124524b4496e8de708161034b7c4e039c060d8a7e8c9131a36406493f9902aef32404a3a911716de3224611890d150e5accbbc91d716166092b89d71312013c3618a8f0ca69b167430a934ca74b241c09b850727493bbebcb81ef03e60544cc751f1932647c2b89c59d2e25639612798e4ab8f2434480856d0e3a571c77756c3920255b42ce96c2a19724044819475153a3224611890d150e2c7c85396f530de4a7493d927f2f363decb9f924d1a765bfc9dc988f18fa60949efd3df18e96136480890d102261342e287b12c8556be48689012b5e432c9fe56c3920234bca7483f107ee5b0a9efd1d716156796cf2890eb01f1a9446f980f27bd587eb0f8fbaa89f2404482871d121a15b44088fff0b42513c7e853b99912412c9dc59e5b3ca2424cf692430f4e2404a41890d1222647c480987f0e1e545448983d11f8a61fca8a93db12253f16a8a86ad120e3f144818f41271e5d92c3fd3a9120d67b6486890933ca2404cf68901121a2424cf2924330fe648cb84870f24025d74b67976512054806a418911122613f41e884e7240167b648399ed27515d96bb28f2f31a15c269d48906b247243448499e51202648c48894830a525c22c91d9ed2752241acf2c901121a490c40b89090b426794482871d3246513c7e859e5a486679448689012da2242c294948312220cac2809729255e56ac8a856d1acaa59628a8c90b22a2092c48359e5b3ca240448692433086240acf2d483121a679448896d11212490cb7d87691202241cb2a939126524364485824b02a2145428f85272b46140440b92fb09864c44ade998f03e23af4beb8205261e240ca7998f32c3666d4a05936b12425d9c46a87e12fda478abebc9012caa5f5c3d2890b049605443b495a30b42240c7ea98f32c3657bcc4e90d326d65d64b1356558b8a240ab68c50106325b42cf2d48312166794488548392022434921890929065954c3f8fe92e8e567a7f4d3a9120d595692194830f4e242c48488c7121a595448989111fd261144804fe9acb214a490a58458b8a240aa41c9091202490c2d0890d1222520cc228fe9120a241c9d4997d33d96116488948307b2242c2939844a907240448692431212520c48393a93086240aa41cb6f24aa242488b8f7f18462e6c937890d2486520c9948b0b29565e9c97197cf29461da448595370a52240440b9505120a32cc28f85152b46350c6828907163e4e8c92397ab310630b4c4b90b730ca56348a38ee52fd62442772cd19121a1da4a828cb31a0a24445b78c23120662e4b0d98f330de30e494e95b71dca5bfc68692832ef25e6cbaf8f732ad25cfc82b9548a28f308c8a395b716b248dc94e4fd19fa22432a41c9010b8a240aa9bc90d1202490ca9b9843120554de9219537290654dc9aa9242a9072dbc92a8909222e3dfc6118b9b24de24349948b0b29565e9c97197cf29462c7c9238905120e4e8cbd59883185a625c85b8cb3122224043b483192da213ec68c89131912568c6a18d05102e240c54e98b92c3663ccc379483240e66d482592411d294d56488890d16de24246118b9b26522c2ca5589051216241c58f93a3248e62e4bd58903153a620c616986f26aa481e5cd8a8724aa24344849329161652acbd392e32f9e241448393a3163e491cbd5988318462dbc88b8f7f24de528c6169897216e6194682929d24f6244448083192da251d4485815126fa13dc2778c891a86481c11e8b592b12609463f988f19224fec61c923aaa6f24042e289029fa32414a36856d111e3f429a9d29d24f6623c9a95035a752241a921d243206a54dc4885035920640d4486903f1202241c843890b2486149c48887692c2e341448486a5163e204465985c52a6667849049067191222b490a891327ea24245cd8a8724aa642c4809475153a671c91898831216149c90a8d19122624342e297530ed2204499193a31872308c6168c4120962404a3a890b02d22e6c88b8b6f18ea243454395ef0e3a64ec8a78b0b21c24a6c98b96b3314e34345ac9244a6474c8c824904f1616566ca7590e321594fd64868901120a1c74acd8ea927ea5182b21c90521c6590a827d04b18ea))) (q (ReplayFast.packedGroup 6 0x308c63a89091202240ca3a99c7153a48c4c418c2d312e498c93794a3208632248259271222e2dbc6828911122a3fe46a191ad1d023a14c07956d1a3643f4c3396f516b23dfa8d6cc751736308c5439255120e2c7cc8597a724c649bc97197cf2946410c644904b24e234144848901120651d4ce38a9d2462620ca26936924f630b488b8b6f2746242c0a889111ff2243448a98231a862d647bf96f50b8a570cc378b0b18fa4d849dc8c91202e46b4820961b1a1a53a494053f3a7e661c2ccfc1e703d207acccf8ebc9ff324044848ff912161c3ccf293b50ba25dd48e9564392122434480946d120a1c74c249642abcb0c94af24ff99ff22444bab8905121a67944ae81d303aa44dcaed9493121224041ec932b2bd2139c18c8811120e1244c72922100aa6764235901b2b5e240a80dc90706ce0dac972901aaeaf67940ea81d312ba0f64bab89069ff33fe4c198909120224343b4965d922a1eccb2e900ca06b40d44855833922260cc7fc890d1202240caed88111212679448384912752242c4ad81c903964e0ca4d913700aa43cc85e81e503c644e47dd8ebd063a64dac19cff91222341448a890d1202240c61c85c528ea2a748258c89102232cc63a890933ca4ed46118a8724aa241c58f93a91eea671c4858b9b200a5e9c97192112462057cbe79883294630b4a26904318824da493895b724f660cc644904b18ea242448393a917362a1c92a8a9d1202240ca3a8f752422308cbd392e32f9e528c82192711ff224446828b1f338e48c4c41944d26d249ec65995b7185a4014237890b222e2dbc48a890d079e41f45ac8f7f2dea61bcbbc975f1a1a629c9e1980f1fa160ce4898d191052603c46f96ff1f563ecc4628e892f865acc6868d232c36570ca74997ea6d3322482593689ff33fe4c1989029ff324247fc93a9120d3fe648589112bb66794483849102d23fe49c1895b0162678c02a90bd1e6e0794bd14ff9922a24447fc891310522424cf289012bd61eec3de87f3241e67944858915120e14ac4888ff912260acc0b488292bd61fcc58f8d191736341499793a32096322463a8c23150e4954c8597a724c649bc97197cf2946410c9388909222e2dbc48a890d1202608c3b4881112062a74ce394752ea6586cc0792312b8e5b0cc418b0b185a5134c5c936930ce49ec63e93b919225bfccbf8d231a1a410480b8b5926c1483e482871d2c853fe6485996f200a2422c38c95b27da4e0a7bfcb1f120e24044819475214d5bb664496ecb3cb2404cf28f7f121261c49d48906b0e3240c48a9871204a19dc33c8ff8b307442cc41998329e93dfe7bf8908abaf245481e89029e132454799900cb0672454480903d12193dfecf289151efe2404486903d120562d681e89149eff3dfc48754e9920253a4a05856929e53dfe480890d33ca3dfc40889050e3a15b47ff8915122262d4c1989030b8a403c78493fd25ba575c8339642abaf241c8eb95db1216575c295920f016244aa784c915120a3c24733946d1052223c44b95fb1d4960ce86c8906a9e72404a0594f32ada42ec2ce81ab30663e8a7bfc9011206241c48699e51efe4d8cc5a8911297a60ec485824b278a3eec40889150ed220a4808967f29865e84b75827b1dda24fcc1d890b120e092c9e28fbb0922576c352996703e6077c777963d00aa4c1403f83471cba3cec28b8e6b28dd52f648689011022245448185c520ce51d454e8cb31736242c6118a8724aa350c6e2876910524044b3f97bd297a2c2c7bb8907163e4824b0b993d262231d4410910b2f4e092c9d1831d2212498ca7a92672f9e5134a519043120e2454414890130461714ba986a526d63d4c8528d050e3247bcb8981af2ada663c777963303e2665c1ad5363922262d4483936324aa2c7cc8597a717362d647228c2327265f3ca518b631216092c0a894952bde679448a8f7f10524e8c48096551912243446f98a11a0a456463a904b274a410c9388d1930e62c2c9239309185a51349b4927b26b13a967529158a6b32434543890112062a74a3a97532e2655b493f8915121a350cc39928716163dcc919925130de4d629b1c90b0a564d8a7bfd8b51222579e86c8906af6f2454bdb8fc0ae2331f493d93b92e214d6663e924d27724d62c5ac90f33ca62d4802c90322ef2404482890d0b8a403c30d8619102215b438e8fff122a3c2444795c32c86191c41a87bb22ee456434890049b8b20a46e25165922a1e9c463882922c962d6cf28915120662d4af3980f2b85579e5cd9255120e2c7cc8597a720fe5f3c61193a3338e5eacc41890d120662d48eb8c75289a3224825936933ca2444af38b6f222e3dfc93794a3185a625c85b9865227a619cb7a8b592f49570e48689010b8a5d4c40887692b8d62d6cf2890d12222e6c5439255120e2c7cc8597a720fe5f3c9d199c72f56620c6118b6f222e3dfc93794a3185a625c85b98652bce24044819475153a2c2cc5a986f253a570c89e8d05122a237c63a8c7d27723c5c6448c9120961714ba9890b0d4a2044c1194432c36230c744975f1a324914b7f846f120e4e8c4858151163e445c5b78b9b320a5b0ccbf8d2316b25344686524599665acc61c8d0d16b24912bafd04b18ea3224611901932de32ccb598c391a1a5d7c9e19017251a51a289ecc7518fa4ee478b890b1912244c68d996f1966) (q (ReplayFast.packedGroup 6 0x39f4c518902ab2f2424cf293a9120d436e18c81d521b6565c14092c2b3cb242c73e890933ca4ed44839349039a2454463945f0f42455cc3188dd122661c424c8137050647d41e98910a8bf4d2448599e5039a245473e8909276a2404a2f891310523f02a2fc1cd122a241c0a8890d0932141c481945f336e59fa9a4d349120239f4c2c926d12056166485985912222e6c4839255163e642cbd392e32f9e6794aa68c23185a625c931926f294642dc5ac895d16de52846a181511cfa6194c37890b121a24449a48e7d12025facc229658b0df244c68c8d0530dd4d2673e934912264d847b08902a6c339f4a509349122634644859859122267945cd890724aa2c7cc8597a725c65f3caa68c23185a625c931926f294642dc5ac895d16de350c0a898651a0a61be6448901121a2424ad198a1222e241c9d18b1f102e308c4818f7f23ae1714b0d96f5161653a4c37936126a53d86473890912021684486881733ca4ed42d985c51ec24cccb8c98ef1f3d4d26480890d33ca242473e891130b24d24bf5890aa693242c9a484c1099e6284c2098431205610648383d131ba1264c2083bd050e56a2c2cce7d121267949da890d12022454c2c8909121a240473e891128226792c2ccfc10ed26162a08d411077a24544638907276a3f04a2187a725f620d441b89133092126414393952ed24f348fa919b1c4264a4a2496ab071662a2a50c9070922242c0a88e7d121267949da8901294207540e99137122211bccec54a1922a2444a50996f2f6d52864898829294139f673e95af33ca242c4ae89151ff224244868901120645dca83890b33ca45dcad7895d122a3fe448695d7120a55ec48993f31221541ea8388110ed2171481690672c862444a5e95e6abaf240448599e522ee56bc4ae8219041a2434aeb838d333d45de48195af33ca242c4ae890922ee31d45439255120e2c7cc8597a724c6308c5cd926f1202240ca3a8a9d338e48c488497cf2946410c4849883289a56bccf2890b12ba24547fc890d304608646a193b52cba240c48085c524e55976659965d2af2204448885c5191230e4410904b1a0a48a441488df1b8a53a47d98e892f6949ce48393a318ea2a1c92a8b1f32165e9c9318c23173649bc480890328ea2a74ce3923122125f3ca5190431212620ca269273185a445c5b795af33ca242c4ae89151ff2350c4868b59214e5bd4c378c7d30d2244481e971319124ee438e904b19223c5c5858f43202e410468293d4ae27243448489032e262e6c5439255120e2c7cc8597a7120251d454e99c724624424be78c2318ea620ca268c2d222e2dbc5ac90a72dea61bc63e986924c649bca51904324e656bccf2890b12ba24547fc9823043208346a193b50ed25d4c488903d070a55b49dc8f171a0a54749438f7324a2493469d96ff1a32346c24c90c72886586c4149001290a230c9888eceab5f56bc73ec901121a242448393a90ed22044481953d2ee239f4a9e85d12ee239dca8555afab5e24244808903301e241438e984d301e242c8d689032b5e0c84ae1584daa7a6132ae1c90d120a223c48489010e3a15b4cf281cd0b664ed4ae189111d6a3b0427395930db1603ead7890312022434a00890b33ca46b4190890702a2603c5cd8909039a2a1c92a8b5924ae41fcbe78c2318ea2c7cc85954d289a30b488b8b6f1efe5bd4c378c7d30d256bc48185b3120251d454e942f24de528c821927303a607547fc8d43276a24342e297531222139cac98d0524f6571c7688911301e50da768c9131a323d84ae18ed11616609494498912dfe4a0cbcd8f7b2e525cfc8c3986aab8f5ca4ad5580f920656bc486903d120156be7fc8d43121631d45cd8c23150e4954cf291ad16b250bc9378909039a495c83f97cf2946410c4838b1f32165534a268c2d222e2dbc7bf96f530de56bcc078cb326d249cc63e93b91e2e32246488901120651d454e904b121a20443b485c52ea6571c485890702a22424486890312021714ba98ff92b5e31d45cd8c2324aa67948d68b59285e49bc0e6925720fe5f3ca519043163e642caa6944d24e630b4c4b911716de074c0ea8d4312225facb9489131a3256ac8c390bb1a0a432aae3c9051612571c9fd93af33524102c07d36924e631d463e93b91e2e3224b5993faab5f308c8d699e5120e2a1c92a8b1f3216553461689091216073488b8b9b16de2d647bf96f530de24044819475153a0c648258c8918ea50bc937925720fe5f3ca519043289a49cc7fc8d43121a12dcbc188110b8a56bc485890702a23fe4484890d1202608c8d699e517360734543925516b2495c83f97cf184631d458f990b2a9a51349b4942f24de528c8219273185a445c5b78f7f2dea61bc63e93b91e2e3224648890328ea2a748258d4310221714c0789091ff2241c0a899e5039a5074aa8580f92263464c07961b2b862c2cc12901720825fec941891129d234ec9cb8d371a46341468655afaea62414584871d2b5e571c754836d275e603c61c98091e86346c7c2541d850e126426684c10632074c9a4941d27960da448895e51c6a436cad598fea35b46b48028908a35b243448095d7120e242ccf291ad122243644ad81511ff262d418a999eb16b52f4484565d8ed259728d6d1ad121a2404c5a8902a35b243448088111736241c5439255163e642cbd392e32f9e) (ReplayFast.packedGroup 6 0x666c18c85292d024abcad5563f9a0a560abfdd7fb32f63464a9790192c7d4a1e68c9291203265fa74fc39d25423a7ac34d86912215feebfd9283250e3dcc928955b1c2561a66829868b3370f7c198999aab47568ca7453ed8a02241c125815127da0f44143813727fe5b54be58e092d413c3e958882d120216847788f0f20c65ecc481551dadfe5474b1f599d83a60754cce5869b2f654bcbcd98691ee5642e4888d05321558fe94392712c7d39ce480880b328a502caf78e72b21765eca97979b1ef661a6b9f92711c26406468c9398b1175b6c9d89852a51b412cac293991912530480b9369251a622c9479868ab07412cac29399191231d4b7694c1202e4a3c9b4988b30d35bfc884d2831c264422c29d9f11cca614cc349582a5634ac4c8590b132c6240c48999e51202241c484979712225774898991ca163642c18c891309f642c4c6f90cd2562240448185c533ca241c48784992a760a1c48884e704e60f4484692ad31ba0a8c02a978332ae3b143fc92a131b65abc72950b1a562642c25d84c50962131c85892b1219a240c48085c52c0e1dcc48790eb254240f440f965324da642ccf289111212467c139915b2de6506ccae98031f0e555cb25890525ee1914336871d22e142c68668901121242c45cd91171226244480c8d0520963224c8592b1098e131425d8cb3150e49544819475153a3dd4bd38d1b33ca241c58f890f093244d4c6e99c722320a1c5b792e324225f3c61c97631d165aecc4698bb2b1a49fc95b903732ae3b1c0299748a56f412c64485c519664adcabc8c75184a5d449184e8b9eea3a2a918d3b126d23994adb8c912dfe56149389399249e34dcbce8f72a2135e749278f72b1bf2404481979712114336cf2990b121e433429498df120d433648189012f2e2422867d53b0a525a04058991ca5634ac448997eb1221614e8259852aea75d4cbf858df922654ecc6f96c8a56324044819797121152fea5f99f118724ec2ac1d58d2b6e5bfca8e958324e24ac27b2cf65246630bc8675647ac8e343c86652539a7a494a709cd3d1c25435669e90d4ab0734ecac152719a76384a93acd0f1a454a466869290b12f30bcc4b579d9a865e72bcdcd432f354a1e6a19286a49f350c9275043a08649d2c5dd8bb24e1442e8859108af575eac88457c3af8631faa79d4f31209467e8cf8912a1134224483570fae1e245291ecf75163e48f4918890720be3d6ca3553ff826e12649ff59138752644a993d327120142c69d48906a3e347c4858537b920251d4543937ab2172424c8592ed122a231c3529162a5db2454976990b12125aa4480953d2f1a240a976c9091202240c487990b122a2384352891125da409448352ed920a5aa43d9903d25f64bb4c5e502592026794c8589151206244c8128f092b7252cc99e53278ac24c9a7bacf75120d5d4661c94c0b217642c48393a91211642ec858908a6f730e49bd590b922a1a94481890132165d4448a990b118e244c48889071e7e67949ca89013216168448a8903120e244ccf2933d288e52ccadc933aa72b241423e87a7121e4e549e5590b9226244480c8901120634145439255120e2c7cc8597a724c62e6c79f8c2524de2a74ce3947524624424be794a31a3631d4821912d1a8658cc8968d4317363cfc6128c751a0a24445ac9983120e244ccf289151f820e74488827325f6240c480890f267a1264a598053279a56e478694471e65660e5859983121d58ce6599633289a620c86c890ea25b6794488890b120e244c89699df121d3f067e0924d1222243ccefcd1b122640648258c89150e49544838b1f32165e9c9318b9b1e7e30949378a9d338e2404481947524624424be794a318ea410c9388cb31a0a563493f99df3106513461693692b6e5bfcc8196b316b24342926cb9b1e7e309463a924d16122444483891333ca242c8968d431a0a2d64cc1890ea7970c541ce8913050e126414f83bd2796588cbe3937eb307244c80c904b19122a1c92a8907163e642cbd3926324de2a74ce38901120651d491891092f9e528c82192711a360a1c1de9983289a30b49b490d12e214936cf2904b19122a1c92a8907163e642cbd3926317363cfc612926f153a671c480890328ea48c488497cf294631d482192711216346c48993a3122240648968d431a0a2d6482f99cf289a30b49b4927b24fe4a1c7b99251249a34ecb7f93b92fc231f2868c90733ca446486c97c316de434488b8f7f2de93cfe79f890e9fff240438e856d10223ffac80cb6f222e4dea79fc9150d4a679488c8b9b150e49544838b1f32165e9c9318913153a671c480890328ea48c488497cf1e7e5d8c61c891121b2620cc4698bb1a0a64046a1891528da679488c8a8724aa241c58f990b2f4e498c4898a9d338e2404481947524624424be78f3f2ec630e448890d931066234c5d8c89209649c488b8b6f2032341468d93a316b25e94b7a9457185e4a7493d927f250e3dcc928924d1a765bfc9dc988f18fa4f7c788546d920a51b48eb89010e3a15b4cf28903267a52cc40885c5265256e49fe8fff1e666594a4c51d7a3ae32cc751590192266794483890309320a1c485891512020a8448883cf225a4f34808990110221da48b4836d241209cca6182c11c065caacf2d9e5121d4d362d3934cb3cb679473e944f1211679648699e52b2e)))) (q (q (ReplayFast.packedGroup 6 0x4ec47328c912b0a65ec18c84e71052563cae59625112e471458492551eea5e9c931926f24d6645cac6928d27325fc48848d371a5e34c4432844f2e3e2d6491951c5a562563c480941b2b96131435298a10e3a586c2e299e508fa4714b3594d52e4e4a84cd187f9114a20748b69892aea324044819475153a445c5cd8a8716165d44b5d8b5928d55d46cf2890f2232242cba88901120651d454e8a8724aa3dd4bd38b0b2216498c5cd97cf24ca433c2948cb320963224afa988d18ea645c7ad989730ee4da4adb8f1730d256146488e6518725e62c46c901120651d454e8a8724aa3dd4bd38b0b2216498c5cd97cf24ca57d4482890712160544cf2890f22322444ba897eb1a32433c2948cb30a2a147c8258c892562586c61c988d317661547ad979933e24da4adb8f1724fe5e6c7b9973f24e23414b7f5855920a24042e292b11a5e34c4c2a886510ce218c2269097328a39ccc0c8f54aea32c2c4828901120651d454e8b9b150e241c58f93a329ea242c5cd8911219e14a448789011206171448284c51eb61a9495898a11052679423e84e704e62574b0d91171a0a4714a6a975130461da440897bd26221fdc9b588a523e15d4664499e5223231d461c97991cca3244481890128ea2a7454392551eea5e9c585910b2f9e5d449b4926324ca57d48218cb32b6e3c5cbf88f672f92560a7b3ccb312062404a3a8a9d150e49547ba97a71616442cbe78c752ea24da4adb8c8924c64994afa90431e2e412ccf2911918725e647328c912b0a3d9c482890727462c7c61297f12dda57e4b1f92711a32493c9f68f7316de5e7469b8b592c8d3d6e482890727462c7c5858901120651d454e8a8716b248cabd5d2551eea5e9cbd58f5b2215433e480890328ea2a7454392551eea5e9c8678b092216498c5cd97cf24ca445c485891109ce666cbfa8b6f26865aecafa99e5121e5fdc65996e129ae1c7488c904b191217145ac90892dea625cc5d8d053215666e4808903219e4ac4a6b958f122267944879117121620a4c50941b2b96241cb1295f325e6666c27d8d192c3e3d7accdd2b11052535cac789011206506cae596252be667944888907121e666c4859681242a3464c8e82871de20a8c02a94491fbe550290ad9e51216243c4889681219e445c9798f5eac3f666c273829f2d9243dcc6d961ea5e7240c54e8b5925e53d7e95894d71202240c6828cb3314231d4cf2890f22322e6ca3a8a9d150e49547ba97a7219e2c2488597cf187220a47af8c252db661dc9b495b72dfe498c932976320963224c8b958d12222c7c9d88e6519225614ac193992fe2442469b8d2f1a622194227971f16b248cab40c29f2d0202c490a50cf9a0a241c9d18a87153a240448194751eea4954bd38b1f338e5eac9318b9b2f9e499488b890b1222139c86797f516de5e44b5d95f533ca243cbfb8cb329ae1c7488c904b191217145ac90892dea625cc5d990bab1a30e4bcc99f126d256dcc85958519223994be18c752fe21684b3e50cf9206243c48890cf1a32679423e890b2d264ac4a6b958f3336139c1399119222e2e6c48088293142506cae596252be63414b5896c919663d7c7bf8b6f0a02242c48398e502a20c64a77824b1c2e05dc75e81f1331d3dfe63a890727462a1c54e8901120651d47ba92552f4e2c7cce397ab2f9e30e4612904b1912498c9329763322e5634bc896bb2762399464895832fe25bd45ac8f7ea9af679448789113336139c139831912164ac4482969308fa241c0a894d725f620a4ada90312e1e5ac40ea999d09ee51e401f8f0f03fe4634a3198312c55535e480890328ea2a7454392551eea5e9c585910b24c62e6cbe79265120a241c9d18b1f29ea57d44858151121e24448678d1909ce679488c904b19124ac4b0d85c5222e535cbfa97f716de32ccc5c989731763414ac68f6533e24da4adb990b2dfe56149418c912f363994be18f7318ea5cfc40592712b465fc27b2c905120e4e8c58f8b0b1202240ca3a8a9d17362a1c5ac8f64a9af241448393a31216054458f8903121e24448678d1933ca5a4c58584e7222e2e6c95898a129ae130428084f709de4df45b79467317231d4cf291191202240ca3a8a9d150e49547ba97a71616442cbe78905274653d4c4b987726d2498c93295f520963224c8b8c392f32399464893b91e2e4dd4659963f16b24deaa6bc901120651d454e8a8724aa3dd4bd38b0b2216498c5cd97cf24ca241448393a3163e53d4afa904b19124ac4c508c75322e242c0a8890f1222433c68c99e52232586c2e294d719665d4468293692b1a56dcb7f8c392f0630e4cf2890b120a241ca6b8cb31202240ca3a8a9d150e49547ba97a71616442c9318b9b2f9e49949d18b1f29ea57d48258c89322e56340a8824b2e9e2d64a619233184a5e64bf8971b25124a32bc1cb6f31725e647328c912b0a560c9cc97f12212608c40894e91a6d4dd614f83bd26ea43daa6bc29f266a485686d92aeafef0a7cb4080af0162436cbfb50cfb3ca11f4ccd84e704e60c6448085c512164ac4867991d050e0f4490a97eb29ae5e0cc50890709320154cab99e10ff24a84b93534ba696663aaf7d5ef28c5530e48088110ed2530cb2a890533ca11f4cd593a72af2404474697a11bb2594402292c921e94e9e1ce93a72ba65e8a87ad5ef21ea62cc30e91d4a55f) (q (ReplayFast.packedGroup 5 0x572418c8d05122224044819475153a2a1c92a8f752f4e2c2c885926317365f3c93289050b66207c2e2890b33ca243c61c976322325a4cbf597f71a3232cca00926d184a31d4b6d8907163e05449d194f52762614c6978d3110ca11444339727212e4a848a294f2ad27243c95895c90632679423e82732d26240c40f89010b8a628481e87b3221e456cb93836b06ce648409197f3120e111c71c815126955fde29497f6a19f4ac4481961b12021714867891510521a9446f941b12223eac8af964f2c9a23143dd944d0e3a430c871856122463d4cb07544da19e245495888291f56231435288df12225934b27915f314231d4682904b19122a1c92a8a9d1202240ca3a8f752f4e498cb0d85c51736242ccf289051616442cbe79265120e2c7c0a893a329ea57d4c8b890f2232513440894e916b248ccc4b987726d230e493d97991cca32449dc97fb2a3a56148208d191966405c7a495d532015136cf2911918ea412c6448901120651d454e8a8724aa3dd4bd38b0b22165f3c9319265120a4e8ca7a95f5322e05442e28c25289a4da493d90f7196656dcbfd958519223994cf58b592465583eb07940aa1ef6794482847d04e60e7414f90f70fd257bcbfc50cf9202240ca3a8a9d222e2e6c54390cf2d762d6491e50cf9206433c48585292ea24c9c4888dc5121e139c4ae85150a3e0c6448085c525626794483926f111e1da4408900f27fa3ffc7338ebf2e82187496e95f329ee4be416382c1057a4b94c6d95211c863eec02a835106a657fc8de8211040a663c7188e2f23266632937c9071206433c48585292ea24c9c63a99e51b8a243c88c8cb3209632245439255153a2404a3a8f752f4e498c5cd8c2524de2c7cce397ab2f9e528ca5f991726d256dc78b98692b0a32447328c3927614c9e958958f1202171440593272939371695897512b1e244427399e504e6242c86785290632240448185c5222e20a4a0d890f1b8a572cb128897238a4bcc4818319219e242c294891133ca5d444878901256217146e2941b1052563cae596251966628463a9119184a30e45cd8a87153a51d44838b1f338e5eacbe796db30ee4da4adb8d052096322492a8f752f4e498c937926b322e5634af984bb098a145428f911727623994648958532f654bc9468d19203249c49278f732f3a34dc94896ed2fe25bd48448287120e38d4cd5824b026e5a2ca5790931f0e58846f6843d087e247c0298f6ea1132dbc5ac9088a51b242c867852919664ac4c508c7533ca244448791191202240c2e297511b8a309461c8b9b150e2a74a3a8273120e2c7cce397ab2f9e5b6cc3b93692b6e506c682904b1912) (ReplayFast.packedGroup 4 0x2c7c91997991cca3244ac293991ef665fcb769753217565eecbd928724e945b6462916ca4eb49d4941925324a23dca7bdd28324ea494c7bd9251a4a24354682928eb39f433c48389092752242ccf289111e7a243a867d0cf121147468e899cea19f433c8ad991b1205456e867915b2a7a244495895c933ca241423e890f04e6139cb58992d0cee19e4481953f1202241c34f92b12b921744cf29797299658347c49335053e436c7f892aeb25b2404867870f325a240aa9ec9012a7a1dbcbb88902a997532ca84515ba19e4ea4483560fac1e24027f8c90306ae207c7f8915aa19f433c488890b2b965fac58f8d191202240ca3a8a9d150e49547ba97a72d262c24885926317365f3c93292b12b920c6468284e72802563c40f953d0b8a6794a848e9f18ea4c348ad96f306ae0dbc9e79023269a53d497d890f2a0257d4a0a91192fee309461c8cb33115572ecf289111202433ca9e92b12802563cae58903103e57242e2890b105262843d996072c4a5674483890f2be6587ab49d2b1219e572418c891109ce2404a9e94012b1e572c48185b3103e239c2e2890b33ca5a4ca848e9f261a456cb79890f06ae5fdc48390232aae054495992fb2c0a5894a5995f320413e2640f89010b8a67941908327063a3e247e6913b1fe24b12a00d2b1219e))) (q (ReplayFast.packedGroup 3 0x40d45439255153a240ca3a8f752f4e2d649c9924b121e0a8488c8c391912241458591652dc251ac63a98cd209609cc9329763322e241c9d4849131b620a49d18b9b2c9a5c848e894c126d249ecaed85210a56145c65995b7163e48ccbcc8e6519225614cbd845f2dda59acbf899011f764044bd0824b03e613d4c89834aabb72404ce78915121240d435292b1121e237c482916518ea32248258a8724aa2a7448194751eea5e9c5ac93932496445c585946b319a4994bb199171a0a30e448393a917365b849d191d129824da493d99e5219e0a84488849131b6576c0af85c5223237eca208d1907ba5b2465995b72dfe) (q (ReplayFast.packedGroup 2 0x445cae492b0a37746ec4834f3da5623cf448495c9222d3cf6867891133ca243c79e8906a22f240c484911712021c7495899cf12222454a0d86a511be1714414916d2186586cac786751f665934b9085612c1e186c30c8f5326be225cbea5117b3ca433c48492b1339e24442368d05122a1a9488b88df1202) (ReplayFast.packedGroup 1 0x24248dd890f222e3cf44855117a22e433cc8d85272ae1646e867991b120e0554cf291172c762442ab8c9010ba21c3c34f9570b2372414c8d8902a22f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800400000804000000000000000000000a000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800400000804000000000000000000000a000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800400000804000000000000000000000a000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 85, 87, 174, 183, 206, 219, 228, 235, 250] 0x40008100800400000804000000000000000000000a000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
