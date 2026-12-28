import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b435865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3ac728e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6b056)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x102a03) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11b806)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd65a5348)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc758730c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe35bf24e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb355f2bc)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe05b924c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x1622bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12581a)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcb58f240)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe5dc4250)) (leaf 0x1c234448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd159b244)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c436869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11e88c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x85)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16228448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb956b236)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b899)) (.fork (leaf 0xe618c29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x144858))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe45c124e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd4da2246)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d639471863)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12789e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb035e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcd593242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b472865)) (.fork (leaf 0x11218d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122894)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x17e2bc5582f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb8569236)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x124898)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc8589310)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d454839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe3dc024e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x123896)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe0dba24c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x5a034)) (.fork (leaf 0x1622bc5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdb5af24a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x121812)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb255d2b8)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd1d9c336)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xee1d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdf5b736c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x87)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a22c448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xba56d236)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xca58d240)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x128820)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb6565234)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd5da4246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc6d8623e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe24e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xce595242)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239452865)) (.fork (leaf 0x10e18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc728e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x122814)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb7d68236)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1dd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x124818)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11a804)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x123816)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc29833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x114195) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4581300)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043c841) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe05b9370)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578ab) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13625449883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc59897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12589a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da39471865)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x10e1bd) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc2d7e23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdf5b724c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb9d6c236)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20238440861)) (.fork (leaf 0x17e2e45b897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x420740c815)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c1380)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd55a3246)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc658523e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502))) (.fork (.fork (leaf 0x107169) (leaf 0xe25bd24e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6604c)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625c49883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdc5b124a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcdd94242)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x112a23)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da39462865)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x131832))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd0d9a244)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e80c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12689c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b23544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10c177) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd7da8248)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x120810)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe3dc037e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb4d62234)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd45a1246)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12781e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x1de2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x1a625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc59837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdbdb024a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x121892)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc6250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb2d5e2ba)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10c175) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc51833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd259d338)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1101e9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043e879) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdfdb824c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcad8e240)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0x13623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1288a0)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45682d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6d66234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd5da4346)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc758723e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe2dbe37a)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1de2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16626c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xced96242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180c4d1876d12d501f603e8a370ad2290216ac47314890b4e14b829302f10b3e039854d147d0a2614d828882ab213c0aa8854859b04ec1d842c9948a1a34163c9d313810b0e33c867f04e50afe2ef8654857b06242e186070b79082e1058a9504090aee42b8aed10a90ae637586ed14a10ade47388e902f50aa63e687c702fd0a9e51c84bf037e05b4100429186f20a3e24c846e851b12745028a3684e7217c139428b912a223c5284281850220e4139c86302fd09a651d826904e60a2614c817880f728dc24c807b03a90a1e24c849b0d950a1607a80f702f90a0e4f289d308ed0a0651f883502b620e213fc4870d3d09ce51d8a2f04d20d4c0bc8261055909a6517835300de02f2133ca2f06a601cc05e425f861a0c2c0bc41e38fe6078a12dc2ed05e605f212cceed1df907160e28d2a84af07146944255838a349a129c1c51a4909460e28d2281b3036461d424d81b230e2125c0d9186d092606c8c34848f036461941a3834630b2121c1a3185509060d18c28847b068c6134237834630920d2c1a5181d08a60d28c0c844f06946054225834a302210fc1a5180d08760e48bac843707245d5421583922ea2109c1c9174d083e0d58b8a836306c45bd420d83622de20ddc1bb16d907360dd8b6a834f2d740e681a7169d07e60e68b4a83eb28b43a741ed9452153a0f3ca290a01048e5138122810328ac04041e59012078e455888083c3197c560865c83bf28bc01e80bc83a7176432e41d18cc2172431541cf8b5216ac52841cb81d628c20e2cd1f000234820d7c6d30daa1b5c36c817f0fce1fac528406980de01a20d6c8eb11da05ea013ca3b055a009c15a41a98ace29020d2cc03031230120d1cc21184604f62f285e7146e04f4521419f987a30fc0cec6051465036661781931861032e5eb80cb17b1002e0058be917ae2f640ce800b038e07245f480d9173a2eb45df800b17d62f1c5e8419d976229e45d940d997b22f5c5c98a711729002e0e780d903922ebc0e38ba1038a2e440d88b810346067c0d281a9035a06740058efb1df22c42005c00b163d06760ce8b2c835b06b459b41a983522d120d2c1a516a9067e0cf8b64834706bc5b940d98392071c0d581b103762f0c5e28bb117662eb45ce8b9f17262e545c68b7b16da03640d381a3169a2d3c5a48b3d01362cea06ccb5d16ae2d6406c81ca839f2f1c5ea41cd839a2ce40c08b3a839b068c59e41cb8b1628c20e4cba3031e2e920e3c1ab038a2e3a0d5c1c7039206ac0d381a316be2d845ac8b4d169e2d2459e8099167507260dd8b6e838f06c45be41c5838a06ec0d78b70838b06c45bf41bb96ce000c5b441b196ea060c5bb41af833e06ac5b1419f834a067c5a941a5835206945a141a9835a06a459a41ad835a06bc77c8ef7161d06be0058b1c835b067459541ab833e069c5a8419f834a067c5a041a58352069459941a9835206ac77b8ef5161906ae0058b1a8353067459441a7833e068c59f419f834a067c59841a5834a069c77a8ef31615069e0058b18834b067459341a3833e2cbc0d181a51de23bbc58341a580162c520d1c19d1645067e0cf81a31de63bc458441a380162c5a0cfcb25033b28ac590400b944e2c4a004c0091572002a0cdc009156e002a0ccc009156a002a0cbc0091566002a0cac0091556002a003c0091532002a002c00514c2001a0c9c00514be001a0c7c00514ba001a001c00514b6001a000c00114b2000a0c4c00114ae000a0c1c00114aa000a0c0c00114a6000a0bfca2d145229320beca2b144e292a0bdca29145a29220bcca271456291a0bbca15001505d6505800a82e726bc00541718ece001a0b0c765000d057e3b1800682bb1d84003415b8ebe001a0acc75d000d055e3ad800682ab1d6400341538eae001a0a8c755000d053e3888002829b1c34001414b8e16000a0a4c5fb000d051e2fc8006828b17dc00341438bea001a0a0c5f3000d04fe2f78006826b17b4003412f8bd6001a096c5bb000504a62dc8002824f16d400141258af6001a090c579000d047e2bb8006823b15d4003411b8ae6001a08cc571000d04562b78006822715b400341118ad6001a087c543000503ce2a0800281df14fc00140e98a7a000a072c5370005038e29a800281bf14cc00140db8a5a001a06bc52b000d0356294800681a7149c00340d18a4a001a067c523000d031e29080068173147c00340af8a3a001a056c51b000d02762798002813713bc001409989da000a04bc00709d6001204ac00709d20012049c00709ce0012048c00709ca0012047c00709c60012046c00709c20012045c00309be0002044c00309ba0002043c00309b60002041c00309b2000203fc00309ae000203bc00309aa000203ac4af001101b6256800880d712a40044067851e0012032c28d0009018e144800480c30a1c002405d84aa000202dc25300010166123800880af053c0024055828e0012029c145000901460898000809f044400040458126001201dc08d000900e60458004806f0224002403380ce0002018c061000100b602e8004804f015c002402580a60012011c051000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13ce3508a3489e31a9c51a44ef8d9628da276c6c7146d001e003870889d718b45194331866228fa274c0010e29139e0cb89b089cb249452144e39256290a0ccc199141d1386002876889bf248c52144c59252290a0cdc19b098903060608a2e89bb215c52044db90a2290226cc8591481135e41b8a3e810301f404044d580020972269c839147d13463d68a3a899f062408b4333866628fa19cc339147d0da60ca8368899b064c2fe40bb817628ba062c0c5145d02f605e8a2e817f02fc51740c3818628ba156c2ad1475132e0c0802885570aac51d43b38766290a1ddc3bb14850ee61dc8a42876f0edc521444b832e112a02fc00300bd13260c485bc83b3076451b41db83b628da0ebc1d7146d093e003824e83bb077451b42b5856a28ea159c2b314750abe1578a3a898f18a451944c38c4628ca260c62b146512f63128a3289731e9c51d44b58336285a259c7a9147512c642a8a40895f213c52044ad938a2912255c009143512a64df8a44894f1a7c51a44a5938e2912251c9c11489039e0738a3088e311c4522449f840e28e2104c2091471082e1058a388937166c518449783061512244c5951461121e2ce8a3088cb165c51843cf8012132a1e4c3c9079e293a113ca330c06260c314421583121a3c0db85bd0bba28da01ec03d147613fc51941bb844e08545fb8bf917de2fb45e38a2f01fa28c45eb8bdd179606ec5d885851765085610a8bd708ca28bc5e38bcb03762ec40528bb288eb37a41c68dea88db0a7414f817888d722045788886832331c43348c72805b002425e84ca804700b4011819081db03b451841d38cc2074a21fc43f16b5085610a8be0885b10b47604467885a3afa232c21517c510962128b86883b10745cb4463947e1c9c44f883488c328d42a58a350dae1a8a22fcd9505ea365a22dccc50db6331a22cca350daa172435344579bd221946f5406394760ab403182ae88ab34140e48d0288a3334c66a8cc5198e32e454b8cb0889f36543e78d96889b1b1451b4449945e02f453980ba888f04ec1dc42b194760ad453282b0888b28dc0ee81d5077200ec1d5444390c2217452843b58fee1fec147c28f148908e62a68231945e031453280c0843713ec3d3420f8c0e18240bd41c9947208c411c8a370e0228c20e3c1c1037e05e20d5c5650b2906961a28865147d068e1da8a4281b3060427a40cb8c1a182c0bd40c9946a1a9c56786a28163221457c88808017110c22280d9034606c460f81a50436083c00581ab038e07245ff8bed18022ec45e380c917622fb45c180b1145d03265c58b9f01962ecc5d88bef17da2e4c5ca80c90b0e28c2065cbad17362eac5e08bd101962f92107c20f17762f1c5e7421b978e086c5e88be700163002222c19f1891110e62d8c4a8453067c62341b18452110c10a8be70362086c5e9444397fa08545f08bd717b22fec5f78a7b17d908560d88bc7179d06ee0d38bb68363069c1078bbc834f08542218445036206ec21f81a6888b10945c44443883a2e6221fcb570a322d6221ecd11000e344a21ccd4d000a353a218cd5b0f0e35721c9ce2307263882217ca331d22262c749442d9d7a0f6475d442b9dba066c76f421d9dca0024773421b841e2f0410e841d038e2e72107c21b08561094107442b883a2e6a212cb83146a2e141678a2e8847290469f874b1a8107560ea8a36883f173c34f441d972601f45ca441b82fe063c0be4419948a274434489c4882f1c9441e44158bb2196a209c15702a2242a207c3d9136611e2205c96f15ea25a2204c6a5146910162e786a488031f5c0bf43ff8eda25f44b64307860e1f3c51d43cd9ce20f3473943fb8cb20fac06d817e87e72444573891287e31a7451a43eb8caa04bc32c43e986120c040be43e78df6177432a43e392d22b6c4b843df88ea29121eec8d511ae05ea1edc62714650f664f18a34877b0ff42038a4e875f1d2442c43ad8ef61e040bd43ab87860f140be4385814e02a40bc4383870a0e0c0bc41139462166408985948753096c15743a7906a28fa1d2ce71126e39ca1d1c87710f605fa1d0c3bb15020ed21cfc8a7116629421cec6810cfe29421cdc76f02f50e5636f86dd14a10e4e4588a40871b21cc436817e805700ac517438b90a629021c4c8e311c205ea1c3cc7719190afe2ff82be86e320f451f432586da0c921b3c859158e215a0a6ca410e82053442b4203840628e21b2c5c50b790d8e75281971d4d03c6518822d01e10d8651c822b05f10d1e1b9847886871dac44442bb81e228c20d4ca41115e0aea03ec07d035228c219fcdb91b9d0cf671781951c610cee4d18972865b3b1c19640eb946208cc0754337955211da19ac6cf146d0cbe1b9847085f70bec768432d85f63b3a18cc319147d0c962428478863f249c52141c3946e070c51a86d50d9d0c762e5817e86371cec42b4319866a2a7c19b42dd823e0b7218bc6630cb90c4e331866714a10c4673883c71ce50c3e3e18ac10f810bf651d87a715de1e9217dcecb03323b3215bc2b7137d0be651c81b704010bde301897285d722d44424141824205040bf42e98caa2b5c32b42e78f921f2c52842e5824a05fa171ca330c4a2b5c31142e18e821ee216ec15b02fd0b6e520885715fa21420c8c13b08520642102c20514710a061408a3e8403080451c42d9901222ac44542d79306)) (q (ReplayFast.packedGroup 6 0x34ba302ca39046609ee0b38200819f09ec26a40ad819e02b423245bd946617bc2de8a388bff290439d84d902be1f0a2fbc5f704e612c22fec22d05f117ee154817f0bf31cec3e145f794822b1c2ae85b68beb12f406884c08be7083c4b445f1844e17be56583da8bdb28cc27e89830cca0f6a2f5ce571cd239ea2f4c74913321f0a0d2c1a502f9179e1df8a4e8bcb031c06b84648bbf06dc51b85b3158e165a2edc7410e36235427445d38dae05fa2e8ca331306173c38d820f098d17066518cb88b7b130c2638219033a082a2ddc5bb15d214344d187be8b7714344d187bc82e305c426e42e5948228c42b284b102aa0b9424d45b98a9620fa2daca31117616d22dbca4104e605fc39d84d88b6b28c42b28515091116ce51b85d70daa13fa2d5c149027e13fa2d4ca3b12fa1c9c25c80d309a1165e0db8597146d0e9e51f872713c20e9a2cfc561092d16763018a328b3728e410882230415166651c82110442127a2cbc5d7038505660bf816102b2242a08ec4a7023a1022231ca3f13c2118a138c72b04e228fa200c4010dca1b9c2cb44018dc61b9c37486e5080229422cbc7db02fd162624285888b2b1c94485410b821a042c52743fb8f721ef40a983fa8b1f13ec06c438191de29141c088e514850abe1578a9d056515d651f87270ae90576489815d121907b62e684f280e728fc03981ec8b1b24cc49a817e8b172744251407380e628ba2c4c3d909450c9613084d480a30c94522404f80a2013c237458786fe0df40bc447b890a11ea1d0c3a1148515fe017816b09950d661ac889f147d15f646d88dd02f515ee3448a348af31d0427445778f0a22021aac577112e0d5451f4577913628ea2baca3f11260e9a2b9ca2f018a29b405f457180e203022a8ce4f1cc509567218e1704a914b66f78e028a57370c6ef45299b863762293cd9b1b6114961098d848a4735bc6c2443d9ade362a218c43d086114866658ce08a3f332c673451d848e32d222acc9f1969110664f8cba846f08dc646443f98a231a2024c04918c510e66288c62885f10bc2968df0885f108c2958dda8847108c2948dc4884709442938db284a3090422a8d9c8483084c21c8d868427108c109824104a234d2211c4231ae1084e21782130a4a33e2217c41b0a46338a20dc3090a423332184c2470a3e32da123c2470a3a3282123c237087e323a11bc19f048e31e20cfc049046e3192034c1830026097c0344049843e067c6294029801e00340c0804905a600a2180c3090faa1f7c180841a885b26ac39a442b940e1cca122ca070aa107e650886f283e309140f8412b888204aa0d3c1a717ba07e42178bf4843f069c10f842b17bd0d8e1b1842c8a5f14bc216456f9cda3a022b6ce6f1cfd15ae7368e7e8ad3392c72e45679c96396a2aace0d0725153e6f28dfc8a9b379c6fd45459bca37ea2a1cdb91ba115066c88da68a7f364c6d3453d9b2636a229dc2531af5071667681c48a7333bc0e245379986335a29accc119ad14ce6618cd8849b3254655400b801632120d3c24d034e2ee2126cbb51799087676a821c84873b4c10e42299daa3b62106ced31db106c60d88c6c801706c40058c6e8377083462a41b18a6608a41268243037606c460e4533841a3162298c20d18ad087676b821c85f73b2417d442d9d6e10b2233ceb308cd0d8e74783628a5f3a341b144259d16109220ece8908490e4e70f841c84af387412b433d9c360cf41c98e28867b0cf471b452d9bae14ae6e085299b5e149e6cc84559b0610e62118d6c84a734f4129424b9a76092a124cd37049110c669982408847094421884391a62108c6a1443988723542218c4311abd071668081c4847b33fc11e422599f6089221eccf7042509462928251087a33d422a8d06887b10f468a452599be148e66485219966147e64e851d991610fe63a824798c208de0cf8c4e843f2fcc0fc419f885e067c1238237182a2fc410f419f833e3102217cbdb08572ed45e441cd9692073212ccb470399087612c821d08563b8a10ec21d1dd5096612c842f08563b82217c21d1dd10d8e1b18ea3085e3a621b1c3631d5910962128ea1085e3a5a212c3631d55107620e83931c59107619e8e3a84af095c1c98e2a84af0cf471c425584aa0e4c7134255867a38d2129c25304aa108c6a5425588723562129c4311acd092e125825308463522129c4391aad092e2188d648493092412584231a8d092e21c8d54849310c46b14241848209242118d44849310e46a94241886235820e2c1c5048211546874241887a347211ec257047a1154686423d887a346a112c255044a11546854225887a3462109c253042611546844213887a345a106c20d049606ec60c8240841b067c62241f983f2092411e8225182d07e60cf8c42839b084c20e8425041a07340fc843e8a37174451a45179c26384428b8e1106aa384a28bc897147d142645e8a40893b126424e83af1485105600087790e861c521b2c66108290d1e5228485068d09760c48364826f0004131836f04b9045e0c48163026e045a004c0091435070e0db81c283a30744519429185222912281c8831592222a103ca3904062a241034479946a1a9c56186a488e7291423c8a9508e505560aa8a4088ef11dc522446f88de2912280c47914890ec61d88a4289ff1b3451b44f98d9228da27ac6a31469) (ReplayFast.packedGroup 6 0xf741f145178a2e159a3a8cd6b1ae50c1e1d28a42860b0c141838a4e8e7b1cf45208457147d1d3e51880ed14d20aea365cdf3067b1b2c703833c8e9b250473940eb9462013407544d98cca13623a3c14702fd1cf66f4834b1bd5007600f801d020628ba39bc77d116a220239ac9db09690c1e6ca83071b2d0c166cb8d95060a1cce2278a3a8e6336545538d968a5b14b412a472f91021cae4068a4087371dd41cd4729916a1c8628a87bc8bf322ac2fc471f946222d4244471989de2b4427c47158b9e25fc486410795ba0fc2080c5e70202041c1d546f3946e32bc22d8cb9199d087e5178bc7043d17ae20e86c90bd51a8635086f280c30ec403083b88e2719842eb865c8e2328d436a84f28e1f28dc057813505c91c36403880b02f51c2e185870984c20a4c13d40f982de003414d802f0e0902de01782ac816b03e407d83c90509018e05a80b700c60a12228ccd508a232bc65c4707841229d4100470582f20e1426543d387a6293a15bc689056d1c0e66286bd198d0ea651d84030751027e04f80a102f11c063648e568de70ff41de86cd069e0d741b446e9827218fa372ca4308520ec2371ca4308520ee2370c3d5126e290a136ca3f04da0cca36fc8ab095d1b764fa89c884e309c43948a3a866728fc19c8a6d066506560ca8a50859f0b3c51746d98d02000c0be43a994760a541d446d38e8a13a2367c7450d9d076651b81dd14de0762368ca2f006a0d4c06146cf8e8e0ec2338c99b0bff1dcc2ff4585930625ca1d7c8ab075d15f63a287470775072e0bd857d0ce1039e3b784e88073072c01c80e6814b02942c28a308d1735fc6cf8da1089e35ac291459f8b02167a0dcc68b037228da366c0f901f6293a34aca330b9e25fc25e432f948a121419742b7948a27cc15b421f834e087c3398bd6856714442c742ab94760aac55282b28aab064c0bf45178a2e155212ac6950a2e095219ec517067914c631285308863183421842138c4a18340e682131b1509263068248883718940e6841b19cd092e306824a8a77183429d41bb8c4a06ea0d8c6250361108e0e6860d0c4a108c6ec42418c4a18340e682408a4b0734312860d0a49147631281cd0a390c2631281cd061109460e686250c1a09446d84049839a18940244623839a189420d8ce0846f18940e68236833f18940e6819e843f18940e6821e834f18940e681a6848f18940e6824719750936005824c8a5f188c29743638c460d8a212c62308491076311841c8ad31a542b445678d2a159a12bc51704ad0e4e28b8e0f07251b2e34a8e468d931a5472446c78b02205444046c582c605940bc46c382760772360c16d02de05e235fc4511932328a35ec6e70dca05fa35dc4d715c6134a180cd950602365a35bc515134a1ee2167c2cf14691ac651c816704560822354ce710d0239ca353ca39045a028c24f46a5839a18940cf8191070d1a8e1aa88888d430bbc1788a4e8c6b1dfc455888c8a0f18d452044f78a0e13dc06c469f88be36246b48d72889b13b456e844c8d171a2c51a469d926e0f5c521469b8b0a15ca349c71d1219002e3128c4b0d26002a34ace3d070238fa312cc110a36304a311c9a31d3907360e68a2e8c1b18343128a3a8a2f28bc28b862314751a4e0dd81b08abf16042af84968bdb17b43018a328d1f109c1fc46838b06143c2c7415f884e0ec20adc21904b2129a079c0f301d21222020c15302be1372015c0410056132a0a8c15b02a21372340c94b129205fa1a6c34d06ae293a33ec16702d225a233ac17b019619d233bc8af148119d62c1850f01b110ee21d842912e119ce5f780fd17d908560bd85c7019628d40bd83dd042919c638d890c8137037c04d817a8cdf28c4336c5810b0605ea335c15f02a6136a2f8ca330cca180c2f8465f82f60e242f082bc8caf234c4e4427d93ea281428040d589aa09ec13e89a30f7102e605c80d508c905c604d8099091102be24d80af0911055e0ab8170807f00ac01f84ca83db28d436a81ec8bff260c17b42e39466261c2e782e28b4b099413d45a3934614543dc427b84f213520f0c5a50b46294208ac6610bae0782088c111022a13ca090ca39045609ea08ac11502421192004c9ef00111366330817e823312bc2ff84d9023205fa329ca4113ea19462b284ae8237068430e411182360444232464f9cca39da325c4110915192651a86d70a9613ca30cca350dd61b4c23c448b8916066a30ac03d0c2a13ce51a84f3159613d20d3cbc7034d02f601e80bc84b3186451a41cd84b200f40e646479ae63622322ce71129639ca012c0c1004a02f22ddc7cd0b7518fe52181a315420ee231eca330b9219f4260463590c6156c25846339ca639922f7c5ef098d17b610c85ec8c63326c651462f846608122dfc20f0b7d0e8e6f483a31bd518b608c811109a504d62778135089900264cf8008836b0864519898303a106ce0d981b502f118ae3de8ae90f7d18a628587bc8c4f28d436a86128c4b34b43948d2e8bef17dc52046239c220d6470945e78782179a30fccc50dca331a30ec2170422293a2dfc5bf0991184636986108c37145451846198b9e28ca202ca330432101451a4615859e02f2309ca35043210242e48a3282072fbc5f68103021205f20a1c143081110d611a8435079d0ffe1ee83fe8c231b64528460f9bc237da306cd2d04e2))) (q (q (ReplayFast.packedGroup 6 0x14541f343fb87f6290a2d3c7d502fd144e3f988ab1111124e522847d09221402233c6d70daa18443e9817e885f144c10a432d88ce0cb212aca4508fa124c23b41cd8db61fec40885a704aa18340e68625085e380a352c8110ff61a92293c6db0a4d084e40887fb0b4e084a20dc7fb1022106a2a1c6db0a850cfe36d833e88471b6c3fd88110b4e108a292c7fb1022149228ec7fb10221472184c7fb10220c22024c7fb0091188e3fd88110c4508de3fd8811046d067e3fd819e834f1fec0d3438790220e1a123c8110ff6091a126c8110499002e408800b192a32b217dc81305f50cb6409832c90631b6c6da482f9022324a416c81119211a0636d8db689bf0e242f084de8bb322ec28887b8863f290c2ec8935063d174e36a85d287f727fc38342519176168a120c8110db61fec1208527102a09420c7c6e1031e1a02089c51502260fea415c8b50efa221232cc5151346196228fc51f0449208e4bf896e9043015c0be481989fa05fa300c7270c0120566bf8730902729044098a431d86280476248139d86102476246db9b561cac6d64451997e114227ac13d0812248431f41438292050a253c6db03d628da0a0c4a7028213d2408cc870372322235fca37196232f435f47f1948a1fc4237435986b228ea3f4ce651be61fa23bfc7011cd11de63bc877f02f502de1a980b6901f24cc48a480d8c0625ba402c5230a43148421843a9947605f401a83a8900714a429647ff998a07a466345af97de2fb42d885af14a11ff63fd8a3117b219cc0cf47f98efa1fe226dca4107162bec26d44e982f61c34274421f843e1fee5d880a517651ef66528cb90f7906e60dc8a388f8b145445d87c48ff322d43e247f789423632073c80701cd1fc655683de8c0328fc4498370898b1dd430041178b0e045a18fc31f15da13123f7c51b020d1fb66ca83e91b2d1fae1128ccf19c90f4e6ca83d31b2d1fa619e8e528fcf19b439b47e58a9605fa252c4a509511f7e2f1892c844b169c11244318b4e10c211ec5a7047914e62d38538838b169c0e242418b4e0902292c5a70a4909462d38250894b2b7c25247db86a628fa3ebc40307f11f3e51c822b04011f2645a83fa824328e425f8120858f29143ff82c68f8f235c264475f88ae3752318ccd308a2116c31846e18dc21a740be450d8a1a1d7a358ca4113fe158c3cb412194721ac453a81208c3f187c51a47bf9b2a1f7c6cb47bd99a2326422a41db8d3a076a3a3c5f50e8e13022dac5b50df628c23ddc823103e242a3d9c77f0a261ee2272ca4309be2bfc27244eb89d62aec260434391260d0a36cc5070b6d199628686650cb1076e37086d880a728dc11681db00a6075202ac05507751eb60518a308413197c10444e38b1a1cfc271415f82be290a1a1c8ab06851eae46989a30efa16744b9897f14651ea603c874e8be71e142f947a792ee264c4b947a58d1a1a440bd47a38b921b5433084cc8f3f1e7c52142d98efa0b622f9c5830be51e863be81e28f3f10dc16646bb946627843ad45a799e6056467841b18d7606c426a8c66836306c463f44d598e231cc5478c5e8253169c2d6817e81df03bc094817a84eb09d426a42cd94861264166479b8ee6232c4cd897d12e51e5e52084af15ee136a3cac97115b2259a3b8c1c9045a186c32c44d3947e225c26945fd8bfa28e215bc0010112071c0d98a45056e28da277c1c9045613ba3b0c9a305ed1d2e51986610b961302385c74b14811c1e52185e31336137a377ce77084917ce40488af1101082651c820314ee082229bc97f0be506664eb81988a6714dc2998cc5198e32f46588a97195d1b7625f838308dd1b261ba848508e5185e0db86a682eb24340ba8910857f269415f4595948a128c57084a48ad3035c06384868acf199c33186170cc20a2c0bf89430b2911162228a4287270e4c2b442498726159a112c22504911aee0d88c808ad31b242b442538d923962125c24b0c1a094c6be466f849635e2250c24b1aed095e70582568813290450284a1146d056651986ef146902ae51c80ab040a08cc33740db946a28cc2e7898b023a130420480db028a0562341c3dd0ec1005600a86dc813f28bc07b809f0185177e0dc85de8c031804341421984320964260465f8432096425e436f86de16922edc7710bb515fe14d857e888f290c24c844680d30034034448d87b2123213dc29d04f5192e045865e8b3f0df438545559016167a1e9c7d507d21f7c2aa43cd9ce239cc1e683d28aaf1c1c51c45478d7628fa24bc6870a8e155c24b4009917200221a8c3510c950abe1578a3a8e5b09c4514872c887f14c421f47918392082a2b8c571145d03b6518807901d91e360e4822d089b113451b478b845a28da3c4c6910d1a1e1e3c2878302f510464f884a4842b085451a440d882210345274781939e05723bbc38309a90d9e1b38a408ed31c9c51d427b86f609ea3b3ce0904ad0b2652288ed0591195628a86548ecb05943b1c04b09951d860bd80cb0bba1a1426446dd8b0e09ea2e3c7f70db913262e384c88ebf199432d475d93be12d23abc9ff0eae290a36ec1ad13a61a2436e43778cbe05ea05dc0c314ea02ea1bac37506ee05e2083ca35020e129a3adca350dde173c083815a8eb328cc38a86950c120f723abca0513ea11cc1b68a448cbf021c03f86850cbd02960528a2e8eab) (ReplayFast.packedGroup 6 0x290c4cd84e2820b098419841018daa142a07fc101020a03fc1d5457181ea15c22dfc5d50b7d17664cc85d88fc31f844b548d9891203f42d047778eee05e209bc279026d107e20f8a3491a325f41f1405580aa0ec2466cdeb1bd21bac37688c990d621c452846e99486126437448bf919622fa3e2c28d13ea11ba369c71b0da5108e4d287c484ef0a1405a8276839b108c29681cd118f115c6df48a39486228c0be48c5945e00d407b80be91872904455836685c322ac17048c19bea0cf21dec34907790ebe1d78a408b5709c413282610b5624323f1c5190f71050e08e814302fd0b5616a8a448fc32c144b445c58f0a1e1c1ee85c4835f1f8c3f081ae917f266c4b747638d8a1d8a318cca30d7e32fc3184823827a178c0ea47bd91561df43a487b8833b0674411458f82f619b42c742fd947609c44be82fc848f087c2988c67109a329412387bd146922f64bf8968844b0c2411248b9996210c2024ca3117b219cc02444679ad2119a45bca350a921c72258ca41115e12c2458c191146515ee0dc87cf0af628da453c74911761ee239ac8950e69193e5188a41051a126451b8565031d15ce32785731cf11f8e30887e3035d229651d898709710b5624c82d491470eac13bc277077518963f9862490c305542e9428d851a2902050c0a1099516ae4c38a3a85e30cfc2a242e587fa0bc4158418f815e0b920a4c149048616aa012c025031d107e2a4841e8437086c0bd46018fe627544308600914328d438e85cf13c2152c1f9815d0e8d1bbe2b28a36828b28d42e484c1028a11e2367c13d0d9d0c762c689130dde0c7244fc74712251b8e521813b0dc522764bf88d312191dd62098746843728ec3ba821a91371fcc2dc488d916a1de40584857806e08c2327ca431cc20c44327423b946e08ec417436981f60da23a6c74d1ce1172e05680b9098d0ca62e58329121513b627b817a865304fc0a484ec862b0ca418a8470905f28dc24c813b03a91b0e51b84990d8517162e2890c8f5328c407a87a88ffb290c09883c50c7d03b651880f501d91f46667823c8f5f1284417460b945e2f1c3fe41f983f2182a3b4cda30a851c7e290845b14691bce51a851d0de51bf62278d6a8de7116c29044b98ed212e230dc7270f5d119e6bf844f0e6d0e8e3e88466811b02341d1455999461bca258c565096112ae45689fd0dfa12aa19ac61b0e3d08a62ac8334843b08a410e438b888612c4574838a8d6f029405185b48a3f1d2445d86b6844b147c42b82248b6737cc12b44498cde3632152ca370bae1b542d942a3854a0a8c22445b990c616e2121cac70669083610682428b670cd456385b291131bcc41c487f97de04a45f6487d955e11c22bcc8d50af121260d38438905f3634416cda30ee120066e985288a1728c409485d30a1611923f4cbef02162fb23dfc84710621efc29187030a4115ce7268550837b35a40de4463818a02fc2b982cf08c5139638584e48fa7010c02f46819bc637da32bc9fd0fa506f621e8847089d01ee0de807a8c43218c26e407b946e08ec03d45678fd239da0edce7103b639ca29dc9f50cad14e664c824081a318840688566822f06fc009811681f3004400780f8849714e412541c5838a092a17dc1c50a7508a617d8228841b0bec10645438d02150a3fac6811b991dc63408dca836306c4417423d99d608f2378cc7d10591a8620386a08d931b2452246dd8dba291215bc083056d19d63c386748af31fd42bc40b7816e28ea30bc6171471005600880148c4708ac3b8460b82b21bc228dc8011091132646884c882471a143054029814200a2077c51b0245027604e80ee84b72fbc5f6825b020510c6311843090d3075401d81dc8f7b21a43de441b9ba63772112c41b044921ee4be872712190dd61ba847090f322ac2f445d98e9217621c3c387088106a604981a890ef224c3b9888a90eb22bc33688868e8b1df443a4707948627fc3a288e10e0d21d63a4825090df28dc4ff85650df6178c22648319b4220c2434c857199d07d638581f490cf22d42d148658f0a1e0c3414859911e229c445485788b632c212dc005025107ae51c8557041602a40e341e9998a331c0f581e904b521563be884a8fb3094c73447319b2a1f646cb44c98d0a13222d3cd951b2e1efc2d3468b90621cc4345485397de04345f64105820a0402428cce90479213e73886e11ce5213663d882c909725ac5808966909315242af48479b3e20c22afc6870abd21161c38ca4900b0e1c22a4527900a149a421c52307a6149a420cd751b1120f66ee883b9b3e20c46e3483999ca08923eac387194a32e22fcce71031e39ca2f0c7d50bf113262f084c8906f011c050857e906b172423c4029805e00a2419c7370a51149629282410a4e117c6b447378a46149a25ac0a3014a1cdc5184107897a026c083435b8dda12d20cdc21706b6066a409c6850d0e05ea0d4c08d148209cc2ad81a890231c9448b45d9875a176220fca3513c2107a253ccc5094e331a02cc20100b2080a3c5ca3903721a243c582008b0b1db42c2474b9466180c4bf874a8db3290445d86d8901f07242ab471d946a27842e781068c17182c2ee87c681c7038c0bd45798e3a15e23fdc97d0eda25ca3e9c8bf09551b6e72986da8ddf1c9440746db9cca1bba312c8af11191836292852689bf290c26f817a87cf)) (q (ReplayFast.packedGroup 6 0x19be6d187f487f719bc1fd47bf8cde363a250c4a107f51ee62508d8e847b334411e47b399a220e22dfc5bf194d1de62df8ca8801716fc00541b18362329a3b7c1b11951134e0d8800a8883134c220445589a6115221fc4d31949087e10f843e8a63087c29841a7834e10fa18ec9870edd043e087817a85370c7451c408b81160a6a11bc77911cd089611b82248c3f187c520414f900e053a3d1c8fb148115c62b88a2e8bb3025c45044a9846612a214bc2970bb1021e0458086817702ec51744a5894a291227fc07f09fd04fe09f8a3685cb0b9451d476f8b9e163439389e1122d0bf63b7880705f91ca663388b110991c7e4d187288a7f14cc29f46dd8dba337438f8ca9038a214464c86308ea721440e2453f8a7e07123a1c77312d11ce60d3853081cb28dc657845b01c91c8613582b08e3f002c65485328e2f087c29881b10016337417d85331932329a00dc01f0042006c20489ff11450c26184871688cf119c51d44eb9afe3624219431b863629021acc4eb14650306517823106b2030208cc0c702311c764d2866503a605fa38bc71f11711c2651f835313a20cc4138826f0e291a2e51880a3045a1ea225ec03d0979187e2b288af095d0f6e27e83da88631484218861f11e5031e06387b881df03bc51b4523946a152c38e44338d16211a078ca3101460a1407843cf908e20c440a852286bf0d7c21983ce8b7b13f42de41058fb6041237cca4304f21e7a374c9d107bd1b7e1c68a408dbb06c410f85308cef1994568850c8caf056424f42218a2a1bec11045698efa219a0a9c77d02a5156662f819103e914fe31888508a7b3264318431d8d8a1f3a0d2c31d034913a63a489a50f65113647b8de888730264476442394821d2436f43fb8a7a14fc40a8d8c819f00540678a431482232c1fd4335993218c216ac74908450a6e45a87430ef21ee2117c21f087108862b288bb0b4106664f6819883ff1db42fd41fb8e4624cc47c41f9947233742ac883882a7219c4d181530e5107d6633884c83bb214411e855919b502de51d829b016d05de110822f149d053e4558741095d050614a88f0827310f43df412b810628c437d8675115e195a087c7390e2e13a2079c9a310a903be37d85650899039665e8cd2819724fc4a28a50810b0f7445e4081948a28e407281bf145e028c52180a70152161c0408a39145e02940518a410b69020651b8499101a04e406586e903fe07ec0ee81d5099e015c01d8081010a04ac1cb80ee81d3175c3d140cb948a28e45218a2f014e02a42c3880d097e03940df80a5014628c43be88b5096a1cbc43382d5029e0f6406540e5947228bc05280a31462290c52280a70152161c12f83850002039451c8a2f014a028c51880e90aca2902074ca310df60cd2072ca37036e126416a86dd07b2032c3848a3b0cee1dcc46888d7146211ac520870d098a28ca065ca39145e02940518a3113461df428a88b5096a20ac42587210f72180c065815301e603a408780e510161be4243856903ea05043a9817703f11efe47587be901b29140db880c835728c437d81aa91fb268c32a47df93361f7a207c40f1489031e06387c291f715944578154901b291424c8336873705ec1cd880c91f32454567891082a3054439648019002291247bc8c91bd523ce3ff825a91e3100c34742eb8ed60baa477c40913ea11da366ca37027611121e8c3130cb903663c280d88797261c48540b5816a0f2c1e886cc91db01dc03f877911561ee2475c815108d23862908819894e2062452c66d07362212431ca4306d60fb4022485b89f6229240cc45b0e0628dc00187ff02f9203e51988190bdd1f86407844c8f071574431885a8bb302a401785d88d8f1e0c10786c70f0a1f823c1c8e10f0625c2363c20f071225ba0d6c6c7035923a6301899b12dd15660db8a3519321562473c17b0e8213a2400c8d3100123964d186648bdf28cc30184d90bdd238e23a80030349227e51985cf12fe1dec107889e91bb22ac46dc7f310ed233e0e4820491432904139873b0fe6230a43ec40913ea0cda406c70d05f90cbe52281c7065d20064e884a28ff70f743fd47cd9322267c30846298f9a18a23bdc5cf12fe05723b1ca2f0182030c01e865e86771df419d471992fe0862377c99b03a51b4e51c86c506c112a651881c904561bbc244440f93e2103c56f84a88d4b0cf44008df48caf15940b84419948a234c20c45798ef615e21efca4510fa0f7a328c94502fd134e3528a32881310245218a0114810ab626982710559180604a80930ce621fc51845bf836206ec62541e7945e00f40f3458f8736163a112c2251469091e4508a32810f021c2df4237846e091a2ecc0110ec507665218a370266076402b863e828b0514519453b901214ea27fc0770bb112b64d1880c85fb233c369414984c20bf209fc13f02910b9614a82e4866f291419b846e894729142568afd09450a4e38c8a36826f0a4c09b4243946e090c27f44118c0228fa08bc6ff0cad003e0078116834b06946f4440f88222912146c28d081d06f60de8a3a84af095c6f98df508ae36fc2944105820a28fa1dec341077917560dc828d137611ba2c2ca4113fe194218ec19308e904b64bf831c81c704b407141d793461612022ca4307762a0c1db4037808a00dc0eb450b84e20cc20d2cdeb0e7a0692271c0950122) (q (ReplayFast.packedGroup 6 0xbe451b81b90416290445580c70c1628e451880a3046612fc3028a4111561df4519897f0b9e059c17c8a370372082c0ac80d512ca256c32f85f509f61fec2fd80df09990356519897f0efa1d82063ca3b106e0a240e3825f00020c94130870b0082086432080d480832904455877d097e1824303895f041e1c343e180c70ac6010425785d3051a10122fdc45901921b5c2fd460b94661692205c8d3146625fc51c8169081517ae2b585c98c1e17221e6c587101902d651880a31ce20f3405a835d01d516f62908bc708a9169630180f2868b374c5208e611bba14243b3877f0ade0cf41a24585946625fc2e7815903e6197c2fa86e909f61d6c071871b0e46204c2e9840481c725fc2e7871512160e0446b88d507ba038c3e2870d0ac605540a1439d946621c436f886b073a16f204bc1a7194628dc657888908b6115404b44e19466113446685330cfe16f21dbca3f147200342cf83b711690f5e519897f0e5e102c47a88d50747235c083415b92fe056451f835304da0ce4167845902b603241c68901121223d44ee85d312de1cec4cf83a309c10cf67308a431cf639f47388e730c8a39941eb833c88cf36fc460852910aa119a2a8c6db0659153e2d9854e85570aac51d43b782c6003451f859f04be2414362434b8e921612155c03500460aaa1a2c36b0aa10c66196820c853b0a742d2426d947e0d4c3b84131876e04c41364071947e01c41a5831884db05f41a2826c8bb339ec2a8c551041917261b5856d8ece153c1064551883a0cb22a7c5eb065914d66bf85410dfa1282299ca3308ea1aac2e4452f8aa239e2129c2530ad9142e380856c8a13378c6fc44419bc2153a005c00b0a690936126853487e70934299436b9d6214ba1b1ceb106c50cb6758832c833f067c30540ed8f5203b212dc3f30a15013e0278a4484531dcc12d41d78d12241a095c229146d014e0298a368117180c0eb407f8112022a03bc07700fe04aa0a0c36b02810dee1bd8a42852f0aec220414f829e2902048c0910bb100360068296887f1a7c30642bb843e10fa076c0ed057614243f14527948610dc29346ad8e920eb445586b084ef290c05a843704ee04c431f469d867e15321eaca4306fa1be2180c3d512921a7418046ab88ea19e447945cd8e4a2524485435f91761f020a2c5f5023a05140bf413f8b9a04fc485429f8812057a11fc495047e0d7a0cac74d0fda06541e6416b8e1a176c0bd40a1809a05ac14f80a080f728dc09d807a8d431aac35684ae86830d04350450b8a16244a3d7cc4b039918ae4d1862a8c3728ec13780b6891f17d442d41cf8e9a1fb40e7861a889735a451d8d7f089e1eba0f8c85d0a4107be0f781f1091d0bfe17f844a90b32f1c37948159152224444247338cde20543e7460d9afe112448f44338efa216204bc521012b35d46c4843280431bf4306401f8042007c3994019812a025c2d34017802e0064399491f905a1bf447b44d189a228ea461c76f066a077230dce711ce61d34354894703c108a636b8228854b167c390425b92fa224c30d419f978e28bc0cf82a504b511e622188c28803100423c4431978e08bc51788050861108e4ff8563084524663868918923b0e0446983369237148409c404f809e003a48cc49702f524561e78dc68be332c42f8412d919604b2488c12f02fd1f4611e845b0fa108f6422823c921f1cec2e948f9908e1f3a476c29d06dd142e47c83d90a15228e4be83dd12d1149e3fe88a286030c04293423d996232e4476823c91e723cc23a490793a214ea482ca3f06a601bc3b8469f88921a7a47dc8b10f6523ae65888ea89cf19ec27348f79ae623c22f8c8450be10e1e422838691e719ec2264833906614b2478c7bf109917262e4835891d732642e088ea91db326440248eb8f6622c23dec99112f225aa19cca3f04de121419c4771947e09bc242833080a706dc02942bb946201e407a82ba8a4f2064293433d867a394a34fc82d0d3e1dc22f8ccb90f6512e627e85f0846312542488a4e818b26643de40c1945e08c406280c1007a12e2473c0e5193618c23dccd730f7123460e086c08b0b290445d8584917335d421e42018392080245ac1c70aad046608c8a408767290c1d98aaf076d0d6e4c389dd11320d6a317ca39014618ba374c3d90dd1162e2c58a448fdb39c44a38e728e671fb439948a18ed220542a14867843e156462647db98be1f6a42ec8b1100921364168771102b20546c44721852e05e2378ca3b05da1c8226ac1590405019e0dc81b7058e28d2032c06700c9087e10f884d0de21354117482b9482159441547b3993228d43f587b308b632c440241199156046242dc145023a20460bf858d1021215629088b110090cf619e88e31be520e662581a68c43312c22a437b86f609e40af40459486109c02243f182b209641f8455b9482156c31043c990b628ea1b4c76f0d7d01961e4806506d120c652284bf101920ae52088bb0f2d1fd627d82e28ac308bc40243a38746174a268c72711261342211ca411016108a266c8ab101622020eac07d0ac2158c5188a37045a06dc0ea439590ba110c1ca86790999069e0d3884d0de2135442447db8e72319c3788559189a21223a9c4fb07b914fe126853e89a7134c3b7853301ca1d4a13bc27714851b363668a428ee336943b847cf9b4a1fd22a1cda50a85) (ReplayFast.packedGroup 6 0x155c24f86571d0605a435d88b70e6a091c32f88d511ae026c3c380b1115a03520c2ce83068900ee5188a39014601e409c8041046600ec32b8a41012202743d04139948628e451b807b036e0f5414d40d5946228cc0c2897f148228e402082330146024406a8a41008215e403c8a31012233745ec8c4b034e1ce43b78c990c62214429f845b0ce628cc5e382970fd60fec4f085cf1c9a1fcc22b8dd31472290c0dc81b7037e070430c8caf054a11546ff8dbd0a420cfc6ba85450f7e213428b83451b8e04e46b58893068610441d3887b05ce235c04d8228830b01045208091147228c40208a330466028c4f0897f0af203540dc8185018e000c07b81590ba607ba0c2ca4306da28e403c800d008228c411980a30372071c063813702b2117429380f510ae1d3a01dca4306da28c411f8a39001a10dc050804d0466028c0e3803b04f204dc07b82f3006a117402f83a1076206841e081850c3a082a01dca4306da28c411f8a39001a10dc05082330146071c13c813708ba114c29383a1076203d41e083bf0e9e187401d820b030a093c2f3840d03350866242825f07bd07be11c84f281ab28cc2e78a390aae195c0b485230bea027426087470ba605fc289867b0cf204bc1ca80d483c728cc45b897f0efa078c2bc820f074614da03cc079147212fc51985a48347290442f831a83332904048809d8af2031c342809d03310186521813b0932111c0308820833328cc2e789e112fe15e408341498af2031e51985cf13c2107c06341199466173c4f088cb12fe123a067c74911561e0a03cc079147228c40518233008228cc06781670c0a082c17c81b902b228dc0758a4113fe1d243f989990efa0462067c07914821d240208a311472028c1198a331332033c03c89991466232c0ce40cf84160be42ab8159146e06e44ff864b0d5a03ac0678a4081d71b5441a40cf8fe6046203cc04100f2274c51c8a31014608cc52080cf05f21e2c29d8a36819f01e451c877d1466234c4bf867c80f3010451c8a310466028c03c816705f228dc10581590c0a06e451985cf13c228cc45b8a41012215e4063ca33041e25fc0a240c18ed22284227875080f328c451c80a30466010451985cf13c201e410582f90aae056451b8a33116e06e44bf8a410af2083c048814480f328c4519897f0082290c51c80a3046605a403c81c100f6127c32b82190a46024426c407994720594362816302d201045ec8a311896069c36e8cdd0e721dbc0518c990c62214429a8ca31afe28cc3398a411ba6115c0608a3902ca290c2c386c502d228c4519897f008227842e7823302b2085c10881f30bea01e4519897f147205a40ac82190082148c04884d880f328dc11d86c302761264406828f00f211dc02e806d03460e4402b85cd091a1af40f740c18c2e081c51b8caf1112116c2248bc708aa14846ba84eb11421ccc2a2860f01d6116c64c8673178e115429089e10372192452084571ba6290c2c38e831cc235fc051877d04be22ac0678a411156097c051877d08b632643398bc708aa14844f081b90c92115c6e98a430b0e3a0c7308d7f090a0c44132827d029229043f989e10c92030406385f6829328ec6b583530ae20f4c39b8dc91bba16cc1c9856b06d60834196841d1cf61f646ff86ca819f393412480bd147635ac1a988c50ae2213c1e9856b0e6e0dac6e480ce81d728dc52084571ba6312c0d387390ede18c44288d7f194622242248caf08aa116c2908d7509d61ccc3078dbd1b8e37742d983931d0603ac22b8c4b034e1ce43b7863110a235fc6518889089232bc22a8a3708b614846ba84eb0e66183c6de8dc71bba16cc7418e6114860c442b5836b041a0cb420e8e7b0fb237fc36540eb9c9a37fc1a240df948215e4519897f0b9e27843be80911156051434281070e5d03560cc828a819f08346ee854e817b02444f086491126033c191832b017a0522067c0c102fe031e15484fd045103064498a410fe625fc4f0819303da0b3c2a4882701820d9c1428275054613441e487b107fd02d652183ab074212542488231081a108417f4041948228e451882330146182c0b38041097e0be40eb8a368083010452040a19462028c1ae80fb01d501063058a39097e059c0208a31014618140e08233054e11b417c8a37147e031c3058a39097e059c51880a30c0a08cc05081b904160be451b89ff1466178c05a856309f217b436b88cb13fe174c2c6873f0fbd031e51d88370e42098412f8383019d02d617e820f01690106050860b1462010451f40b5930e197c26484fb0735010652087491472028c11982a7097e18140e0816705f228dc21181b9041628cc325899912fe031c51d8837038e097c1c18001008202d41bb40c792fe26643a482fd0736083c05ac4390cbd02860638a3312fe180c6e98dbf17b228c462581a70e721dbc51c860b02ce12fc29e80a30c0a077436e81f907f60cfc51f8233054e070452182a51ad223dc2208d730b36082c10b823f016a0be451b845b195e32643398cdd0b7a374c5208a39014612fc30281c104660a9c6ff846d009a28cc2e78a431cc2059c10581590cbe17d40e8803d08ea0284382860f04be0dbc2cf87671c9a06f41c9877f0a16371c73d8ddd06c61b2c2a8821c818f182c51c8a31014628fc11982a7097e18140e0877d146625fc521837902ce))))) (q (q (q (ReplayFast.packedGroup 6 0xec0dc81c103e6071c0fc84490182151403580fb19ba00ec51c8c4b04660104023816702d2059410f81f91482115c6e986dd193206ec0d8863110a214d46bf8449018215145218a4108ae374c64c8c4b037606c4519821f0c6221446bf80a3037207040f981c7012205240358dbd087e183c2c389e10c9215e44bf877d0fe63a0c2b288bb013e0b3c34c823901ea02f407b83ab112e1a8c43a859311ae097414380d3033903ee7268a4108ae374c64c8c4b037606c4519821f0c6221446de843f0c1e09244f0864903ae1fcc73080fb189606ec0d8821f0c62214421f860f049208e407a81db0ad60dac6ff856c81f715d40f68d6b0b4e35cc6c488471b8e37fc1a240b5893e195c10b82110d76148c04e81490bea0b3c3a386a3102605fc3b18511032618f407a80fd01ee03ec2d082850d6a20ac258870b0f760db405a40d3827a26a41dc40bd83be17ba04fca43062236f44f081b90c9229040eb87f308ae39846bf8dd30aea07b46b585a71ae636244238dc71bba16cc1c9856b06d60834196841d1cf61f646ff86ca80d732640dd81b1043e18c44288d7f0892290c2c389e10c9229040eb877d1d06115c73088bb1ba60d4c12f80bd0ae235ac1e981db1ae6362442387330c1e01ac72682490ad60dac106832d083a39ec3bf8dff0ecd01ae520877d0fe6121413e84b1103a140a023ca3312fe04e441b8047147204e46ff88371d0600bc0088181046601ac2ab80a305f228dc0698e4d1b7e312c0dd8c99036203941f98cdd10a2092c29a833f0416056451f83530efa01047308a33007635fc3958603013d011e02383810959011e5198603147204e46ff88371d0600bc02380a300d6132c119855714820be451b80d303ae28cc4bf85cf1c9a36fc62581bb193206c407283f319ba21441258535067e00ec2b281b9041605642cd85f503360f6420281530ba5066e51985cf037228e410b8159147e0d4c6df8a43189635fc6e98a4104fa14042488495060a01e41508d6b0fee20b42208517068a371c4238d891ae6087c0fc409f9482075c519897f0b9e06e462585f501920b3c6e98a41043e07e421f84410a2e027c2fc81a50bd50326520855501920f742e9810f0f461abc12e4079866601e4198413980d6290c5198603147208cc2ab8041147e097c0dc80a304160be451b8a41038e07042c38a3312fe173c01d856502b217d408283d9080a054c2e940d588520a243eb40d394860db451c823300d6155c05182f9146e082c0ac877d008228cc01d808f106e180c519897f0b9e28e40dc82330146082c0ac8a41007622ec2fa83d702b5023e519897f0b9e28fc2428a410aca06e412f81c704da000408282cf0aaa083a035ca3f148628e40b38165027228e43be8a3312fe01ac1c0867c80d701ac51c8167148203540eb8a3312fe173c7268233008228fc0b2825f1d0605a41a980a30efa36fc62581bb193206c4521803b117635fc6e98cdd0b0a185c1038571118a0394427821f10a21b740fc8535087e0cfc22081191bd2069404786ed0be901ae6b587171472059c52080d503ae28cc4bf85cf1c9a08cc0208a3f02ca097c741816906a636fc62581bb014632640d88a431afe374c01d8cdd101a039442885350fee0cfc0358dbf1ad61c5c66e8c4b037632640d88a4103ae28e451f8a43101a03944288535067e28cc4bf835301461df46bf8dd303e615c4462821f109e07e421f8441023237a46f581a510e621b4069871e80d7127c32b84710dd211bc10b82110bea12f4035875b092a0c14167882d0176110407a80f7109e069408c4139946e01ec20583cc81a7034c2f7411b946625fc2e78a3f097a0414133827e820b28fc1308a41020a0ccc13e8079859e01e208cce610c1e09242b5836b041a0cb420e8e7b0efe37fc3b340d5807628e41198041147e059412f8353120a0ce413686c5059e28e45218485000229041b6827d0aca05a40b3877d1466173c4bf81d707be06e42aa80790dd61bb44b587bd0cfa267c46488d707ba23d426d866d09ee243c279408f9466260c45d8deb034a023c314899f07390286262821480f328cc52085f509e211641c685d300eb1cec26d40419472058c0df8556807728e402084bf007628cc4bf88cb11d1018644a86ed0eb901060208a41007628cc3f980611476224c3b98a3b13c2232c39385a90b720c72030c041148201e43f98a391462028c119803b001a0184519897f00e9018610582f90aae056451b81b9056e018203aca3902d2059c45f803a80c328cc45b820f0231013651984430dd60b0c260403b808200ec51d8a4111b900ee51c8079001a290c21b80a11462013411980a300762a5425d84b700c228e401d84bf008201e4518823301460352030ca3700f61b0c09d868b07aa12642c380610d8a09dc31f82f3006a017c1058075023503564f08a330b9e29043f98a390efa078c0ac86eb0dda082c0b487bd1096267c3da84788077290451c8079146201045198233014604e401d897f03ae035466e8bd91462312c0d387390ede326431888510a7e28e405180790272116c339804100762f1c14b87eb07f6290472684571ba6290c11981b9036e06fc0e08caf054a11546ff8dbd0a420cfc6ba85450f7e213428b8dff1482075c22d8cdd1472024446e81491ad6056448d820b1b8e059c0c240d58c0a) (ReplayFast.packedGroup 6 0x27842bc81490c92056403c404d947206e401d801d02ce05a43be87bd148201d428d87f30b9e25fc035861900c2160c31a828b009a01ee4f684b080f3083c4bf8565117628e4105879101ea172c0bd83dd010e05fa02bca410fe621f440e84b0803b28cc51c801d146e06dc09085a4803b1df4520803b0a3e28cc51c801d097e169200eca33148228fc0eb80810c060074520803b0efa28fc45d8a3900ae01e4185830d0d8a155c07a88130e82168a03cc057003a081c51c8a4103ae290c01d8565147e002445d86e907be121403c8159102601ec35a814e810b02e405684c280af0074103815912fe173c2fa8a391b7e00245eb87391896069c3b78cdd193214fc31888510a6a0cfc6518a4103ae37fc521803b0aca116c51f88bb1afe374c017872b06160c3436986c51112155c100843f0882015c6e38ddd0a121d9c1c9803f10fa0db41bc8e4d030900fe43084ee805f29040eb85650efa22ec37483df080a12142e9873b0ef60e0446b887d02aa19ac386851106bd007651f8a4103ae02043018a390076290400e803f041603d411a87910b36374c66e800917ae1ce462581a7036e134c3b7833503ba14d46bf81f9089203046df843f088232640e081bf037225fc2e78dff0aca1df451f88bb0b9600bc7268517010a12f404b872b011d025e00e803f148200ec45d85cf0aca1e444bf80091472082c07a859b038206fc0dc81d7148628fc25e80dd01b602f42bf842905120fe428c840707fa12a4232869b04ce043413f82310a01021652081d71bfe3984521803b00ea116c6df8a3f00122f5c6e98cdd0dd61bb402b8dc71bba0d142848e830ece10a41bc828907f21dfc203856f067a06541b1820d065a109473b8e651ca61b2c6f483bd1bd501d64cf811680af2f1c6578d7f012a025c29088b1100a067c0c9815310fd00be51c803b1482082c07a8791038206fc0eb8a430aca1df451f835306da035403a825f005e099c02b8084811f099c0644075947e12140db81b914820ce40288757050e04d42e986df00e900fe3018dd319ba00245eb87391896069c51c81b709a61dbc19a81dd0a6a35fc0fc8449018236fc21f84411bfe023c726851702b2007464c81c1037e29040eb897f0b9e398451f803b0e3217d406d80b304be060405e8289007e2f1c2fc81a50ad6183c3b3877f1cf60d8c106832d084a39dc7328e530d9637746e380970c02054c26c40b3948200ec3be80b30b021332059c03b001236fc0ac808f1c9a28e42e7897f003a02d405e8a43085207040df828907f20ff42fa8dd319ba2f5c39c8c4b034e06dc269876f066a077429a8d7f03f21124060843f088237fc28b82170b3632640dc8a4103ae39842b28a3f06a60f7405f81c7007e17e40d2856b0c1e1d9c3bf8e7b06c6083419684251cee399472986cb1bba371c5e3809717da214c30080b30462096c239874707b21dea06dca390382290c1bc8587030202f205fc00101b6041205eca41017616042da40bb8efa021205ace4d02b2374c66e800917ae1ce462581a7147206dc269876f066a077429a8d7f03f211240608dbf087e11040e081bf0372290c520803b0aca1df451f81810a22071c05e8261020a3a0c1ec842905321ddc1fc870b0169023e51c8159037e06e45218a41007615943be8a3f06a6002445d836d011e060401780bf0176160426640bb9482181c386877d07ba083c11b810f0e8224243ad8405059e1a8408080ba817f290c51c81bf003a07041b680d5007605640dc8a4112fe173c3be88bb0bea0f5c0ad401d9ba633740048bd70e72312c0d38a39036e134c3b7833503ba14d46bf81f9089203046df843f088232640e081bf037229040eb8dff148600ec2b28a3f02ce05a40fe816503e61b14741825f0b0e046c37586ed178e00740f981fd037229040eb8a430aca1df451f8353117609b4028849306a20b3c24a8057010a160c28880d9090e122401e86ff017e042c2d881970c2203ec528401d9c9a145c1a28dc7012e2fbc5f6801d0b5a042442780e081f7275c27940e386f221f203dc75b12fe173c520865f0b96038c3ce807b03cd03d645d85830a2212a2070c1a5023103760e081b9038e161c08d40db87b2034e08e889e817b05642fa81c1037229040eb8a430aca374c0e38587020a0f64313811d08ea1aa408c40b581b60d7a03dc505048a10ac03d80891016054203dc3dd00e6057408f814d0e5901e603b8a40801300ec520800909fe28cc51c806d146e06dc090877d133213fc45385910f2a13341c4406d94820d2c325870c801328e400484bf0b4a28ca035c579041e0212032c5810999015e405855e808f28cc2e7897f00f100265218a33147208cc0518a41007622ec02380091482011c51c80a3046601ac105855702b206e40488148801328dc03d81b706c2185c2cc813b09321b1432b823b0d86085c434800106fa01f406680dd01c20ed421a81a300121eac02e847707420b3403680570842061c30e834f00ca05f401a80b480131df41da828f03ca0b642f987e70b26164444a87a50b860024200862a816b0c0c02f409f8cda13b2035c04701221df452087f3147205a401d8565014608cc5218a331176173c4bf8579016a312c0238a39014608cc519821f0dba337464c81bb036218c442885351482059c741816502d2115c0208d7f1ba6)) (q (ReplayFast.packedGroup 6 0x6bc055810f0e36174c27e84b2800328e452081b7146e075c51f80810056000400a8a3b1472290401d8a330022202c0504011805628fc0128e830021009601d8a410012005451d8a391486013451985cf06fa09e4000897d036e28dc2b281b9115e10dc14e827b04e2011c02881590c5e08143c880710b961024146827d07760f2c19083270049014651985cf0ee6290451b8565115e01ec1388a330b560f2c08e896502ae1d1a023c6070cda11aa008cdd31b7e28e40db8a3708b63264657824d19ba00546b482fb189606ec0d880e510a2128419f803b1482002451d8a43178e087c0fc88f7088235cc6ff8a3306b6173c015837d04f200044be81d7147e15940dc8437002207241198bd700e210244fe805107620154726813d0a2e070c03c8096802300ec5208015147628cc0158011000222bc02386070cda11aa03cc8e30c1d01c611981c91466290451b8565115e01e2015ca39002a28ec520803b146600ac4058807014100ae00a8a3b148600ac1bc8381146625f4256402b9ba636fc51c81b7146e116c64c8caf049a337400a8d6905f6312c0dd81b101ca2144250833f007629040048a3b148601343b98bc7043e07e447b84411bfe28fc0eb806b08120144726851713fa27b46b98a3306b6071c4be8565115e3984146827d090611fc04f81c9046608d45eb802b1b7e290c52084370bbe01d2015c765005600f404384550a4206f46e38ddd0a121d9c3bf856f067a0074212809d0bca01c4057409f947206dc51b806b0812337464c8c4b037606c40728851002a35a410f81f911ee290c004804d1476071c0dc8437007607ac0ac862700ea1d9401e82e2813b17e40d28566810f1fa40cb85ae80eb374c0db8a3708b63264657824d1ad20bec62581bb0362039442884a1067e110428b8a4103ae28ec0e081bf1cc211b474185db05a2027402a856b11c61722035ca331472013400a8a3b12fa1dcc520803b036e28dc2b281b9115e01ac0e48233007e1c3c27e85e500e101ae51b8a330ee607ac0ac860300d501c605c85810ba212ca036ca3f148629041b6848504fa187c258870b00e20eac0984015948228e452181bf038200241528a3f036e00ec0dc800d0e4228dc28d82790002161c16988af086e28cc1078015014a01d422e83b1027a1f1c3c380b0802b28cc51c8a43037e070400482a5147e06e40db8a37009a00ec28d87210002083c0068a4104f2161c16988af086e005422e83b1027a1f1c3368787016100560008137002a09c40364075948222bc4bf89e1026e005413885c5016101b64f08a370a3629043f98565115e28cc107897f0b9e192438a85c51216235c0ab8747013e0564036817e809b28e40e086c50002290c51981bf0012290401d804d0fe6202c51f82a5014228ea026ca3902ce07043628e8303fa05945448169148200ec457804d147228cc0db8a370012290c0e086c504f205942c381f303fa05a40df81b9086e00ec16982a5147e01d422e818b076101d64f0851b0b9e25fc52080010aca22bc5218137002a09c42e2871512160f7446b81570b06144404f85d30d46185406c404d9476236c023cdd3147206dc64c8c4b037606c40728a3708b632bc1268cdd10a2092c6b484a1146628ec10f81f91ae61efc4508dbf11ee11041ad8a4103ae37fc0008a430382161c7308075009a290451c81b7146e01d40df8a3f04be1dcc0eb8001146607040dc86c904ca1214204833300d61bb402383551466260c52088750962235c043839c809b0134726860f0a2e1d9c3bf856f06d6176404eca3312fe29040db8a370aca22bc739864502ae02844078581092d025e73083450ece371c3bf81bd0ade0dac290820d08aa0cb45f7841d039e39ea047ca330e2a1d4c3ac406d8f2204fa017c14f102600fa004ca410076002451d802f09fe28cc4cc876d148200ec51c898300da28dc0db812100ca1b1a017c0091466023c0048a3b14822374520800914761db42dd802e811f28ec51c8a37036e048416b402f947e290401d8a33001228ec3b68a39013a202c403872b012e083c01784bf015a228a017c08f148200ec2b28a331486002451d876d147200bc10380a50152029c17588150566161c44c88a30ff621f40b387cd09de155a04eca3f1466002451d8a39013a12fc16b40ad8b060aca04ec08f147212d410381591466290c0048a3b0eda290401d88bb0bb6025c017830d0e5e0c2c03285830da6083c03580e31145025e34386851026083c288858e811f28e4004803b148228ec3b680651466023c40380a0811f00ec520800914761db40328a330372176c3f3820f11ae177412e407b851a01aa03cc03f0e1e172c303866c80d71e8c2588a330b9e260c52085650d2a17d426084fb0ba6032427c811f1221013651989831bd237ac270839d13221f2c49f84e6808f28cc4c181b91482159451f848504ca09f4023833309621bac435839d1192032c4c887cb09cd00761b183188013290400e803b1472002451b81b702421df43d080650b0601ac51940099466290400e803b0a361e842c1877d0fe601340048a39096a0244035809d097e1352026c03b003a29043f980750efa22ec51c816702d21ef43d084331116225402686eb0331013652087f314a2110c03d40099466013451c8009003a29043f984b5007602440dc851b0b9e) (q (ReplayFast.packedGroup 6 0x278401d8a39000200542ab82330392146c2b288af1466173c4bf8025002202942da4011947200fc103400d94860db4007803b14822f1c6ff8a39000200542ab823317ae1ce41158caf044608d422d8457001210dc6e98cdd1896069c3b784d301ca21440068409003621f447787fd020636f4240847d19320aec1828455111214841fd8d75067e23c42a2860f0ece0e4c6de8dff1486004452087f3115e21da008ca3b1ad6050421e8e83108e0072006ca39000200542ab800f007629042b288af00121e5c00680a509521eda006ccdd1472000400a8557045608cc5eb87391896069c3b780e510a2134c007803b14822f1c52185650fc204f40048437115e1e5c38583b3078a0f0c08182bb11120fec1b683b109221fcc2588dff195e088c11a845b08ae374c10384d51932085c22a83050a4235d43df87690a8a003452087f3115e21da006ca3b1ad600340a0843d1d06211c337860f0ece0e4c00e8dbd0022209c41287ef099d007652183111482115c7308dd31b8e377436587d904a639ec20e81d70039009646a8692802b003c01d8a410fe600044578009148610dc51c816902c62a240b28015148628e40b1836d001210dc012840900560e1413c818b076100ae520800f1486000451c802506da1f1454481690cae037a00ac015081200ac05383850b0e09e40c583b0805728cc4bf85cf13c229042b28a39040e195c12386bb0a46235446b8875103620a426e877512150056519897f13c2146c52087f3115e141c25887a3002a029444388170b8a02c200aca39040e195c00a4025807600040078a391482009405280a30b6900965208a3902d22a243f984b10f4622bc28382070cae005651989e10d76173c4bf81451036207c3a38685004a245a008c36d0a36290402b82190b8e160c3c28624801f00045218009147228fc00a800f1c9a337451c8001147e0044186830b0d8a155c115823317ae1ce462581a70ede039442884d3146632bc11a845b1bfe36fc52180091ba6290401d81d7005627b44fe887d06fe0de41c282a51d06081c51d8d691932085c1ad84a119460cfc4448bc71ae623dc2208517068a025c6e3860f037a37a46f585210692021c22a402b800200ec51c8a3f00220c3418586c50aae08ac52085650fc21cac457802b147208cc519897f1482173c0e48565115e056404280310b0600ba018ca410c9a12a2015c203014a1df43974015946e08ac1ea8121093201042ab838502d228cc103891d0e32190c0ce400f807628fc008872b14820004521836d10fa28e4186830b0d8a155c11585650fc204f400484370c3e1c2c1d982331466072445783970b9e25fc007838502f213540c08085005d004651f8a430002290401881d70dd228e401585570466072401d8565115e00444058807007e02041014011946600c44bf85cf1482075c52180010dd228e40158557046608ac0e4803b0aca28fc4578009002228ec006859f009600c451c80010056155c1158233147e290c5208a3312fe173c37481c9007615944578159010a0054343804d081221f448e8379095901363ad897f148215943f084b10f46187c08f817f065204bc0a5820f0e31012e10180a5014e0e1425485870312013c43e864f0fc2187c3878329025e052c343820f02f602642634047884a007201fca33041e25fc2e781590cbe05c440983dd01a50046519803112fe290c00086e9147200ac2ab823304560724520803b0aca28fc457803f146625fc2e78a39046607240ac80850022005201fc203014a02a405388870b0e21f43f0818f0e1e0ca409786870f321742018ca39000200ac2ab8223046a08ac520803b0aca28fc4578009148610dc1b6848508f621f423884910fc220243448653027a00fc3858003076601b41df834c8057290401d8a3f0002290c0048a3902ce05a40b18a891466173c4bf8047101600c451c8a3f14860004520803b001200ac0eb8169115e16140408206806328ec2cf8353054a0e1403480310cae12f406180cd148201dc05d4047947e290c0008a39148200ec004802b146625fc2e786e91512058c0b48565115e011c51c8a430002290401d8009005605a44578585040e029423540479476167c1a982a5070a060c0348031040e195c3ad87190cbe17d425e80c3019a011c204891d04b60574486814702860b7409486850d6a0d9c24d814b0135011e519897f09621e8c08f80730e8e154c489890b085a2354396402b947228cc0b381651512058c0b48a3f115e0edc10c8a3b0be61dcc4c181ad0e85005651c8a33080a00fc2e98409123a1dea008c6870d0a023c38d820f02f613ec32f400194820054000803b147622bc46d4001947e28e40df800104be060418583850e56013400a8a3b12fa00240e081b7146e06e4520803b146601ac2e789fd008e11b43b2803d0df6180c113865f0c7200ac2c08010808f337451c81b71932312c0dd81b101ca214451b8a41147e0004185872b00d627f44f681bf148600240e0804d002a28ec519835b0b9e097c02583851bfe1174234897d1b7e35a401d8565086e1bec30181230b2e087c0fc88f7008e180c1898643112200944b740478e32089c0f5803d046a063438284630c7e01d4726838f01fe0d5c245402b94761dcc520803b115e1cba012c8d510e900461ee8a3b06b61dcc51b8243057a) (ReplayFast.packedGroup 6 0x291452084bf06f200c40818a411476001a018cdd3147625f40008a45195e12fc51b845b17b2037c6b48cdd18be032c3ed88e710a21ee400582fb094228c464c86731cc239345208dff1466312c07a8191178e03bc28e80b501f6030404b80b900ae377428b876700da1dfc31980310166087419680af1cee1914354847501fa36fc05b4007824625f403d8773115e28cc07a835b0c06173c262870d08d6140c2c0866d11220f74038871b0f4e05d42e9817f14a20ae418981e1000d03ae52283791061035646780ea8117291412f8a37090a022c3ab80d481bf337406f40ef995e28dc62f8c4b10b1039e51b85d302fe1c6c07389a9130e173c37d80ff021206e434b887d01de18dc1ac40b788b61f6c2e087eb1ad2317c6258bc70de6090404e8067016d041652280e1020a0994185827a821328dc2b2812b050e1b3a07fc86f14861c6c07389170e160f1c2be83b3081203fa082c987030213ec0e38208820328ec4c387270201040e51b85d701de1bec2b2859710f9040651d889304e6086c4498549107d01ae51b855d10de178c17e89ff14621e3403580a30372204c32b87f481bf1fac06f40ff827a03ba07ec9e111261c9c44d40fb946219cc5ec8cdd0a71030647c80c10131030e00081b50dde030c3d688ce81eb12e451940f38dea0c5a075c5df0405038e41d80c1013900563b582510df6131428a83e70e8200543e440e1948a05bc0b6825f11da0cba06fc7db18be28cc625819110921f5206eca3b089e36fc41e846681b719b444640d9926a03a206ac1b900d5007e6bf88fb0c8e007a069c4a1116208f2067c475002d00ee48188ff098d007e026883b003e006401d40139b7a01346ee801281631df445980b08007000c3bc40cb90721de2064c3870f6502f604284de812b183c02b8457017900ae04a80571bba095a009cdbd0055002600981bf0011031e45584e8814b28c40d5850f0d05027645c891481272784096408d813a1d7c052402b811a024c015404d9afe0132046cdbd147e1b2c046802b9afe00aa061c365157a074a060c01f0032238205fc173088502f66df883a817739dc05740b99ba6029205bc803008d02d611283091aea084a059ce7d06c502be73e8424815b39ec1b140ab9caa3992054cd750f7d029e3b48440814b150c22040a1867e110204fc7690a9902762a1854c813721142284099879e1f3a04bc3cf1b9102564238dc8811f1494010407190ca01c203bc54700ed00260048a4481170864522405180a20ea2043c0eb146902162118a4080c32604030408390a214fc29a407b934212aa039c8b1100a01ca020ce7b0081011e7308e551cca39f42b9804680f31b040a04077855a135a03ac67701d205fa039ce711ce61914180407182460f74087406d8d96231c033406b946e157436b829280cf14ac352405788361422028ca3b08060a5413582ed0569013e49c8442807f317c02740178d9600fc72980471cca027429780171065013e5198c4b03221582026c0951b8d012e4d186030ced010604e8046807f39ec1d2833c806f268c469877d12fe0bda010cd7f00420902019c113146100c6285856f074a3982017c311060d00ae36588c10e7a210c2944023802e069200ec53110cd00060008a4513a200741c0802b0002291401186910d1a1e1a015c4a31481008e0118a41146625fc00e8381147219f41158001148a274425181b90d2200ac2ab808307de1d52015c38103721a442ab83ef0a6d008e0008a4513a200741c08a370d12128c520401d8002008c00e8a4080470004522802310122902011ca43005e000452289d11466173c44e827111a625fc489802b147212942c58595081206e4348868d146e08ac09d855710d21e1c21d83b90dc2180c1f182f700460fd41f086430562131c27d81ca805f00045228a33006229040008a45005e1a4440040319476234c045402f94820004522802b007e28cc4698001003a290c51c822b148a0b641aa8809096a129420489f5011600bc16482c700ce15ec019842907ea1b3401a8023055d00be0008a45101212944fa8409003a290c09d8a39045628fc01780310852100c15586e50dc602dc36683ab036606e401b805d0b121c2201fc001146e290452289f5083100ee40c81f080670eb44d1879480631df44d18794805f09c413785cf13a22272015ca41147205a40b38a330002291446988010f1222f200eca451012237c207401b9466233422685330cfe0f6a007c7f3001d005633689188023173c4bf8810800f1bdc003400f93fe033a001cc4b043d000651c8003036e04845198001119625fc474400d86d21ca2004c48506e9000e0008a4110de00ea000ca391482000c4038a33000212fc405820f01e5000e01d8001147212fc519877d148222bc001897f110216043aa40038b0615da000c03b148222bc52180091472000400787f3001a28dc11583d50082155c41786c30d8a0e14519807d030600cc10386570022000451c8009001a28dc1ea822b00820e141038a43105e155c362803300fa1b0c24c813b001e00ec52088af086e0db422287f1059a0a0c001870b0f2e0b6c4dd885f04e61af4309401193c209644bf8025002200541c0889f0a961b9c1f8401593c228cc4bf8025051e17544698781018d00464f087970a0e1c2c44f83810f3d0036520800d001e)))) (q (q (ReplayFast.packedGroup 6 0x100c37880010096268c030807b0c061adc25f81c1001a22ac3f9800113fe003c2f180f3012216dc1d7804f00e900365218427028201e40fb827904c604dc158845d05e60b14165837b00aa05f401c813d0df623f2002ca331ba629045228013000a003452284bf002628dc0db8a3f000e29040028a4309320a0c23b829113461df445580310806006c0e4855702da0fdc1f6839907220ac443183b90e16017409985a3061e0e14021401b800200c420189a30efa180c5228a37036e28fc3f98007097e239400d80a3045a17f432b83f70b9e25fc3a58399097a09cc158803300ed00367268e61148629146588001032235fc51f84571b7a00c40038d6b0e2e12fc66e8dff18be326462581bb045e087c00688eb047a034c3ea801f0c1a0bc43408ddd0a2e1d9c365877f0c6615bc0598047041a14b4196852900e602ea021c0ed07d100ce2f087e48037268c3be8603115628c4019851511fa006c3e440059346180c51b81b7097e1d140628005146218ec38c86a6800b00043328a37036e22ac51f87f30e92074c139849d09ba0ebc141804300fa27a44fc822d00a6208c17486550cba1464333866301e20a2c002862d0e39004e5208a3f148a12fc00086b700ca000452086b7148a12fc02c8001148201241888a3f009a398402589a300c201ec301809108b606446e98d7f08ae36f40038d6b148a12fc66e80311bfe317c0dc81b7195e3264625803f0b7e06ec117821f0a42039406488c30106183400982f10c1e1d9c1c987d904a6011c29685290e6e36546cb87310fba173c4f086190c922944328807480cb002c02cc04b134628fc030807b0c06024445587f300b2072432b805f0bee05fc20486b50506118202fc6f50c06021c0e886b30d6a25e41c54059947e024445587f30e2617dc0bf840913da152c14182810c92223c35c83d0809b268c3be806100f6180c04888ab0fe627fc00785e30bd20ebc03a80f3017d01265218707018e02141bb404394621454174813d1156031c15f807f02f619b40ea848880370b8408881270cd900564f085cf12fe009409186030efa080c26a87190cbe012429180b101a2220a005c9e10b9e25fc012804b1346180c030877d0372002c33085d70e22196c2a4842e801706e430c864902fe1c94209890b02c2250c49e839f061d001e3b98a3300ca28fc00380eb0182290a003ca450062019451f8001032236fc25f8cdd1bfe317c51b8caf08b6002c22f80070062002c14a8a3700ca28fc52284bf080601b43018a430bc6266c00a89830186232c520806b13fe138c40740079c9a261c301835b000e261c52288cb03f6290451b80d9130e12fc035880e800f290c730808106f2312c07a8c99037616fc01f8559045e039429084d30192214405483fb105a290403d801b013e145c6e9860f0ece1dfc2b7802b0206001a014ca450b3e0d4c01486c111a201bc03480cd0ec500a6522859f06f20a5425f868f0052101c1fe81c7066e016443e8495092208c41a084b080572f1c301845f032228fc1a98dbf14622f6433980b510763774020803505e603dc02188c500be19a438c4021838e23440144015947e291413784bf02de05b412f8905068e1ddc20484e48017000451b845b195e002c522803100ca28fc2e783531b7e12fc66e8dff1afe008472689870c06012c4d18123005639840408c990b7e039442881c50a6a290400a88ab14622f645e3867301be1884224860d0a42210402680b900ae145c3b3877f0ade374c6ee804101ee23143688159036a197c16781ff09f61b5c0b5868709e101062fc8040805728dc03880308043113c6bf8a3708b632bc522803100ca28fc000819106a636fc25f8cdd1bfe317c301804b1346312c0dd8bc70ab2000c11788e709a61f5442885410fd611243068089062229046e98015014e28c45ec867301461bcc64c8841009a008404a80670a5200ac1c9825300e239843ec80470a5a11d40d281b5118902265208a43134628dc4ff8749018e1c1c05e40719482192c0428879018e1c341c483770f1e1052036ca4506e612fc070868e80cb02bc5204031948228ec0188a3f015d0066184808f0e6e0064381403180621eaa024c159020d00c651d8031018228ca018ca3b148600c407582d7146500c651d803105ae28ca018ca3b006229040008d6919ba317c51b845b195e002c17d8d7f089e15046e980af1b7e291464c85bf01ca214422580a1097e39846ff8065178e28c45ec80490ce6037c323809501ba1d9c3ec83930ade011c45887ae806300c451d8a3305ad00c65198031148a290c1b68a3b097e03844be8a370102290409180f50c06032c03688af098a1c3423585810cda01c41ee80e70bfd01b60188a43062239846e98d6919ba000462f8081148a32642df80e510a2312c0dd8a33032207d451d8bc7045e03243dc8a3708b632bc01f85211172026452084bf01c225f403d80f506b6180c00d860f00160bec25080b91bfe1d9c1c9856b0196048c5188bd901f619cc08280970e1a377403687d9016e36fc4f080fd020205fc0448070819706d406a401b946611d400d893f01d100c651d80310f361672060c8cb0ce101963b58065115615a4091871f0e8222943c98674815f22ac3b588930fe6222a018c0311476290c0758a3305ad00c60188a3b14660b5a018ca371486) (ReplayFast.packedGroup 5 0xec01e8268801336fc47b80a10246312c01f80e300ae1d9c1c9856b178e004c081856902a61d040bf866d011608840df8009024a21f4008401394622f643398e610032019c29487d9008e0734011852c801739340058dbf11ee02e428b803f0a42038c02b87670efe15bc6e98ddd002e033c074893f119a1d2a005c001009622ac3018a45097e1fcc005887d0bee04543a581c90cad004639584b0801f33743f5801d0b810036522848511561fcc04885f702fe022c0df88ee800b232c4bf86030675000e5198a45000e2904002800d001e00440098a31097e28dc0db8a43093228fc4f085cf00021fcc455801f0aae0f940088e61001e39346ff8dbd148228fc22b80071ad600c438b8001148a12fc0028a43189606ec2ac800d18be25fc4f0860300061afc0c8822f19621f543e884a119ba17c447b869d0a2e28dc0db82911346374c30787670efe15bc0098bd7146212642e782950d1e05bc0b6801b196228dc0c88cdd18be3264218401b813a377436586330166083419680bb00360ac417982c10bf2057c09e850c803f14544d18a4312fe180c0e4862311ca23f41f586d9027a13d40af85cd0e16156c26c401b804a09c402d890d02f2235c0c180da802725fc51f89e10c0600c425f8a43146e12642e781b7052a1fcc051822d0d4e07642fe86570e320f943a584bd0bea018c1398077059e152c3b184d906aa105a008c97f1196180c19d400f948a003451b81b70062001400384bf002229040188a45000e00140068a37036e12fc12a800f093211dc2408427052a100c3be839905ca0ac417782f5058a05dc16a802d146218743534011948a290c24c847708060a541cc839105620b04022400f9cbe29140008031000a266c0038a41001a28dc6e98a3f036e32c40c887f308ae36f46b58717097e33746ff8c5f0e92312c117821f0be21f543bc86bf0fa2128447b82f10c1e1d9c64c8805001e0e4c290809d1bba1b2c3ec856f005e278446580ad063e08345e3832d017602ac29685290026232c4bf89e10b9e312c00086030322317c33980a3045a090432b8bd90bea06a4008401394622f5c0d485150ff2090400880d717dd003e455829508061bc451f87f303d21ffc25388190562014442f827106aa12741418370801b00040c88a41147e115c6de80071ad61c5c52284bf19ba37fc62f86b7001e000452086b7000a28fc0038a45097e003402c400f989608bc10f877901362144250805913c23934025845b148a12fc66e81b9036e07e43248caf193223dc04986a9007e1a7473085210a2e02742b586810ece1dfc056820d065a02ec31986cb1ba63772006c031052a)) (q (ReplayFast.packedGroup 4 0x1dfc2b7800f0aca00840e385b501f219b416f829f029d003e43e814f0cda16d446c800f0082377404e803f0a4100460188003000a290c004800b1c9a37fc0038d6b08b633740008081193203ac6578a45097e312c0dd85590b821fac62f85bf01ca21440068dbf11ee1c5c2508dd30142145c025845f1cc206445208bd91092201429088b9012a1d9c3bf856f0055003e01a82f30fa5003652088ab0062000c0028a430012048c4bf860301021fcc2bc800d000a39840188003148600240058e4d1bfe116c66e8001010232640758caf148a12fc62581bb0ab217043f580071ad6064462f8a41045e201429088b90e2e16fc072885109421ee404c808d0a2e115c6e9860f0ece1dfc2b78bc70fe6012c2cf829506a628c407d8021012e005418a8ddd07ca009c020400d8a3619b401480a480170a54201806c80132904000807b000e35ac38b8cdd0006001452180eb010232642df80e510a212846578e6108b6291425f8dff1afe012c3fb800f0c8e002c0038d6b1afe000452284bf08b6000c0028a4301d632bc64c800f0c8e012c52080310e2e337462f85bf01ca21442508e61032237fc201861b0622374c00480030062100c003861b0002012c520807b0c0600140408a4301d6291425f87f300c2003433080e9022a072402f82a702b2) (q (ReplayFast.packedGroup 2 0x28cc0018001146e03ac52188cb12fe1df43b04001800200c400180051486002400581231c9a116c66e8c9901d632bc52284bf189606ec2ac85c10fd6167c30180071ad61c5c2df80e510a212847308a411bfe22ac025800d1b7e23dc6e980a10a2e004437d81030aca145432c88fd08ea19a409e860f0ece) (ReplayFast.packedGroup 0 0x28e451a8a2f000228cc01b4001946616940008a330702180c4bf833a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008008000040080001000000000000000044000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008008000040080001000000000000000044000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008008000040080001000000000000000044000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 86, 90, 156, 175, 186, 207, 219, 229, 235, 250] 0x400082008008000040080001000000000000000044000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
