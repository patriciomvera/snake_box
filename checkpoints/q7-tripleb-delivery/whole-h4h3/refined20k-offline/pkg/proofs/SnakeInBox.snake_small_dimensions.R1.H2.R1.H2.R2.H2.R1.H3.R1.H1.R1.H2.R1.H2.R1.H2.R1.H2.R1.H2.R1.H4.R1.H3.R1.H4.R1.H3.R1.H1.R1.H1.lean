import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14d69328a)) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45588b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x176ee62a2)) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15eeb656a)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb4d62234)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x121e3c272)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2bd)) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246)) (.fork (leaf 0x3b86f0d019e3184704e) (leaf 0x13de74282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 49 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(start h 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,⟨(low h 103 [104, 99, 111, 119, 71, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1566a5290)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1de2fc588af) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x184f022aa)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x121892)) (.fork (leaf 0x1d6334658c3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x168eca29a)) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbdd742e6)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdbdb024a)) (.fork (leaf 0x1b635469853) (leaf 0x145e84286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 60 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 105 [106, 109, 41] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14785e)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b43284d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1368bc)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x17def42a6)) (leaf 0x6a054)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x120810)) (.fork (leaf 0x1aa33462845) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14c8e8)) (leaf 0x1da3ac668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb8d6a236)) (.fork (leaf 0x1822e45a8a9) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744d895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd7da8248)) (.fork (leaf 0x1e2344678cd) (leaf 0x141e7c4f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 104 [103, 102, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15aeae292)) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1622bc54831) (leaf 0x11de34270)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x18bf102ae)) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd0d9a244)) (.fork (leaf 0x1d636c6588b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14f8ee)) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021fc3783f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e80c)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2d452825) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12681c)) (.fork (leaf 0x3d06e0d81aa34862094) (leaf 0x14968b514))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 48 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 74] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f69728c)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x114e22442)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17a6ed2a4)) (leaf 0x5a034)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc758723e)) (.fork (leaf 0x1c634c61883) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc296)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1762744d81b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd5da4346)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x142854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 45 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x149862)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1622bc568a9) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1887092ac)) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xced96242)) (.fork (leaf 0x1d636c678cb) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14e86c)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbfd782ee)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x1c629451883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x148689288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x153ea028e)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1816fb2a8)) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240)) (.fork (leaf 0x1ae33c648c7) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1656c3584)) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e43a869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbbd702de)) (.fork (leaf 0x1f22e45a899) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd9dac248)) (.fork (leaf 0x1a233c48851) (leaf 0x142e7e4fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 59 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 51 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15deb4294)) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762d4598a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2b5)) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd259d338)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1508f0)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x18622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f2fc)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a452889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdfdb824c)) (.fork (leaf 0x1b235c6a8c9) (leaf 0x14be9028a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 49 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(start h 2 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 6 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 108 [107, 106, 100] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14685c)) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12781e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x11462126a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x152874)) (leaf 0x4f01e)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x160eba296)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x122e3e272)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x63e)) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x132834))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xd55a3246)) (.fork (leaf 0x3b8680cf1943184704e) (leaf 0x13ee76282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 50 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(finish h)⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 10 5 (by decide))⟩,⟨(low h 103 [104, 101, 99, 119, 71, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1576a7290)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x15687c)) (leaf 0x11620c05803)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcdd94242)) (.fork (leaf 0x1d63346588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1696cb29a)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11d88a)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee19c2b847)) (.fork (leaf 0x1422744c821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdc5b124a)) (.fork (leaf 0x1b635c69893) (leaf 0x144858))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x152e9e28e)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11762726c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x154878)) (leaf 0x73066)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc9d8c240)) (.fork (leaf 0x1ca35462845) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x164ec2582)) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb9d6c236)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (.fork (leaf 0x1a233c66851) (leaf 0x14267d4f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14a864)) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1622bc48831) (leaf 0x11ee36270)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18ff1862e)) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd1d9c244)) (.fork (leaf 0x1da344668c5) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1706d929e)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x12622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc2d7e23c)) (.fork (leaf 0x17a2ec5689d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc53827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xdf5b724c)) (.fork (leaf 0x1ae34c63857) (leaf 0x149e8c516))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 102 [104, 98, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 107 [105, 99, 43] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15069928c)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x115623444)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x153876)) (leaf 0x5d03a)) (.fork (leaf 0x19a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc7d8830e)) (.fork (leaf 0x1aa334648c5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1626bd578)) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb7d68236)) (.fork (leaf 0x1722dc5a899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x124818)) (.fork (leaf 0x1a233c668c9) (leaf 0x14167b284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x159eac292)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1822c4578a9) (leaf 0x138840)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15787e)) (leaf 0x12222408809)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x122814)) (.fork (leaf 0x1d633c6588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x16c6d129c)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc0d7a2f2)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x110619268))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (.fork (leaf 0x3706c0d51a43104a054) (leaf 0x148e8a512))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 48 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 74, 42] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x148860)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x15587a)) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcbd9031e)) (.fork (leaf 0x1b633c668cb) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x165ec4586)) (leaf 0x1da3945686d)) (.fork (leaf 0x1021e434859) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbcd722e2)) (.fork (leaf 0x17e2ec5989b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xba15426845)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12589a)) (.fork (leaf 0x1b6354698c3) (leaf 0x144e82286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 51 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 105 [106, 109, 97] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15e6b5568)) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (.fork (leaf 0x1762d459833) (leaf 0x1398c2)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2b9)) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce19431823) (leaf 0x123816)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x173ee02a0)) (leaf 0x5)) (.fork (leaf 0x15224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (.fork (leaf 0x1822fc5d8af) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c)) (.fork (leaf 0x1b235c6a899) (leaf 0x14ce9228a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 49 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 4 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d693524)) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x113e2043e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1776e72a2)) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (.fork (leaf 0x17e2ec5789f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14b8e6)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb5563234)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x12263d272)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2bf)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd4da2246)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x13e675282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x156ea6290)) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1857032aa)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcd593242)) (.fork (leaf 0x1d636c668cb) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x168eca592)) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11d80a)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x10de14266))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdbdb035e)) (.fork (leaf 0x1b635c698c3) (leaf 0x146685286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 60 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1478de)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e6f52a6)) (leaf 0x72064)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x120890)) (.fork (leaf 0x1ca33462845) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x164ec2298)) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb956b236)) (.fork (leaf 0x1822e45a899) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (.fork (leaf 0x1a233c66891) (leaf 0x14267d284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 51 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15b6af292)) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb155b2b4)) (.fork (leaf 0x1e22c457891) (leaf 0x11e635270)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18c7112ae)) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd159b244)) (.fork (leaf 0x1d636c6584b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x16fed829e)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e88c)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdedb624c)) (.fork (leaf 0x1b235c63857) (leaf 0x149e8c288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 107 [108, 99, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14fe9828c)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11562326a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17aeee2a4)) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc758730c)) (.fork (leaf 0x1aa334628c3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1626bd296)) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11b806)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd65a5348)) (.fork (leaf 0x3b86f0d019e3286308e) (leaf 0x1428d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 45 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1498e2)) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1622bc56831) (leaf 0x11c63126e)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x188f0a2ac)) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xcf597242)) (.fork (leaf 0x1b633c6588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14e8ec)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc05792f0)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x148e8a288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1546a128e)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x181efc2a8)) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x165ec4298)) (leaf 0x1da3946686d)) (.fork (leaf 0x1021e43a839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbc5712e0)) (.fork (leaf 0x1722d44c839) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x12581a)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x1438d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 46 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 59 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15e6b5294)) (leaf 0x1d239464869)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb355f2bc)) (.fork (leaf 0x1762d459893) (leaf 0x139842)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2b7)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd2d9e33a)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1736df2a0)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc3d802fe)) (.fork (leaf 0x17a2d44e83d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c440871)) (.fork (leaf 0x1722a452889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb836e)) (.fork (leaf 0x1f23646b8d5) (leaf 0x14c69128a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(start h 3 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 55 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 108 [107, 106, 124] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1468dc)) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762b45588b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1528f4)) (leaf 0x5602c)) (.fork (leaf 0x13623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc6d8623e)) (.fork (leaf 0x17e2ec5783f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1616bb296)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (.fork (leaf 0x17e2e45b897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd5da4246)) (.fork (leaf 0x378680cf1943184704e) (leaf 0x13f677282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 50 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x157ea8290)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c437869) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1568fc)) (leaf 0x12620c09803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xce595242)) (.fork (leaf 0x1d633c658c3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1696cb594)) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbf57723a)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227448821) (leaf 0x134838))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdc5b1360)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x1448d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 4 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15369f28e)) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x11762744c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1548f8)) (leaf 0x79072)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (.fork (leaf 0x19e324638c3) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1656c3298)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba56d236)) (.fork (leaf 0x1722d454839) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133836))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xd95ab248)) (.fork (leaf 0x1a233c64851) (leaf 0x142e7e284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 51 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15d6b3294)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x11f637270)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2b3)) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd1d9c336)) (.fork (leaf 0x19a3144684d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x150870)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f23c)) (.fork (leaf 0x17a2d45689d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a453889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xdf5b736c)) (.fork (leaf 0x1c23646b8d5) (leaf 0x14585a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(start h 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 102 [98, 70, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 108 [107, 106, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x150e9a28c)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13683c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1538f6)) (leaf 0x6604c)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc8589310)) (.fork (leaf 0x1ca354668c5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c868)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb8569236)) (.fork (leaf 0x1722dc5a839) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124898)) (.fork (leaf 0x1c2344678cd) (leaf 0x141e7c284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15a6ad292)) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1388c0)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1578fe)) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122894)) (.fork (leaf 0x1d636c658c3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16ced229c)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc157b2f4)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b23542c855)) (.fork (leaf 0x16a2b452825) (leaf 0x110619430))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364)) (.fork (leaf 0x3d06e0d81aa34862054) (leaf 0x14968b288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 48 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1488e0)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1558fa)) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121812)) (.fork (leaf 0x1d633c668cb) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14d86a)) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbd5732e4)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdb5af24a)) (.fork (leaf 0x1b635469893) (leaf 0x145683286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 105 [106, 109, 73] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15eeb6294)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb4561234)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x12163b272)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2bb)) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x123896)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1518f2)) (leaf 0x85)) (.fork (leaf 0x19224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc568ab) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b9370)) (.fork (leaf 0x1b235c6a859) (leaf 0x14ce92522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 49 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(start h 5 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 56 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2940704a29874e0eb44a14a2783da07bc4a24a2587ce1242511c4110a1e104a510c43f144212540dc8496944310cc2494a1f8422114c24749f5813e27d250ec49303de027c0e64a1b892607bc04f81ce9433125408881ed03ce133c0f04a178916028c07680e29407054c50149398d4a1aea4f4c085090927ee00e8487003e123c00d802108a227ec4f48303127127a624389fb091e1084228848f13d21232496c3ef092124d60dc893493d30e744f482c71259285643b895d10f1284e0df823694231f940c287e6941f121425d808092cb016c4b28484941b1f1c3eb495b903a256c40f4a079122281a505c1c1045928261a4848a92bf257c44d4a0792be226249ac241046d24fe49f8934940b042c1c984929273121c18c8939062d280e1208230925b0b5c1dc892d13c12806230844293ff0f2428383c692bf22544af889693fb0c0c22449fb86ee1222498c9311276251a4fcc3cf07a2128a4fbc487062e144c18a4935926a250a4fac1cd09be073a4f9c3c10a460efa4f4c37513d127c60f184e503c927be1c1836293db11441818461073e110a4f5c231092d27a621082c705a9279e24981c903a223b40f6894493af04ac4eb49e5830605fc4a249e386a227861e983cd128d277e0e089dd849e08b24ecc3f913b1276e20d8417094527661fe894693af04a44a049d58112022c4a249d384a208b24e8c22d139f058c0b08940939b122c07484d101c9272e45a88c4931b26343a349c9931a1d124e3c98d0e8527164c687409387263439f496992d219a24e0c9690ccd26fe4b48664937b25a433149bb92d219824bac9750cb526e64ba8658936f25d432b49b592ea19524d9c9750ca5259e4b3863c9363259c31d49af92ce18e24d6c9670c6d26ae4b386349353262431649a792e6175a4d2c9730ba9268e4b985d2934325cc2e8499f92fe16d24bcc9790b4926764bc85a292f725ec2cb496f92f616524c1c587130625bc2bc499b930615d24ccc109072a124a4cbc40b0a4e103a4cac48500b206bc03e499382be25024c8c32905d60c6a4c7c0810909263639d894f0e79262e31f82ef0c81234e242807d11a6020a46cc48f026e236409e49258b5a16bc4b5c2b30911259615a805d0915259e318894d0c6525d6327865112e30bd424580a9092925b631f84cd0c8125a632e89550cbd25de164848c930f187430d84c70be1248e30280790c0d26264c486170c0a181c4be8989130225cc30b89230b8e175c2f4898912e625fc30b89230c3217f42ff85f10bca17544c385c492fb176c26285dc9247181c30285bd097e16fa4c4c989124625cc2ec89810b9625f42dd89790b5625dc4b4896d12e225d44b389651186230429d496592ca15224b3c9670aad25d64ba856092e325c42b7496d92da15fa4b4c9690b1d25de4bb859c924725cc4c0897f12f225ec2f685ef0bb617742eb85c70b9216f42df85b70b4a165c491896f12d615dc2bc85730ace24942b249238b0e16042c1807b124526264b9898112fe180430185f1130a17a42eb85c9130f16d42d684b90b5d26162f885db098617724c1c9830ac625242b2498392d6159a491c2df090925ce2e689530b9d26064bf897d0b7125fe4bf898112e625bc4b585890b16160c2bb85790ae6159c4918564930325ec2cc497f92f2169a4bec97d12f625dc2cd497d92f216a24bdc59112a2164a4bcc59f129616824bbc96912e616324b4c96d12d215f24b6c97112da15b24b8c97512e2157a4bac97512ee230445f853892ef25942a3497592ce15524b9c96912de15ea4b4c96d12d215aa4b6c97112da15724b8c97112e622fc45e853692e725942a2497192ce154a4b7c96912d615a24b4c96d12d2156a4b6c96d12de22f445d853492df25942a1496d92ce15424b5c9690ab225ac4b688b9116e14c24b6c9650a7d25ae4b3854c92d325a44b588bb117214ca4b5c9650a8125a62a789678902152a4b2c47d0a79258e00485010015258600484ff0015257e00484fd0015257600484fb0015256e00484f30015256600484db0015255e00284b3000d255600284b1000d254e00284af000d254600284ad000d253e00084ab0005253600084a90005252e00084a70005252600084a50005251e241847f093d2516240847d0939250e23f84830935250623e8481093124fe1c48002927b0bf4003493b85f6001a49cc2f9000d24de17b8006926b0ba40014933857a001a498c2bb000d24be15c8006925b0adc003492b854a001a494c2a3000d249e1508006924b0a1c0014923850a000a490c0070506001248fc0070502001248ec00704fe001248dc00704fa001248cc00704f6001248bc00304f2000248ac00304ee0002489c00304ea0002488c2710011243e1378008921b09ac004490b84ba0022484c25b0011241e12c8008920b089c0044903844a0022480c1b5001123fe0d9800891fb049400248fb8246001247cc121000923de08f800491eb047400248f382360012478c0fb001123be059800491db02c400248eb815e0012474c0ad0009239e055800491cb019c00248e380ca0012470c0630009237e030800491bb017c00248db808a001246cc0430009235e020800491ab00fc00248d3807a0012468c0170001233e0028015000d23360028013000d232e0028011000d2326000800f0005231e000800d0005) (ReplayFast.packedGroup 6 0x220c5184a75910229d250ac86714292bde4328a149337218c4cd4a5190c2266a4b7c80f12dd2676406899c92b7202c4ad8a51102d256e4ad882294cb1e5c525ca550f0926b63ab89ac936b1d544da49b78ea626da52bc74f137d29564e18a5514ae1d34525875c94af295c3b54a5594aa1de24c6c71d1319272638d89c8938f1c644e349598e2a27124e1caf5138625643898a650e4525664ac873095eb1bfc579c6eb15e31b6c577c6c715db1ae452cc6a313571a3c4d9ca4d0cf926ee3108a46949b294c52689bb1366190c30f89aa949b29343374a538c12267e2ef85f2934315cc4d04a4f8ae226824e5c9cb149e267c4554a4f949e22ca4e5c9cb14a6267c4544a53949e22c250aca1510ea294c4374a15942a21f24cdc99b10e6294c436499b942a21ea4b7c96f14a2206a4b7c95b104d26764ce8a51103126764ad8824924b24945288814924b256c41049ad935a24945258764924b295c3b949ad94aa1e024dac9b5135a292c3b149ad94ae1dc24daca550efd26de4db89b514961d824daca570edd26de52a877c937f26fc4db8a4b0ebd26de52b876c937f29543bd498d931a26fc532872a937f256439c49c9939226fc5328728937f256439b49c7938e26fc5328726937f256439a49c5938a26fc5328724937f256439949bd937a26fc4d78647136d26f65268672948f291c4de89b5135a1912523ca4d0ce126864d08a47124a26744b7899b14b12bae178848895d310b40d8848493a3125c12889d0935312341c189a8924712541268922929b25340de809d0135252e4a5806b00aa0122509c4970482284a501ca03092d27d624981ef13e926464c8848693a7125c0b289d293bf277c24b4ae782ea13940bb4ae582f212f40b94ae389120d14284834295c3125c11a84ed0461283e50789e895bf254c0344add846a125a56dc22d092d2b6611b849695af077424a4ad586821222569c31d090d2b460b5849092bb25742324acf92ae0e6a4b0c96104d92b361b2848c95970d842464ac987da1242563c3e90921253e4a780fc958b0fac2484ac38392124a560c16d09212afe09b848e957b252400c4abb83a2124a55cc1cd09252ade0e58492956b073c2494ab383be1252558c1e709292abe0f28494955b078c24a4aab92ba08a2554c0bf090d2a9e4a88046954b03942454aa381c6122a550c0e709152a7e09c848e953b0c6c2434a9b862e121a54cc96108f52a5e1dd848e952b0d9c2464a93867e1222548c07f09092a3e03e8484951b08bc24b4a8b92960a9a544c2e1090925f61b4848c92f30d8c2464a5d86be12324b1c96304e529ce017802d091e0a5c24349af935e29cc31289870c36187431382e30c0e182c2fa8a5d0bb625dc2ee4a7394e625e4303860512fa25e43028a73151229742fb85df1342291c492899d12de29644cd8571096a15ca4bec5f10bea25f452e4a898bb601c42ee4a87891a0d8428a8364950b02f42434a83883a0b1c4cb4a81825a04c44a04a7f80ea01cc4a04a7d881214942074a7b890a03dc01c807c94f31a7c19586a094ef020c2424a5994b216124bcc9790c1d28c6518888a94eb28c44444a7392f21842492c9250b61291e52385c094e3122c02c80f7149129be1dc848e94db1b9c1a786e894d71f941ff87e694d30cd406b894714cf255c4a24a658e4225fc38f4a638dea1bdc37386e90dc2136436c4a618f520f543d54a5f8276123a4c1c38306bd26a6165835e9247045c0f34985814e0792520c9e11482251a4b9c0a506fe122a4c0c3fb07ee128a4eec9dd092d25fe1c3848c93130c3c1888942934b124c0df82050391269e0f08494945b088c516496792920a224bac489068a14441a0496987be0f744a1498f890a263c25e808692db1034295840894b7296c4b6896912ea26c43268967134e26944c4897f130225cc316861b0c5e176c4c289230bba187416885ae924716d42e489230bba176c30e861b0b7a16fc03b82dd0909248e2eb85c50baa17ac2fe89230c2526964d285e51352261c2fc49a79352261c4d385fd0c2a2624317496d949a19da52dc68b0d12296c33c896d0cf5296e4d88649137227044bdca4d0ce926c64d8897b12f2185452d89a70bfd25ee31589790c1e181430386290c3a132430d497994b617ec2fc898514bb268c2f04a5b934626942f349a39346296c52e897912f629644c14a5d924a16ca52dca470b8529662c0829f0b05256639689590e5d295e3b389570ed129563ba83b30eed29465288485102606c44084a51902210b44094a5394a62944249886b08b621a2529c48f14a62944249886908ba21aa529c48710d2084c4354a5190d2287c4354a31892e221c5188884933f22944b088a6949f22b44b188ae934f26942f589a7148e26042e349a5934a293c492899e949f291c2e24a4d8cd61234189866c94971d6c24a81190eb12926070848a948f16f44b285be948b186c30e82e705ca251a521c28b05a929061c683bc947f0d341a589e0947b213c0f9885092570c9449b892b128d28ee51c835313f124de1918937064928e61aa835913c128de0a6814b128928d62478029029a04e24c9c15b132528ce2208517088d28c612188fb092528be119849691eb05bc47a8174945b045c0ee48ed885e10c44a148fb88de122246cc48f027a236424981d1039223ec47689449457)) (q (ReplayFast.packedGroup 6 0x2e2c3fd895a9787187430d809316fa12125dac3a917692f06530848e969f1ea427387aa9347268c5a74bbf87c2054c2484bbd891a25e4565897f0a3a2a9256ec497151a13ac56e4bbb88f21232544c48508562a2254ac48d14ba142c54a48fb91f612225adc49503de028c5ad4bb982a612441f08a82976f1b843784bb58826143420448f795ae23dc5574bb387c60f944a14bb185360c041458966975f107420549ef93de12325d6c6e717061ba252fc48f14be137454f4bab81a603542504aeb95d60bbc2434ba980d601b44a04ba7971220ea4ccc05913312e961b8845715312e8e0fa849497430b3c1668942951f2a3c2608a90973f2b14572499982ea13840b94b3b967626642474b9d806e283a5cdc05909092e661b782b105a923662478493020a236259cc48f033e2ce25cbc97f06fe122c02c8a48972b0db41b98aa895d70284575849297272e3c46988f512892e463ca87b10f6629843c18af4971f1214044805114ed2e3634f86a101a2035c4a24af7835e292e02c816e91d7123c0828205157d2a1654288eb15512be6210840c924b023404784a09657054408a8b2a962323f44a249ef859627ba5bccb7916212d3e5a78b791249256e5bc895a949f293c57c4959925625624dbc92b136d26d649589b492f7293c4bd49bd949e26f257dca4f15f52d36527892b169a292a52acb4d149e24ac52a4a59949e2d3452c4a65969a293c4958a650f8129365a68a4f14992bc65a68a4f15e21c024d5ca4f169a26aa4d9ca4f169a26ca4ddca4f169a26ea4d8ca4f169a26c24d0c9a115ed28564d08a14933726844cd4a519342294258acb4f16292c4e5a78b12933b2de44ce496f96f2200c4b74b8b969e20ba5c4cb4f1061281616082c3128526664cc8a050921258e1298219035a03e41338962932725044c98b87822a05ba5c0c36f1701260e4c1848c970b029c5504a6394c61b143664b8386b60d5c4a34b8187060c2c1b54ac582321252563cac70a3e2b125bfc187031212825bec61d05c6186a4c3c4910f9628444c34a5b969a293c4d98a7912712dde2148414931707dc24a4b7b86da122257eca4f15fa2dec346898b16ee296a5bdc97b14b5262e5b08678969f20a4598882a949f18fc527863f0c822d3c4c58488969f02842434a4f89262bac32049a188c221c25a6cb4d13420a4c5274b4d890e2d344d08295149d2d362478a4f00622682495c92b09222d345a7848e96f3201c5b1880496ef26f457d4b75892a2b5c4d3891116912dce53c867a96e3125408b821b15ad28b6516849496df125c126893496db10f421d8946952f0f4c54b4937878a24dc4f04b6b822205fc5724b69822e06a40bc4b6780462af25b2c45b143e124a49dca9312762b525b1cb63084e06842474b63884a1242523c025157927c651389f09323121c19482eb1322141456949878f9e1f7c3f549b19362261c5234b618d3e033c3504b5f84aa045c0b784f102f52d764a4894096b712544d384e3155d282634f83350d4124f624582f3064e24f45044b59835627a447a89d4925f24b44978a2496af125412581eb134d2d5624a8aa3155e07ac51381e901d612825a9c3c30a420f125a8c69f06621a825a7c749140a1d2a495c74913321d2a5a4c1eb1691249e14e84849233247448c892712552d363a48b3b0e95241648284a0969727844a3839907912d260f484a0968f0d344a34a97853211841e24a6f94de147c54b4b45853211841e14b4385562a2a5a0c491071e11b45124b3f891609540538a7091f711c447d8490967b2b6c128848a9677266408384909673123c105802b157d2cde1468966966b06ac037819696670c1c18289429663125c0e28494965f0c2c230843e96371244155846d09220e3c58d4a419482123a499c491055e2b544998ac4965b0c242268448965703fc4a74b29822a253a49ac935092d2c9e24b825115b62c9606d80d912812c8e080894e9643031c0658944963f123c082820f157d23ee47d8245092526664cc8391091d2c763f787f114221f7c3e487ce9637124420c8a249463123417f836d1529267e24a8255014a2b5a529c8371089249641688091249268e3f487f895db1f343ee4aef8f5a1f0252aca550f312bd63c3879894af1e1c3cf495992b2295a4e2c6ed0e01270e36486dc935726ac35d49bf8cfe1a5a526ca4d0d212bce33f869094cb292c53287ae94972954525879a94ab295457989bf13861d4252aca550f112bce57989c515ea1c5a579caf115e61c0a578ca5915e21bba52cca5915de1b7a52cca5915da1b2a52cc9ab14b21af24d5c9b313561a9a4d9ca4d13661a4a526c9bb149a1a02534c33101a229a24d8c9b11345291e4d8860b148e294c31149bb936226ec4cf860c942b28545184af795ee28c258cc84b10b92c5e426885a962b20cc4204b13906620fa588c80112dd2c3e3f187f4961b1f8c3f94b0b8f8e1f62584c7a50f712c1e3d387b8960b1e9c3dd498d8e162632581c70d13192c0637286f895ff1b9437d4a5b94b61aca57eca5b0d61268e30589ba936326c44d185e29363177c2fb49cb913e272a4d7c89d139526e644f88a2938322744514afb95f61a6a4bdcafb0d31296e57d8a5b0d3926f64de868295f72bec4bd89c1137226bc4d8864a95f726f43434af9937a1a124e5c8a11395257e449895e9463) (ReplayFast.packedGroup 6 0x279e047849303722fcc4f3495797e62aea5e4cb4109de2f2249cc93912ae2edc5c6490b8c3a025430d4ad792ca2b5a612c1af18492ade1c6840117dd2aee2498abb09962ada482c48500b2308414f8904958f0abc2018ac6920b05bc5c98ac512aa27841e24961841a08f40ce80f112c12e46249808d011e2e444ea4999835209440ae8493090a01bc02c8bd7133223d40a08a0f011a023c4ea809f120a240c4928bf312162ada566c2c71831281e30d8097140d25f64be8acc98330dbc618897d8a3225f2610cc2109092d16247820f058e10745a28c1917e1282636c86f117b628245d649c592b22714533c6e70dd22eb407780ed14cd30de23b88df875230b255fc92b109130662478193031a306455f89a305a92a2e1608a8b068e2b32504ca09127124a649482d49723027c4824b4f98262d3c5c84aff96422bfc0d288de986b10641d1840a962307540e981ef162130ce38389c898630cdc1b78acc9833123c0158c18970f09344a089cf170d30be3548c0e985b110c297843e984b058c6124c2b94d21a82614c7b11825309e5798938984b015c0b74a6f884629ba611c4450a32111a547c9390d9d28ee49c89c2935b0dfc4d64afb8e0a2bea588c17911be2c42503c099094129be4f08a6e9747213c5d1885094d71f443ef8a6b140e1faa60ec477059610ac60e4a39947228ea60fc485141e307c5474c2180b22a3a60fc9111249307620c83a30829260e1c189830a3625e25e9caf517a5306e1fe8ac69833123c0cd8abe92a70e8c2244c018dce30043744ab995762ae447d89529453244c5144c17891a2df45f44c15891a11dc1848aca968b26dc5654abd8d1a2af2494c92905b1246648c8b44957b293455e495f8536259a5a0c2b116812bbe225839f08912af649c8b7317f9241e1ed890694831b9c3784a6f94de0a4452049fb93f62af252aca5517a52cde1d1830d166d26ae14682d4940f28443e44a7594ea281a5f9c239047a12825fecbfd17e626aa52dcbfd17e6296a5e9cbd315dd2c2e5e98b0a941b2f4c5064a5597e62ff452a4a5997e62ff452c4a4d97e62932578cbf317fa2bc24d9cbf3136526c65f989b092732ff449c4afd97fa2bf436186d49807300c4af4a079806281a609cbd30f8530465fe86c0981f2ff435f4ad597a61f125a0c4231681241e1d4890692eb25d456a49e3892e08e41248ad8947728ec4f189f8957b00cc55e4a8d892e2b6426b8a8c96db26dc5434b4786962d1a5ecc41d08ee0b1c2054ad595aa2b8c47d8bd892a72bac5494bcb81e602445e54a6588ee2a0a483c41d08ee0b1c5bb4ac388ee0b1c1b5490595722414561890715712d365fe8bd317e62d345778c0514c92e8e5d1895316d925ce4b98b96981b0ea42064c0b822a05ca604c8ef1289301e1c78bee980b2d3c3ca4c03892a223412b888e926312241e683d313c20ab449882d90a060b6a600c34f01de122a5ffcbbb159524c6549893115a92ff635a89b70d6d298e24586d90dc6298a496c48d12f224b45fe4bf1892e2fc456d4bfd870612125d3cba710912fee24b81bf17f3125c1288a02925b2e5c4bc49db93b624b24d2c493020a26925fbc9c512b1268e1498031090d2ec616283ab17612bb657689a297eb1b9c07686e8976f03bc36286e90d9a2eda538c25114e126ee4dd8bf38bb625dc2ee49b7936e12324a1c3a1074a250a5f8c4f7145d2df619c833b128526ee4dd89b116fa181a5f7c491083224b259bc29b166d2fb624989450206279a525c25514952cde1628b3697d7045c12a8af697d312341b78a86946f1ea451b87aa97c701645f14be795f61bc43824be582a225024e3c153138d2f8e0b784e902e12f864c38b8a938f27945b5817500a22512560c29f027e0efa470cad111c22b0257dcafb138d256657d895893932bec4e44b0395f62c0a4c6cafb13192d3657d8b4c94ab2bec52a4a6595f6299250fc493048206e455d49ff822e27fa5b2cb65143e123a56bc17502e62ba456283c89247125408b892311d22b5a5efc23f12c1262e4e789ea91cf239c4a248df82f2237c0b74997829e055c4cb4ba39746262c4a24b83970612225eec7a907b21eaa5edc6f30d8a270a511c419073a288a569cad30a0a2a725eccac315d72bac2444a1f943e084c249844d090d2f5e02c81ab02dd2bee3888bcd0e1d2c5658a8afb17aa1a5257dcafb0d592f5634f86a109aa1a325e9c7bf0f7a055c1f08490935b0c2c54a49b7867a122257fc0cd01921282545c2a915152ace24281ab11a528b624a8a2d0446045c27a8ab2975f25a45d74a6b8fd61fb453587db15d927f623089fc945328a45d84b0196022bfc37386e90dc61b6426c86d697132eec4bc4b5596aa122a4b7c96f1711271e4e389b692f725ec3564b1595f61aba5c4cb89162924ae5c4883c936b26d449589ad0f252f464da8790979f26d43c7499d8ffe26725e6c37b09112e0615f8b80926724cc2444bc988462f225dcc15d17712cf624b833d066e2cf2591c1bb022a2c8a4c2c495049e26125b0c03916c12cae09481c316552b1e563849094df29bc24749bf949e26fa5e5c485009e29da5e4c2b1071e11b41f84bc78ffa26725e2c29d06452a662358a989627121453b84b713d128ce4768a3296f32de4589495b8f061e2a5b0c06d016e2d9a4d5c9b3135624e45b0868c9717))) (q (q (ReplayFast.packedGroup 6 0x2752556c48d0326063c23b830b155a122459e8b52955b11dc1d98b31165d307624683091839309e60e848c957b2af46134ab1892a2ac42688aac947328e41e14a9f93462a7a551c29b08c227ca52fc20b14bd231e165842b12d929764bc851b14b9252e025894a9193232446389cf04a205ba474cae903561032613c68d090e19e453c8c2693b7121404781a714ed2b8624a8ae112892e4e0518b9295272ba4214817492d725ac5bd8a929353123418589a8930326044ed490f921e125a57cc3a315f12b2e158841d05b12f365e689b715952b7e0c1805101122b7a525c1151495264624382ff13212bc636c8af0963712441ef8b1a971b2e3453c848691df23bc4748aa29287093408b8c251501243e12789ea95c3289c0878ab096ef0e745bb493987b624e2590c0b91642031254ec36d05da2a72611c3db08ce0fec6034a71838e2ac2491c495049a248a5c2c48b049e2e1260ec36d16fa2b2a4c5c2511315290624281af184126be0d58b9296a70dbc1638aca94431bc44e4498987ba0f7c23b89891441272e3da8ad495132fdc536848892d329843c14b37966e25a24ecc9d906662602561c37f06162b0a493c9271511300e60189ca95870dbc5614a8d91f62a32503ca070c39306e1578c1a933b29ac4ce4b4b97a21e824a5c0db12952f7e0788bde93c327845a5829916a5277e06c89de938327044d74a09941229024acc32d065e128a585c9b115e526e63da8c1095b705741268ada97bb30a46098bdd15ea2eb45fb4bdb87162b2247ec8fd021a05c249cc42914452d265a48492935b0cdc4d649e78112023404589e6959310645f785091591282636c848b141224e45ed49b5858e0ec41d78c16985730ac34f4b03960626d24c6c98d1369300e60189b89383300c4e04ad595aa2c2a4c3cad50fa9304656a87d292f725ec6084b15962a30424e4c7091391303e3558c0e9327264c2464c19983212324c1c983091928a648a8a28964705445914a6b94d6261a532ca6512b12dde20c8b7692fb0dfc4be4b9d890a022c5ce4bc988462e641468b7c95e32bc44ac4a2588ee0ea421f4aa1949223745504bcb9796121260cc33718312ed62148bb494cb1b145784c37892e30dc532848d092a1224512833709162f242678c1d14e12f2624a824d14ca123461b8bc902ba308c2448a25136e2b8447d8b3d04c22eec48783390676250c19b848b090e118c1858c2d0886124c5b28a03143a2664185851b13dd2666242899900de06ac5eb8059158a076c0888ae7172e27544d54a25944a29942428bc900de2edc2498495091a30dc0ae8c23090e2e0410b822112c2098411084cf042e12140d5806f09260574611824d1432075408a8abb047208ac4928b1300ae064c5b08941016a25324b0c96113c624945ab4b8194ca289424281ab179201bc5db8493092a123461b815d18460934244848708c60c2c5c083a312c2278c56c893511f62b942438a6517922edc2498b8112c230dc512848d092a308c244821f1332122c1bf8acc95cb2b945eb8059158a04445738ac7120a25fc4888937053e283c60f890317212b9647d815d090a0934244848715ca2b14088847709160dfc1d1830b090a06ac037844316ca28744ea8a5d083210141e483bf076a0a7c49789e913c2259449e4ae589160dfc18581ab15ca05bc4b2893d08ee23ec563848b06fe0e8c1858a5d080a2adc48c894696af030c060898e9433286411084cf042e12140d5806f15ca2d5c4d38aff124a2c440138035154e263c48080f516e92e06246830b14ca289424281ab179201bc5db8495186e0574611824d0912121c231890f177609845c0830b177609844878c23090e2664245837f15292e061cf844316ca28745c08bd700b22b140ea811115ce2e4c55d8a1f172225fc47d89aa97032eec245837f152926ae5078ac7053e24da512c48d183a30da4baca571851304e3d98c12976f30dc246847708c60e8c1858c2c9847118c59881b90926112c1d18c229793125c2448495091a299461b8bc909262edc211836f056209344ba89b70672280c57088fb144a0e2c5be8a05135525d64ba8a65091212542468c371792124c5db836f090e2e045a0815d049a124c211848905622f5c0ea839f15762ae447d824116ca24ec4998a6e96831214244836f057e0e0c4be4b81891a11dc24589ad091925d624a824d091212345328c371792124c5db842306de0ac44ba89b70672280c57088fb144a0e2c1db8a0505a925d624a848d14ca30dc5e4848909262edc243820f06de0ac455c8975170207540ae824d0926108c1588b41092607c40ea815d049a0dbc5dd8a8b186212140d58ae5162225445a38a3f071a1004567839713120b1c5ff4b4196820afc1c08c18968312140d58ae5162225445a3838d080224d45644b81891611dc5c04c31857e0e046184bc9884612241b782b108c611b45e48b410896125c0a9824d16d20e7c6118431085e281416a828d16fa23b449d893115ae2d0a61bc48d08ee125c2438c370926122424a848d14ca057412682b106de29ec5a24993857e260a5c0c48906de0ac42438493041e05741268ab903aa2f5c5c0848494f70c2c2464c37986e1232538c24d02ba12145eb81150356016453880d901b629fc53d8992986f118c1858c3696932d244ab4bb78372125a532ca650919) (ReplayFast.packedGroup 6 0x1b643ca87db14da28ec3c58bdd0f3a261c3f08b1c98230c2c2308c2c94030c2c5004a3786720c3c49749158562107448a8bae93731e545a589b894ab25a452a491b8dd2246c37348cd9196233451b49b9937225a46084a6b94d62e2a576c4910f9628445764c15936e25dc60a4ba5883e2e92585c2cd16152bc623b8af094db1b645364a8f951e30aa578c3a315e130ae36c86e118562722470c10504822382609c491033e012c5684c118f163042536ca8f14d9295e52b8c12982324846084c2b8d8a28ea568c491020a090456848f99216299a479c8f311f230aa52fca5f091d2fa64db8be8922b245448b8a0497a72f4c5fa8c01146d29b63708a6c929f11844a748f5890a06ac6104a2395d206ac5114983891a0b2c4c14a0f890a01b45074b9b95d210ac2148b9b11e930ae0b884eb02ed2646243836d13212f960aa8be49787296c51d8bc3185529ae3ed8a6a946f28dc5e04ad59396301456a4a79937629e433d4be3822e09540d78be2982326e46088c05980a1e72469c48500b2234a4ecc495036e086c4cf8255091a125c4ec83b3024e04c40978a81091e280c4e8849112da121449c894293b327640d78af7090925b621582cb12d9276624a8117036e27646178a270436236c24a81b7091a0954516830b16e225c45e2848d12ee125408b821b036e27646178a27133e095401b8145028e123c6148497092a06dc53f89bd02ba29c2614c39d084211dc6144bc5890a0e0c5e248db95ee121446d803702892bde24a848d04aa28b418581b716e225c41c18bc4985f30bc24a825515ee2ab410d81b7133e045c24289a7032a064453f8a7115b1269e57b8495090a258c4d388e304aa06a402981b716e2045c4848bcb17062dfc06f826315b5269e2468af70352269c0298495120e251a59dcb3b15912bde57b89a7135211dc24649a987b62ed257bc9a7092a045c12a8c2f090a2bdc5df848d08ee2a0a617c48d08ee0c2c1c182cb14ba12224d3c053119612540db8255022e269c2488c2f092a124412a89a8985f12140d78951092d26a60db8a0316de26dc5dd89a894172efc50549a595d60bb4249824113492e264bf8b8893470a544d149bb937630bc6078bd515e529b6362848917ce2bec53686d91475276624a821b156130961268117184925661fd895913b128ae06c8a2a9667121c22c8b32940b28141ba8a42953b2a742434c298816249c5df8bea92db09a45dd896c96670a3c599498d95d210a44e34b0b88520f94204494f8852253a590c21d164128b65168494936326c46178c0f17aa2c2a4e1c9c3162a2c04531898c98231edc60849878f6e261a56ac7b715a92c163da898697a32f44582492197a21e8a5e7cbcf1609272637989c895f71bcc57d497b92f61b424dfc97b0da52bf64bd8afc962b2c5436949c3962a2bf252dca5b138526ee4dd89be949f26ec52749b1936226fa477c48b092a23bc557492f925e1232486c14f12192be61638af8974b11a45d249b5936a12324f9c46313e5246e48d89209667121c1b68b32931b30cc4c64a898616237a516c0a71459296652c8a88969f1e543ce8b4e95e31084163892695a72b4c2434a8995122bc25bdc491163e2dec243490d83322432507c485128a27540198a0e929f0e744f04a7194e2253a5d1c69f0d42233c19a8ba2969f2d3c61449bd892e05741348ad891b7235c46d8a0e95eb125c12f8b6e977f2efc24b4c139852304c6028af497330b1c5cc49a7892a028c0f789a6970712140d58a76924324845c14a2b8916093c5154c3782fe23e461b849094f31a3453c89bc945f28bc27c89ea93e70a7c0a189f2957b2af44e148dd8916014c46e8aa4960b2c145838c050f41271e12689c6919306bc02c811311912c9e593848c95e726ec5794b27936e1224185892f88ee2d4a5ebc15d17ad28265048afa97d32fa424449bd8d2a30ba486caad1669237e23088de91cb10dc21c84a296df125c0a98b6e91bb23744728174978b11845e24c0d88ee303257cc47715f1254e22589529417282c24b4b2f87522cba493c40d0a5a102a5d9cbb317692c7e247819f00562c7a463c4770752231a4b2c96500b212141c182cb124d29a6350869f0dce1ba4600835b14d12cce1768b32955f028c5574bdd8f3a30a45ee87aa975b30045d64909892a08540f48ab092a3054c4f2817a932b0e0c4bf837f132a122a505c24d1415291e05d812b148d2eb65368bad091625445fa894493bb26dc4ee48ed91da2cb2478c8f1121224342504bfd88c22bba5b5c24d02a62daa577c8ed15dd2cbe23b8b2e93ff2b144ff49f1892a06dc4f84a9b892e09040dc890e953f125412781b916b5259e24783bf0796259c0a48a9e97bb30a45ee83d70f512cce2438b331535268e4d1848e933f125408b899e9503036406d8a80957b26ec55e4a5b94b62ff42434947822e251a4bdc97b0d3e2c544de867b0cf2134c3504981930212424c5c98b092d26d629489b491f706e424a4b7787b62dda5a9cb5309192f7e0d18bde93bf277c24b4c1b9836124256dcadb092d2b0e19b8ac2935b26b42464c07980e124252eca5d0919252e0ac894a95bf013456f4c2398461242467c8cf11962e324a3c25502e127d659d8c3695932b24248495592aa27d450d894711f624ba556caad026a064c0c7813303fe2c9a59ec1110146)) (q (ReplayFast.packedGroup 6 0x37456f4aa388ee10a41678aa307ea29f2556c059085212540e0848d070625fc4b9815d04d22ab403788f50356258c59a890d13b62e3c5c18ab3033a124404683db151a264424883db18360e141be8ba51845264624989f1132208544f98b4907e62cea4c8c3db183626444a74c23871e0f6c1ce842918462fbc4fc898107ee256422f845512ba23944f04973892e12344b989df177e26d449748fd91fa30da497c9df02a612424b9c15d13bd25de1278ba901b212344bb8ba912e629724efc48d0616277c2458337125d26be242806f135d277e24a89df091a0c2c23b8983075212145f4848d120e277a5f4c25506de0b1c20e8be912f223a44b98b9314962ea2514c3a9091a11dc1638a3714522eba5c9c48500b212344bf8b93172d2cf6246837f12fe01644ca8b3c983b0b3460e4995891a00ec036899493bf123423b848d13be124424a8a9b136e0c2c5a949df891a277c544849293bf125c24a848f0922067c24681c113be2a6c5688c1311c208144db80d913ae2c7c47588d916f6121c53989a512d610d44fb49df8926123424a8491092e0704127848f061611844c183a9090a252c4ef8965092a12342498ab107520c2c2148b5b06720b1c5d98c0d05a6257a4b2c96516562cb4243802b1672297c561836f17720b1c5f48b89121e28ac0b38ba912822a4c5cf8ac1148d2cb64c18485091a0c2c127836d165a10c42178ba1184e29745b68b5c96b712341858b5293bf08044ef89d69563125c1348bb896bb25cc5ae4c37892a09540888171186e2ac2557c49503de2aba5acc29f053a2d6424249db80b2276a59eca2b128128ce2258b1b146527c624a8a27036e27c459e8ab091f70c0c22888fb0886118c5ad8ae0936b26d45ec4af389122bcc4c184849227267c4e74a99889e2a6248bc9171225263614f898c95e72bcc527849518322dbc2494c198912293c24b84951832122c5dcc48d061611dc5dc892f11be07044ee4c19983212224c6c24d131a271c4f281af173e0efa527ca4f0912125c5dd89ad091612341858af3092a11840a989b5058e24bc5d88be906762a6c4768492949f1bf42448497177626b42f88a4f0cf626ec58a8a631866270c243848d0616264c30384950916093c36c8af308c2054c517849717762bcc0a98489135a123424584951642125c1348bbb08c21224246830b185a0e9c1d682c7182d2c862498a9b058e2fa2517c7f7136a28dc1638be91536124c41a8c2d03820804132825f03f628bc5908aa10d8a1a3451d8be70f1a2f4449089cb14222ed457884291766249c14d8b6307ea259a508caf3108612542f887db17d6284402c8b4f161a2c745bc8bc7174e2c644cb8be11072211c42c8a15180629d44cd885314a628f45768a071745265e20e8169132d3066246837f058e3062579c48915e6123419b836f058e25f2579c48d09120c2c57989b7125d2bce24a8af30916125c4e98bbb17722fac3ca86d90be22a1c53c86c50d9a1b8434689bf15fa1184185849105620dbc02c87db049e1f2442188c7092e122c57989d317760c2c24a824f09222f5c0888bbc918f1fdc4638a83058e10741d48acb1732181c1ee8b891252303447489a31492273446e8a93173605bc05181db03ae07645c68ac5128a213c4878a8f121602545818b09157a293437e8b531522283457d8a3717920a7c46a88d713722d2c48a878312f62c3c243867b0f1629b452b8a65133a29ac4b78abf1256215c4d0885f04ca08040fd8203146a2aac55488ff11e12ef64c981ab06de01641638acb032a2e245de892d1602234c47349d38616274c4db892e93a71184248849513a611841858497092a2b6c59881c114492b6e56d849493a70ea45ec89d314162622579c9070921295e52b86070db2122c2f88af316a223345fb8a6714d129963ca8a6517a629525d1c84f10a22e8c0fa843b175a2952466c8cd119e25d251dc60714761a3433d84870be227145ee8a68938b19ec30385f10d1a28ec46789c49343268452889c1177625a2576c7db15d92a3e4df8a8f144223e45264be78db217c433d89bb0d9a1b84245848717ce28244d889b3123a23e2467c607090a233c52c4aa1849e03dc053821d15422e1447b88cb130929a65fb8a6914c92c8611d8247145d232e4658b20936326c436685f10dc22f9c57d891b18152b9e0dc8494986b0b1c61a4a3b8d1a17c4243867b15e628ea5b9c39f182128ee51d8b7316a129664858a5896a317c45a88a3a932f265c4748ae696a32d4452d8bc3123e291252ac79514aa2d32605ca4514b529e65278a78937f26fc5314be592822f946054a9988e62a624e0ca1513812a6620d83791531261624a80a7049e261447b8c089397272c56a8a6112b52366249824111b125a653a8c02938329d44e04b098f2a2c244b48bce94a7294c42a492b92562c5a587c7e1161d268643f89a0942b21fc50a4a7590fe29d24acc3f712b1238647084909227244c5994bdf84be2f7a51bca370919260e4c1848c945728ac2454b99883a2e624bdc3c10a4e0f12590c03516412c062428051012629da57ecafd16021b144bd4ba588ea2e925efc20917bd284e24b815314252a1e23b8495150e26dc19b8b3f13061212543c2c706de2a1a533cbdd14cd260e185847713052c763ed8b1d0fc22c14602898697bb1874173861a94db) (ReplayFast.packedGroup 5 0x912125c579848d155a2b0c2454aad891a2ab44c18485146e30d40d788c900b209445b9847712e60e8c185849517c630945f58977128e2cf45df8b9d14ba0b3c519849315ce2a7c47e83a3091a11dc1858a5d059e28cc249825111f628c40c58bdb16f923f647e89d5128a27a40c5803b159227d44894c35891a25cc5b98477186a12544b98aad0746123451b8251130612145eb8ac5152e06ac0ae806f08ee27b42438a0116ca2cbc5988461182201645b98419061625fc5628973080a101c4ff83bf079a0ed44aa8b5892ff29744bf8b93170e26bc6108bcd004623445424a37891a25cc23b8b73146e2dda5b9caad091a25cc2488b7309262b9c5938bf896e711dc5b94a37858e1232556caad13061212556c48d061612345568477058e297261ac48d186a28dc59b4aad891a0dfc4bf8495155a0164515891717d626544e74917955a12341c1897f122e2c6c4a989db091a25cc57481ab15f1276e03689db0926081c02c8495038229dc4698b8f011a27c410a821917e6286a4a9c973092a12345568b8715d206ac57c4b1b955a125458d848d0a2a25cc556846108ee254c218842f1742245c4bf837f092a0164515839d0382093c0a9894b17be2ee4100820303fa09940fd88ef17ca01b44fd898d16cd2f960a9824f091a2f944a0818102fa279459480271756059c5ca8b6d13152ee65dc84949637123428a897308c211dc4a98431085e2e841ce84911636106457788e912922e1a48bcaad091a11841bf838312e60e744bf8487122e0db42498b6b092227f41348a2893fb25fc2468383155a12540e0847708c225cc2438451073a27f448b849306fe0db45b5849115322b4c03689db129201641278a270832121c1b6839d070a145457488e914460b3449f4a2794ee234c5c7808d13e2289c0fc82150432279c5f988f315ba2ad44ea89b715d6285c5714ad392e61064246848706da0e741c28515170e2ba44748a23059a0b3c49fc35d127e2b4c571831f14712dae02c84950382093c0a98b6b14262fec100820303fa305459188ef164a27544fd898d131d286e4f38a1b11e6283a5c3c97f091a0dfc02c8a2b049e0e0c4e78b8701b601ac5c94aad955a248c4ec849292471254556821b0382248a48bc44b091a11dc1d18515090e245c54e832112a623b42178c1c92471254127848d070625fc4b98923035e01644ca8a41022e267c4e7803716be254424883db08da301a556c4950382093c246851507060dfc4bf8973073a01645158aad127212444a5847716162a8c5fe849317f6090457a8a130402080c0fe826503f62c8c5578ba91282276c4fd8b5517da))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008008000000080002000000000000000008000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008008000000080002000000000000000008000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008008000000080002000000000000000008000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 157, 175, 207, 219, 230, 235, 242] 0x4084008008000000080002000000000000000008000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
