import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xba16c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe05b924c)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc4581300)) (.fork (leaf 0x1762dc598a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef3dc)) (.fork (leaf 0x1fe3bc758e7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11a804)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeb5cf252)) (.fork (leaf 0x1e639c718a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (.fork (leaf 0x17e2dc5789f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4)) (leaf 0x79072)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩,⟨(up h 119 [117, 115, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 113 [115, 121, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (.fork (leaf 0x1ba3546689d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xcbd9031e)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x13866927e))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x101dfc260)) (.fork (leaf 0x1fe3dc738b7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xbcd722e2)) (.fork (leaf 0x1de2c45782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8)) (.fork (leaf 0x3d03e0780e91c832054068) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (.fork (leaf 0x19e3346588b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1422644b889) (leaf 0x10e615428)) (leaf 0x7e0bc0f80f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 7 7 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩,⟨(up h 123 [127, 115, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(low h 116 [114, 120, 124, 100, 84, 52] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744c821) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a)) (.fork (leaf 0x1e635469893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc7d8830e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e)) (.fork (leaf 0x3e87b0f41e6388690b2) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb7d68236)) (.fork (leaf 0x1d62ec558a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b826)) (.fork (leaf 0x3d8770e81ce31853066) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (.fork (leaf 0x1ce33c648c7) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x14224447889) (leaf 0x133836)) (leaf 0x12620c09803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 6 6 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(low h 115 [116, 119, 123, 99, 83, 51] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe7dc8250)) (.fork (leaf 0x1ce394718a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x122814)) (.fork (leaf 0x17a2b44e83d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x13623445883) (leaf 0x131832)) (.fork (leaf 0x87) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1622bc56831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf75e725a)) (.fork (leaf 0x3e8770ec1d63886506a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0xdd5b324a)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x11161b268)) (leaf 0x14227c1081f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 113 [114, 115, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩,⟨(forced h 2 1 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 53] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 7 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x20238440861)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12781e)) (.fork (leaf 0x1a233c66851) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc658523e)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf225c)) (.fork (leaf 0x1de39c678af) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb5d64234)) (.fork (leaf 0x1d62bc558a3) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xed5d3254)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xd55a3246)) (.fork (leaf 0x1aa334648c5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c264)) (leaf 0x640a813024043084)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 7 (by decide))⟩,⟨(up h 119 [115, 103, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe6dc6250)) (.fork (leaf 0x1fe37c6b89f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcdd94242)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x15226444809) (leaf 0x102dfe3fa)) (.fork (leaf 0x3fc7d0f61dc3785f07e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11d88a)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xf55e3258)) (.fork (leaf 0x3e8760eb1c43285506a) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0xdc5b124a)) (.fork (leaf 0x1d63346584b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x110619268)) (leaf 0x13a26c0e81b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 111 [107, 127, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩,⟨(low h 127 [125, 123, 119, 111, 95, 63] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩,⟨(low h 117 [118, 113, 125, 101, 85, 53] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 101 [102, 117, 37] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13783e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe3dc037e)) (.fork (leaf 0x1b235c64859) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc9d8c240)) (.fork (leaf 0x1722dc54839) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xffdf83ee)) (.fork (leaf 0x1f23d4728d5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb9d6c236)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf15db256)) (.fork (leaf 0x3d8770e81ce38863066) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (.fork (leaf 0x1d232462889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x10d613266)) (leaf 0x1322240c809)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 108 [107, 100, 44] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 6 (by decide))⟩,⟨(up h 122 [124, 114, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 51] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe95cb252)) (.fork (leaf 0x1d639c718c3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd1d9c244)) (.fork (leaf 0x17e2ec5789f) (leaf 0x141852))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xc2d7e23c)) (.fork (leaf 0x1622b448831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf95eb25a)) (.fork (leaf 0x1da3ac668ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b724c)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1422744d895) (leaf 0x11361f26a)) (leaf 0xba15426845)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 113 [115, 117, 97] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩,⟨(up h 118 [117, 102, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 3 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe0dba24c)) (.fork (leaf 0x1c2344678cd) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11f80e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de)) (.fork (leaf 0x1de3ac738af) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb4d62234)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a8a4)) (.fork (leaf 0x1e63ac718a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd45a1246)) (.fork (leaf 0x1aa334628c3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264)) (leaf 0x610a212422843084)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩,⟨(up h 119 [117, 115, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 113 [117, 121, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe65c5250)) (.fork (leaf 0x1fa3746689d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x121892)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x140850))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8)) (.fork (leaf 0x2023e47a8e9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbdd742e6)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf45e1258)) (.fork (leaf 0x1d632c5586b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb024a)) (.fork (leaf 0x1d6334658c3) (leaf 0x144858))) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1348b8)) (leaf 0x13e25c0f817)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 110 [102, 126, 78] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩,⟨(up h 124 [122, 128, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩,⟨(up h 117 [101, 85, 53] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c5788f)) (.fork (leaf 0x16629451883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c)) (.fork (leaf 0x10f1d3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x120810)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0xff5f725e)) (.fork (leaf 0x1ea3cc72875) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb8d6a236)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf05d9256)) (.fork (leaf 0x3b8740e71c431853066) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd7da8248)) (.fork (leaf 0x1ce33c63847) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16625449883) (leaf 0x10ce12266)) (leaf 0x18620c21803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,⟨(bitC h 40 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 22 5 (by decide))⟩,⟨(up h 122 [121, 114, 58] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩,⟨(low h 115 [116, 113, 119, 99, 83, 51] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 99 [103, 115, 35] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1622a452889) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x129822)) (.fork (leaf 0x1d6394718c3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd0d9a244)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x13be70280))) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x105603262)) (.fork (leaf 0x5602c) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11e80c)) (.fork (leaf 0x1822c456891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf85e925a)) (.fork (leaf 0x1da3ac728cd) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12681c)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x1458da))) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436)) (leaf 0xea1cc1a833)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 113 [114, 117, 97] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩,⟨(filled h 21 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe25bd24e)) (.fork (leaf 0x1a233448851) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc758723e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12f8ae)) (.fork (leaf 0x3e87b0f31c434859072) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb6d66234)) (.fork (leaf 0x1d62ec578ab) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8)) (.fork (leaf 0x3d0760e81ca38852064) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4346)) (.fork (leaf 0x1aa33462845) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264)) (leaf 0x7f0fc1f03c0700c0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 1 (by decide))⟩,⟨(low h 121 [123, 125, 113, 105, 89, 57] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 82, 50] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe75c7250)) (.fork (leaf 0x1d639c728e3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc)) (.fork (leaf 0x85) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbfd782ee)) (.fork (leaf 0x1822c4578ad) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x12d82a)) (.fork (leaf 0x3b8760eb1c43285506a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0xdcdb224a)) (.fork (leaf 0x1d633c6588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268)) (leaf 0x13e26c0f81b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 113 [114, 115, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩,⟨(forced h 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(low h 117 [118, 119, 113, 101, 85, 53] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c1380)) (.fork (leaf 0x1b235c4c859) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xcad8e240)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x130830)) (.fork (leaf 0x1ee3cc738b7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbbd702de)) (.fork (leaf 0x17e2c45788f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256)) (.fork (leaf 0x1d239c728a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (.fork (leaf 0x19e334658c3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x10de14266)) (leaf 0x19222424809)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 108 [107, 76, 44] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 5 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩,⟨(up h 123 [121, 115, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,⟨(up h 116 [115, 114, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xea5cd252)) (.fork (leaf 0x1d639c71863) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd259d338)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc357f2fc)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfadee25c)) (.fork (leaf 0x1da394668ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xb215c23817) (leaf 0xdfdb824c)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e)) (leaf 0xde19c27847)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 113 [115, 117, 49] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 13 5 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b9370)) (.fork (leaf 0x1a233c668c9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc4d82302)) (.fork (leaf 0x1762dc59893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xfbdf025c)) (.fork (leaf 0x1de3ac738cf) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xb4561234)) (.fork (leaf 0x1762b45582b) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12a824)) (.fork (leaf 0x1e63ac718c3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x123896)) (.fork (leaf 0x1c632c61883) (leaf 0x142854))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264)) (leaf 0x2102202402803004)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩,⟨(up h 119 [117, 115, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 113 [117, 121, 97] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ca2b452825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250)) (.fork (leaf 0x1ba3546685d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x121812)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1025fd260)) (.fork (leaf 0x1ee39c5b877) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbd5732e4)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xf3de0258)) (.fork (leaf 0x1101e9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (.fork (leaf 0x19e3346584b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1722644b889) (leaf 0x134838)) (leaf 0x13a2540e815)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 110 [106, 102, 46] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩,⟨(up h 123 [115, 91, 59] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩,⟨(bitC h 51 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227448821) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e)) (.fork (leaf 0x3a43686b0d41a630849052) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc8589310)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfedf63ea)) (.fork (leaf 0x1ea3cc728d5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb8569236)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b846))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12b8a6)) (.fork (leaf 0x3d8740e71c431853066) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (.fork (leaf 0x1ce33c638c3) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16228448889) (leaf 0x10c611266)) (leaf 0x14620c11803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,⟨(low h 105 [106, 107, 109, 97, 73, 41] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 6 7 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 4 (by decide))⟩,⟨(up h 122 [121, 114, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(low h 115 [116, 113, 123, 99, 83, 51] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 3 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1722a453889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe7dc838e)) (.fork (leaf 0x1e63ac728e3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x122894)) (.fork (leaf 0x1822fc5b8af) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2)) (.fork (leaf 0x4f01e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc157b2f4)) (.fork (leaf 0x1622b454831) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf7de825a)) (.fork (leaf 0x3e8770ec1d6388650aa) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b3364)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x11161b434)) (leaf 0x1622bc1882f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 113 [114, 117, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩,⟨(filled h 14 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 12 7 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e899) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12789e)) (.fork (leaf 0x1a233464851) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc6d8623e)) (.fork (leaf 0x1e62dc59893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12f82e)) (.fork (leaf 0x1e634c59873) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6565234)) (.fork (leaf 0x1762bc5588b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeddd4254)) (.fork (leaf 0x3b0740e51c431052064) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4246)) (.fork (leaf 0x1ca354668c5) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c416)) (leaf 0x3f07c0f01c030040)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩,⟨(up h 121 [105, 89, 57] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,⟨(low h 114 [113, 116, 118, 98, 82, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc638a)) (.fork (leaf 0x1be33c4f85f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xce595242)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19226444809) (leaf 0x1035ff260)) (.fork (leaf 0x5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbf57723a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0xf5de4258)) (.fork (leaf 0x3e8770ec1d63285506a) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0xdc5b1360)) (.fork (leaf 0x1d633c658c3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x110619430)) (leaf 0xbe16c0f81b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,⟨(up h 111 [103, 79, 47] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩,⟨(forced h 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 4 3 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩,⟨(low h 117 [118, 119, 125, 101, 85, 53] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc568ab)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe45c124e)) (.fork (leaf 0x1f23646b859) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xca58d240)) (.fork (leaf 0x1722dc4c839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0)) (.fork (leaf 0x1fa3d4728d5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xba56d236)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256)) (.fork (leaf 0x1d239c728c9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (.fork (leaf 0x1d234464889) (leaf 0x145683504))) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x10d613424)) (leaf 0x15222414809)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 108 [107, 124, 44] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩,⟨(up h 122 [126, 114, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 2 7 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩,⟨(up h 116 [115, 114, 100] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xb255d2b8)) (.fork (leaf 0x1762b4558a3) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (.fork (leaf 0x1d639c718a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c336)) (.fork (leaf 0x17e2ec5783f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x106605262)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc357f23c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e82c)) (.fork (leaf 0x1da3ac6686d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdf5b736c)) (.fork (leaf 0x3b86f0d019e3184704e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a)) (leaf 0xbe15c27847)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 113 [115, 117, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩,⟨(up h 118 [117, 102, 54] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 13 4 (by decide))⟩,⟨(low h 103 [104, 99, 111, 119, 71, 39] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe0dba372)) (.fork (leaf 0x1a233c66891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11f88e)) (.fork (leaf 0x1762dc59833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xfc5f13e0)) (.fork (leaf 0x1de3ac7386f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb5563234)) (.fork (leaf 0x1762bc558a3) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xecdd2254)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (.fork (leaf 0x1ca334628c3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b414)) (leaf 0x2402803004003004)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 21 6 (by decide))⟩,⟨(up h 119 [117, 115, 55] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x138840))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe65c5388)) (.fork (leaf 0x1ba3344e85d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcd593242)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19224444809) (leaf 0x102dfe260)) (.fork (leaf 0x110a1f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11d80a)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258)) (.fork (leaf 0x3e8770eb1c43285506a) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb035e)) (.fork (leaf 0x1d63346588b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1722844c889) (leaf 0x10fe18268)) (leaf 0xba16c0e81b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 8 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩,⟨(low h 117 [119, 113, 125, 101, 85, 53] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c629451883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc024e)) (.fork (leaf 0x1b235c6a859) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x120890)) (.fork (leaf 0x1722dc5a839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0xff5f73ec)) (.fork (leaf 0x1ea3cc6a875) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb956b236)) (.fork (leaf 0x1622b45288d) (leaf 0x128649276))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf0dda256)) (.fork (leaf 0x3d8770e81ce38853066) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (.fork (leaf 0x1a232462889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12422)) (leaf 0x12222408809)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 5 (by decide))⟩,⟨(up h 122 [121, 106, 58] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 83, 51] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb155b2b4)) (.fork (leaf 0x1762bc568ab) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1298a2)) (.fork (leaf 0x1e63ac738e3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd159b244)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x105e04262)) (.fork (leaf 0x5702e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11e88c)) (.fork (leaf 0x1e22c456891) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf8dea25a)) (.fork (leaf 0x1da3ac728ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdedb624c)) (.fork (leaf 0x1a233c6388f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x13583a)) (leaf 0x20230440841)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 113 [115, 117, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩,⟨(filled h 22 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 103 [104, 99, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe2dbe24e)) (.fork (leaf 0x1e6354698c3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc758730c)) (.fork (leaf 0x1e62ec59893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e)) (.fork (leaf 0x3e87b0f41e638859072) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11b806)) (.fork (leaf 0x1d62bc5588b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeedd63aa)) (.fork (leaf 0x3d8770e71c431853066) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd65a5348)) (.fork (leaf 0x1ca33462845) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a)) (leaf 0x11620c05803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 89, 57] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,⟨(low h 115 [113, 119, 123, 99, 83, 51] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c738c)) (.fork (leaf 0x1e639c728e3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (.fork (leaf 0x17a2ec5689d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x103e003fe)) (.fork (leaf 0x7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc05792f0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x12d8aa)) (.fork (leaf 0x3e8770ec1d63885506a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xdcdb2362)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1762744d893) (leaf 0x110e1a432)) (leaf 0x1422741081d)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 113 [114, 115, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩,⟨(forced h 2 0 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 85, 53] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x128820)) (.fork (leaf 0x1c23746689d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xcb58f240)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1308b0)) (.fork (leaf 0x1fe3dc738d7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xbc5712e0)) (.fork (leaf 0x1de2fc588af) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828)) (.fork (leaf 0x1d239c72869) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (.fork (leaf 0x1d633c668cb) (leaf 0x145e84506))) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x10de14426)) (leaf 0x13a2340e80d)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 110 [112, 102, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 7 6 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩,⟨(up h 123 [127, 115, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(up h 116 [115, 114, 52] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(prev h 26 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb355f2bc)) (.fork (leaf 0x1762b45588b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeadce252)) (.fork (leaf 0x1e639c718c3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd2d9e33a)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x107607262)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc3d802fe)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef25c)) (.fork (leaf 0x1e23bc758e7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xdfdb836e)) (.fork (leaf 0x378680cf1943184704e) (leaf 0x14685c))) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x11462126a)) (leaf 0xa213c2684b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 113 [115, 121, 97] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩,⟨(up h 119 [120, 117, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x247601781cf0775246e0eb81fa8fab09dc13a83cc91e70edc1dd88f302ce239406b80890fb61f5440e4919877208ec146829e91bf1dd43bb88df072e0ef248bc3b9056e0a141514915855e0a7a489c31d0632207a488c2e506860da2487c18b01e923461c188d0921b0cec19c881a92170b941784909914a0bca483c0db077524162d185b6920701a41d947fd8ffa201c40d490186a610a41ab48ff843e086241ac765106a1d9a47ec21f103523ee37281050dcd23e602481df076523de36086d090671c4c419871491e31e0447848f5827605e2479c3bb02ce036a41bc8370f1523c641b878891df0cac09683ba902b05fc1fa81769027204c40a82ee901b0ed4157880c91db02d4476480d84822032476c2cf077d20361da825b101a0962475c125077523a60c3817c91cf09b413448e5876e059c45548e38e8205643a148e1876a0974131825a91bf1dd40c6877691bb0bc421582ee906f1e1441b878691a30de416f88d091b70de416f824106d52366147828d1035229e453838c91af0a2c144881a91ab0abc0f681fa91a709041b748d1866e0dc2467c36b04820ee2466c23906e5232e132841b04cd2326193810e918f0eec17d842b05f1231616f836a91870eec46183fd01b5230e06f83ba91830a141e048bf906e064a45ec129077522ee03c8223077d22d61da82af048222d245cc2dd116f0b1417848b5876a06f41bc82588faf0efc0a581510fae055440e48b3845a206a458c3b704560992457c825043a08f410c48ad8206040440e48ab811a0eda454c2fd08520bfa453c33f0682206a452c3070606207a451c38305f1228608e810e913f01ac036881c913b1e9c3db486190c2190244dc8610c7d2266430863c912f218431d489590c218e2420c8410ad5224e4208568912321042b3488f90821592446c8410ac52116422855c911721142ad4889908a1562443c8450aad22164228554909321242a04883909214fa440c8490a7921fe424853a90fb212429c487b90be14c243cc84b09b521de42584d890eb212c26b487390961352438c8550971214642884a890df214425348299052126a423c829093121662458859108e11f2436c85908f121ae1db826b082a09a2434c0bd01ad219e03283b290cb194c32a886385aa02fc1dd48618c6a209c31b47f781120eda421c3b30776009406f87cf00c920f61c28383076e00ac1dd483f86860d1440d484d896212cc0ec80430779212629a88250a6d21162a882310aa521062af882d0ac1213e0f983b890bb148428f83ef09e91fd6284805f0a15217e42f851b0a12142c429885f10ae212c28d87f50996136c276885f1096215428d87f50a3a140428184f509d2136442e84c890a7137c1f684e08feb142c28484c107ca130a42fc85f0fea212c26e8857099e214c25f8851095e213c42088451092213441f883d0f6a1ecc21f483d907a113241fc83f08b521364268464909321242394845908a120a420c8410925213e42784a08feb212c42b885510a220a427884f309be138426d84cb099a130426184bb0952126c3fa8847108611ec23e847708d61fdc23447f58916121424380610fe9217e425885710aa141428384f510b613b426d84cd10bb12e425883e30965216e27a84df07d2138242cc85908ce20842344859908611aa3fac2010765212e268882b09a5215e42a88530979215642a88571096211c421848d091e121c23d847d08ee11ac3fa846890af20a424e485590a212aa429c8531052213c24f485390a212b2414c4951052125a428c4a310461292427c84110961242420c84510821202422c849108a11c2424c84d1092118a426c84d109e1ecc3d8843c909f20f4225484d907e1162425c841108e11fa420c845108211ba422c849108a1182424c84910961ec43d7843a909720f42244849907e115a423c841108611b2420c8451082117a422c845108e1ebc3d68438908f20f42234845907e1152421c84108ba210c42287ab0f5210d2422c83d0885210e41f84509083210442187ad0f5610da421c83d08892106229883f875e113a41ec3ab088120ee0048413001520e60048411001520de004840f001520d6004840d001520ce0048409001520c600483f7001520be00283dd000d20b600283db000d20ae00283d9000d20a600283d7000d209e00083d50005209600083d30005208e00083d10005208600083cf0005207e1d883ad079120761d783ab078d206e1d683b1078920661d583af0785205e1d2800a902b0b6c003481385b2001a408c2d7000d203e1618002901b08d4003480b8466001a404c2170005201e10a8002900b079c003480383ca001a400c1e3000d1ffe0f080068ffb075400147fb83a6001a3fcc1d1000d1fde0d880028feb06bc00147f3800e06b400247f1800e06ac00247ef800e06a400247ed800e069c00247eb8006069400047e98006068c00047e78006068400047e58006067c00047e38006067400047e18006066c00047df82da00223eec13300111f6e06080048fb302ac00447d7810600123eac08100091f4e02580048fa300d400247cf806600123e6c02100011f2e002801f000d1f26002801d000d1f1e002801b000d1f160028019000d1f0e0028017000d1f060028015000d1efe000801300051ef6000801100051eee000800f00051ee6000800d0005) (ReplayFast.packedGroup 6 0x20d641a88de927724ec46f49db8e7a1d2a4ecc73f0e91275e39e874893ab1c9439949d38e4a1cc24e8c6fb10dd273e37086f2939b1b8c37849cb8dc21bc24e4c6c10da5271e35086b4938b1a8c35a49c38d461ada43fc87f0d19218630288609383181c43048838bc217d24abc9570b5d21d6287888c9103220443a84e69103138c27d489d8f1e2272445c78d1139224e3c7879290531e343c949bf937e16624abc9bf12ae166a447c88f0b0526fe4df88291126222c44088830a9926fe4478586937b223c2c2489d8f22227241bc783106d237e3b988de92d31dc44b448358ea620d249dc7511069211e3a7884690df1c1c437484d8e0a2132419c703106624ec386483390661c5a43dc69310cb21c433f487f8ca221fa443c64f110d2226326888892ab19244484871912a21c44aa864710ca195a4aac9550cc921c6438867290c3185c430489b8c2a226a44cc613113120c63078896912b26ec44a88310c1a21ec30e4831906218aa4ddc5f91373179c4dbc5d3136b170c4acc5b510db168443ec58f110b25442be488d8a4a25324a8c93112a2223444285470a4621f24a8c9510ae124c6286883989c613da439c47710e5254e23a8872913b22744a988390f39254e4a987a4913b227449888390f3524c64a987a2906b20d43b189310eb520d641a876a908f211c3b089310eb1211e41a876890df21bc49d871090df20cc38d484d909a24ec387484d90661c6243fc87f109a219432f484d92aa19b243fc8710cf5221e443887f10ca197243fc9550cd5221e43886789113222444388650cb5221e4aa8668911321c433b489191222224432865891132554333489190e219d2430c861112221ec3124891906218ca44dc89b112221ec3114891906218c244cc899112221ec3104891906218ba44bc897112221ec30f4891906218b2447c88f112222042a58888911f25442ba494d929a223c443887f0a9125364a8857290e721cc4a6884d10de211c436895891df23bc09883b2917b0ba416f88bd021926ce4118039006d23161bc88c491ff209447f491b83de246a467c199119d26c615083b8935f20ac02649ad82fe0f024d5c0f5077926a615183b8934f0a7c1dc49a5904e02b2454c8a90775268e18083ba93432094039499f81ee0ef24cec0f90779266e4108022933305341df4997829e0efa4cac08b076d264e4128218932303641dd498f84b20ed24c6c0e10775262e06b83ba93130e3c1e0483b90760ea24c3c2a5077126161a383be9307018c1d9498182f20f024bfc209076525f610183b290a70a9c1dc485185420ee24adc29d0771259e0e083b4910322044b3852910ba147c290852b041e142c28784f912b6137c42784e092cf259c428850b0a12214c428850912ce25f44ad84fb09c621cc4a6884d10de211c4ac886d08ea0f7c23b485389ea13e4429895a92fb137c02984e092271b9448986e692f70ee414f8421054524661dc82af123125e61e0839d050a24fa4bbc05b00b220624bac59d04e2167a4b9c067076525c61dd80d701b602dc4b7c7cf103925b61c2896b86de10b41b3495992b21222428c8510a25237e46f877a92d3237c3bc496790a21452426c84d096925364a684c492cb0dfc1b749638eba0e1c3af49618d4a039c3534949904625224afc5e3052e17924aec6e5062e1b9a43dc61b10ee18623fac6a506121a9a42dc10d07ce0452425c91d039a0eca42bc1110802043242ac2e703720bc242fc23d048a206a43bc3b910ee02a415d83b690ef0afc1d94815902a0f0248fc3b7045e247a43cc0dd0775212612882531035211641081b29083093c124881a917722ec1da48598d4a03cc353495792ae216442088451106153c424887910ee217c42a8857109614c428f853309be216c3fa84e10a4207e425947f5897213343fa84e109be148428f84c1098601740ff83b28feb136c26484d909de14043fa851690ef21dc274887b10ba13f243cc87b10ba21e4280851910be14ca42cc9510af1255e2bd8588905325442bb4883910620a4428851912ae21e428148298a5e214428985090a1614b429083f10a3d21464ab84ff09fa216c4adc87509c9255e43a887709d521d643a895712b62144414895910b1256e42684b692af2534263495992b2255c1d98485039a121a4acc3bb12b2255c1d98487039612124acc3b7090e00c42424957890a247424348318c4e20c431449558cc220bc33148718cde21c433780cf0ce121c61dd82e30ce124ee49d83b30e1604c4384493b8e1223bc38549318eaa0dec3ab48df91be1ddc498877491bf0efc46f877712761dd246fc8df078120e63cb88390f31254e3cf883b0f4121e643b84ef10f2253442b84ca90ef21dc4a9884d10e1254e4a684c892a315b41dc82550add253e2f180a70bc9253626088f90985252e28f85210426084440f4949807600da4a3c1e903d6206a4a2c37506d9250e1d981db040a201414a4941877e0d2c213834c927f0f041c6842f071d24f61b4842306e124ee0c2893992620efa49bc17d078124d612d83b49267090c1dc4931872a06241e047ff8766081c3ff892f841a207a496c2eb05da206a48ec91d005a0eda495c15502ae2072494c147028a2062493c30b061a207a3ffc3b3040e1ffc101492586920efa491c74106be1d0a490c37505ca0da248fc265076d)) (q (ReplayFast.packedGroup 6 0xda2552c68f149a1a42551c77d07461dfa550c3c1066e2622501c84f03da280c0864a9f814a028440e4a9d8b6216cc54dc287077123d61e0819911e92a065408a3e953302e440c485190ee214254bc12707652a56521873892db09344b64a93910a25664ac8a089523044c2028110951f04a40288112951b0c9c08a4a8b95120ecc2848a3112a122364468a8989be213c2704a8794ca1a72542c2e505ce206a541c13b147d2a0614383b8911b22344408a310a1529fe12889928faf0efc40e80b30fad226653085ed0bfd2986530889894132984504489b94c2226a4e0ca6113812186530886090e72984439487194c221c243dca6110f526ce04c8047136529f61df807702ae265a509c95d0da9291e2f88a4712be284a53dc59d04f2167a53cc34f08620d4250fc6a50d4e216450f4a77905e207a493c6a5124e1a9a4dfc3bb02d200ac4c54a618c16298430448ed91da26fc53a8594937f26fc2d54a758b3a167c2c683f30b15298e5318383077524960f889ee930b2614218892494e70ad41dc4a7183da0eca537c24d149529b60fa81f7103524761dd802b0252262a41cc371083e0d9a534c3b7039229a24f4c2b703da27a2520ca410dd21bac4ae86d51071212e425891d076529ae16389f694d30edc160891e9113178c05085e4947f0f040c189809107220c2e885dc900707f440181fa90df21bc51f489991322222476c9bf0b5928fe51f88ec94cf28fc3974887910e1a2a532c8870d11298e1c2816b076d298615883b49347268c1dd48cd870a0cdc4664a258192289252fc1250186044a51cc08514711f8e3f587e293e727cc1dc489192a6224252ec379144d213637c884c93a704f409f8818908b06d442247e38fce1f8c13e88ae92070b2c4fb4973876625cc1f08902945328a44e9484b9096072c1db4a5b865a0e0c4f248338dd2290652086f7106529662ce80950b3d295e141828110352956290851f00de28c41d94a53856e0eca528c851084a269a527c7f50775293635284070d4d292e1dc895b082e261a524c0cf05c60eea523c5f30ba2176243cc3bb10f20fec4834a45929a283c40f4a43947e1cb2472c3f913391f461dc8805122927563f287e113aa0ee2479c3b711e60eec1db802702ce241c3e888e493ab0aac40289a690cb0a141ce839091e700ac479483181e20f2a4dec37906e51f4e43387d3130527461dd87f50d59278e1938114925f082c49748f58782060447a484b8062212c1dd48a787820e7445349ad878226b44f18928935b0f040c389ac93ff28b42028a3292c7258c4ff4a2994522742419ca291065254e4a989bc94132824418488994122222443ca09110d21fe504887e911f254c44749bf92a626fa439c953141221cc432487190e6254c504887090db254c439886c936b254c43989b490f721cc4a98a0910f61aea4dbc87312a626dc2fd495192a621cc4a8488d92a621cc446488192a621cc440493b92c624ea41ac9631069211e4b1884691db23b44ea49d391da274a426ca29109921be51486fd10dd29064768720947f23b43914a3d83de07c440d499983de07c441f492b877e207449580b3133128ee40f89e705a20d5251cc16500fe1fda51bc5e3014a179251ac10702120f2a519c11b022128c6290820f0a3d21f6439895312a2241443e89750b1928be33e8684945b046c0894a2b8d5a1abc4b0867d110922ce41b896911e222ca42ec2b7050621724abc37506e120464a9857b1022255a476c71d067a1c7a4a9c54311761512439c873037e254a504ca0911da0ef2514c701064e1bfa459c7951139204644789be90ab06e442a881105e5250e1d981db12860a440e288b2915f206c486822d115d1ffe1d9881f03861ffa4bfc3b30416076c4bf48cd86f22332512c0b11449289e179881105e1289605d89a49197232c1db4a2381962886092885a943f03b440e4a1d8b3a024c2cf494d8bc60a642f2485d83ba0a42440c88110ba253250dc6850d3128662ce82730b3d285e3958736942b0de41da4a138b821722508c85f140d283e2f1829b0bc9202e14a880b052128361bc836894170334064881891db190c47686449413190c1668644940f086c4c94a058dba1bb2501c1290765280639c874493ff24ec423883712d220a4478888a93fb0444201810e93f70de41b549f9830e26024fbc1bd06fa0bc249cc18f127127d602a8057103127ce4ad841d135127c604c809713b927be0db884493db092c123881a93d7049c0288116900b08fc11d881a90032004402897e91ff08ec47f49a3903e229416889a293d3090415449e786b60d7440f49e584820ddc1b949e38782061c04c893693c30f040c180971301277e09083230779277606880d31031237e36386da90731b1c36b49318d521aea438c8710d292216340869492ab1a0434d4831906225524acc5e90bf526ee2f4860090db21b42ea48978b8a175244ac5c50bb521f643e85b6912315fc2cb49b98afe164243dc86510f61aaa432c87110ca1a5a438c8711372224444a864a90e321c434149b99372225c4dd8610937326dc4dc85fc936f26d44db85ea936b21b44da85d690db21b44ac85c690db21f443685b890fb254443e85a492a32544442859292a322344a8858090eb0e9c1b14881910221d24a6c8810a1e25344988526911b220444688390a21) (q (ReplayFast.packedGroup 6 0xeea4d0c14313412c1658283ba91d323a41e04afd95fa0f02528ca510771239601f88e48f8b1f143e089748f8f1f2c3e3897495670e0c55949ab93560ef248cc3b91232090446c8b0c93630e641cd83cc91c30f0440c89f8924b0ed41dc82af037a0de4420828d11b228f449288e1136120361da8379037a20324d5c0af1355251e40d8a85128e06dc513892f03f92c761dd80cb16392c7e1428b0c959f2b3c1dc4b1d82ce247258dc3b3025200ac3e94a11844a2842492c2e71092249243ac87506c12b8657083b8933f267c1b54b19909e044a4c4c03f02062672547c11b151d26461dd8169005626444df4aad86662ab2506c241141924e649c81871311253643b83b9050a292a49ec375127921b6436894d12b12c5e51b897493230ffc4c8499f88660da2472c3bd11ca267a523c5c90bbe291a58ac271011e0eda589c84f0219265e1dd80bd024a26fc0238a0a92e70ecc0358972943b0c8448d49758b3a167c1da8975076e28744cb485590aa207a42cc9f50236043a404c28515e1203e04989349407032c50149f3953627ca433c0cb10cd25e60de893490cf219c1e0833712f1201619081bd100a0b14407480583de0abc4028a3d1012263a407c80f05e12aae55580e9129d219e0cc8241055e2ac45284af1876600ac57888668fb7241c3ed898a94bf04744fa8a5e931b038c4c64941877e0ddc196894090632a6c4d3494f8bc617944a78a9f013a03bc4184a4593ea043a4a0c3bf04420d744a0498d816e2632449cad51126291442c8a9f12b12c4640c884492070c844814b0f864206f446e4b0d855e28f44d34997811e207247fcaf11305264e4c988ff1176265a585c0a3013e2072584ca0910352c1e047807d13292686042809700fe2682503c227140d2c1601380e510f122ce09488b2960706f41bc8a8505e12ace16f8375065a2aca580c3c1065e25e257fc2e712d721244b549e7865a279a51dcaaf0765222e0dd820d03f92b860f68ae092ff0ecc15b897e95430f04142839d1541247e3588ab4958b13d41d98509158a28c44afc95912be26da436c9b710da257c4ac48a985960bc24d2c0c91349268e08e8aae93d7031c4f5482b943e20ac493489d87761a444b08ae8928b2a144a249ff824e27fa41bc837113925f60ee897c914b0eec45289a3038622a24a6c94d12952bae575892693db27b41db48938d220eec34388930d3219f44b08ad493db27b440d81c7056a247a414c8291115279e4f38a3a95fb27e420588e89303102c4c04afb910226e257cc6b115712bde33e88929483237c52049c98dbe1bb2449c95515aa2aec3fa8691110926de2e085d1136d2aae2f185e5129e2aaa43fc125021927a615789e893df0b840f589ee9383270443f486190c221fa41bc837112520a641b8828956b2ad44e44af5956a1b3a55ccab50d9923b64768ab8956f16a455b4add95ba0ee256fcadf07712ac64278ab095472a8c1d94ad795ae0f02570cae107712af61c18abc9367013c4d94a258272289251cca39076d28261408331045a23fa422c18313011fe651e87f9108926de4db8a0895a32b443a049bb8bda26ea579c18313a62602482c90511292aee3578aba95e321dc4c34aef8232044a576c52100e2147a4b5c90d12d523ae16f8a4911d52bae4168a1e90e3252c43849d186b60b441ac4a3b8fe61fb43f88a3a94cf299c39c4857909e07b454b8856949b2aec52689d095d31a6456a495b92b60144529495b909e256a573c2e714ad2b961e08191102920fe41f884112d52b8e4bb887a9137180c44d48eb91d60432570c27b055a26a256fca57056e292a56ec2b514ae292a56dc12702252b662d38ab695af061c0bd4ad58d5a2aea49fc3c1073a235c49f4819812e026440c4ad38132282a560c2df15812b465618742959f0a145254acd920a172a498c905112d29a60928127077629a41d94aa995520f02549ca9312612b2e343869895931ab455d86c8948b1a9407686a6945728ac55d482f953e20bc5224ac7953629be1dc82b514dd20d6521876f106929862ff8a60958b13d41d98509146221b241ac7390e8a211c41a49a5817226924abc32d12ad2a8e02c8047130528064eb8a4314022a8a561c15b02ba2072560c32d0706255a55fc3c113a628fa4f2c33313c925ce0228972957b0cdc4dec2411379258e17388d890e321c4439893110fb258433e4a89910a24c2480c84b13351ffe1dc824104fe269a4d0c075134127ae08e89ea937b0b7c4de485f83ae217a4f4c28513d1279e20c89e6956307b45584a2b8d220eec3438699145520ee194883a93cf1fb43f889e692ff25fc3ff4a9f8bc62a7c2f248459092211440d49e793ce0d6448082d111e308a440f49f993f20f024f7c1c513dd25a64b488f0953b2a74544887c95472a8c4b149318d7224c24e4c6b9139123de35c88f690e32a2454e887090db2a2454e886c936b2a2454e89b4936f2a2454e89b692a32a244a8488195122202482ca9d1209204654e88110b7e173a41bcaa3106d23c655188f095771ae435e4ab9953a16f255bca9d0b752ad635c86be956721241b94ab1876604a40864aaf821e0fac08a48b392ee043243dc127021921ce54e86b9151221cc4988aa510f520d6551883511652ab61bb824106d12aae04e83ca937726ec5304aa9866e25e2553c3750666) (ReplayFast.packedGroup 6 0x275c42688349397272c5028a29140120a63a28829108e2242521c9db1486238c39a47d58e561f52521ca4313b11f56521873a91071b7c37749cf8dba273a408c811110525a63b6896892771dbc49d48918ede25a24bdc97b07711ef63de83b8966b2cd41dc4a9d953a2234448497992f20ed2570cae115a1244e37286e712260c6c3ea47f58cfa1fd2570c7c115112bbe0618aee91cb034447247f58d0a1fd2519c051146529ae193811905ba29aa4eac9d5076a2b843f18abd07751f8e4ea87e314061ffa570c3b5119a27564ea8ae10765275613d83b513aa049c3f183c103322adc42781ef162621fc5248a7507752ade48a83b494eb09041bc8a7494ef286453d8a768fc70ed43f1827b04822ada552c3351241270e4e18aa515e9252602c89488f8729244cf47c9856e25f2516c12514592276343869911391f2e3e587c9143d1fce3f887f3124d1f063e087c3143d29de53b897492ab19f457b895515e92806426876f14012aee55d86c894eb0e0c4868372920b28644a548878d0a221a566cacd12092ade1bc8b0d05ca267a569ca55143d1f5e57c8ad981962b6257ccb13134d269609e89a4910f221c57c4b0192ee24ca4c8c3bb017a04ac4c84895912a0f023e8c32f0fa22c024aec95d0daa1b6253eca7d0fad27861e0810d13c22b4c4224b258782206457e487f833221fa484c803121125260238948949f1a1c4aa49a3818e268a50fca1f149d2ae648f8aa515692be657c8ab9154b2a9434c47bd8fce1fa41478b0c8f7f0eec3df87bd14162c9256cca49141922364468ad9156e29d44dc48d38332234a466c8d107722af41dd812502c6101446683b7159e21dc54b810b056e23cc1d94a9787720abc1208a9714a123ce58d88f2959f0ee41208ace919b0ee412088cd05ca0b9c46c8a4b056a0ee2468c8d104820ee24afc90512be2982497c12501862bba49fc08f132923461bc833706d20b9c48888d107722364427891491a323441dd8125127e0de419b836914920dbc49783b710ca20f41bc833706d20b9c4888918907b0ecc48e883d129a03fc4c14919877207b448c493f927e0de419b836905ce2924488896506de24bc46888d707722a44427891495230e7446b83bd0776049419b83b706f221945778113064e0abc0de89e90766202448e883d129a2a445868a5110c621e43e987e7140e28241168a4d16561f3c4538313077e2a845618813102e21d418a493f86f20cdc1b482e712220ee419b893f10722462432ca6302ce0dba3e8c3930fa2219256bc3c103222b5a4bdc97b14a626a24afc5d11261225640c8a829103220456c8ab714ea2bea55cc6b315712bd63598af4956b1acc55a49c38d622bd2443c8870d3d299653289c294c317bc53048ed91da1732408c8ed10212a7654e8894912f2a7444b4891953a172a446c88d1121254e44689529103220444848ad915a0ef24eac9d507712cd61268b3495072a0c1e04a118fd628423ffc7ff077127ae0cc89ea93ab07c44ea4ae1856e2b82513ca270b8220442e6888291630edc12383b7057222c24dac9b512bd1f461da830f06220e2c1dc88390fa129761da8803101a297440f47ff85561ffa59ac2b5159d2cc659883ba910b2a1450648a1818e2282547ca4905be2a3c1dd4839949a07b41d94a4d873a213c5268839110a07b40f781f1082e28f459a822d066e0a1453f88bb104a21241dd812b005620244a688ff16362a8c47c899714160a4c43d8adb02ea05cc0b8816f0fba210c45783b490870ed450483bf1086298c4c5890712e2218c07e87cf01422cac561809b132622fc3ec87df165d210e1b7834f06ae0dec431899310862b0a59acb35076d221652683370fd21fac5428a0d076920e6526833707060b7c41c83b49467049c5194a4d8332213c5268abd0769293643f83ba93db0edc1c489ec900706f4401489d913a293456a4abb95aa2aec552888493570ef44d58818921f0ef401d890e966b0a1412682b51495256e1d9812712b625ca4e3c6910776270c4e3887d14c926ae08f89aa90d30eec092886891cb049c0864b25877604a4592490b86ea0b1c48549fd864e27f2456c8ad11ca2072599c1bd055e240c50e8a84938b046c52249c393862714552869c966300ac0b3898a937322344dc4b2f832a065c1e54b2d8b2a2b624bec3b314da25f440d4985930a0efa595c35308660d4252ec1bd14b92ca61dc82b713512ba62ee85f092f30de44bc4aed95da20ba3fac3bb0d1e1fd45744aa790922a1455349419282207a593c0cb13c5234e1bb88d2914b0eec16f88a4964b0eec05d89be931f263c1da49ab877a01040c389aa90770e7c15e8381107523560de88d4916f0c8445b49ef84a627ba4d2c0b11349278e09289e2931f06f44c74b23824a0452590ca63070621e248ac3b904822452479c8f3077524be11c8337070a0dba4e8c38313a124ce0938aee94e3213c086812714e121fe065887e95230eec09580bd137d24de43383b493030f044c0893691630edc0e4838911612b961e0814103322b9254bc84f03da2a5c54847f783da2a5c58c4a9d953a0ed24bdc97b134e26a41db887700561fdc49983b4908b21141e04a2791da15ec44749938476264a508c7e71421224e44983ba900b20141da4b1196220f02586cb0d07712bce57983c0931326241de498d931a)))) (q (q (ReplayFast.packedGroup 6 0x1f343938abf0292243a46fc8df106523a652a83b9076a22d410f8b33077a269c4fc87fb064e23a41d1880d065a05845468aaf11de2c9c1dd89d112fd1fee1dc8a55076a22d412082af12f206f448581fd03f61fec52e82e70ffa245245bc3b5037a0df445b832103f6217c19082cb076a0df40de81fb131e075c10f8b02906721344e6886f13ae20ca4d3c3b514aa269c0cc8aac934f0ee41da89a714aa0ed41dc88b5043e20345588abd0775269e4d38a55076a22d410f824106662a9c52a83b5076622d410f880d04820abc1be81bd164e242c3de8946954f24843de8aa6934f2af41dd4ab184820ccc157837d037a2b640948ab1151a269c3de880303fa242c46c8a850ff22152556c3b9155a090445a82e505ce1ef447e48bd917a27f44fb4a55876a29541e083b911020e0c4da819911b526d64da83b910ae29424afc3b903da294252ac3b911022af41da4a9d89ea2a7452a85c109ea15ec44685c9076a257c48287f114ed24162e084f50af622342e483b5153a24144af49b5910226d41c183b9076a090446249b5936a0c8444083b9076a06f4157891b05be20341bc890903e229d24dac9b5077e0ef447a8a9b11020ee41da8383122a26f40f887f4936b22041dc8abd0769220644083b903da29441da4881910226d44d08991076526864d08321076a06f41bc88b7126a0ee41da8241116a0abc0f6888b11aa0adc42982e70ff924d644083b9077626d44d083b5055e06f41bc8241126a22dc0b483b3005604a452881f1109e201452b8add15b221dc57888c30fb62c6c4b7807d162929862e084f5111a17242ec867d0776298456a88970fe61fba4d0c3bb13420f044da83bf11020ef4512813715ad26861da83b911020ef41df83bb144a26d44d0802702d206f415783790482203c4a6892513d209041bc82af0776009c1d9812912ee20243e788c301962b644888345163d2496412807f010a24444928a3d10a226524a6c24102d2009c4a68b3511552b5e1e08ad710d220624d0c9a1077207b452883b490d30eec0b48029019a21a24d0c9a107820ee43df894d04820ed23dfc3b913420f044da83bf077a062c44087bf14fa0eec1d9802b02521f4c0b483b5116a249412082af117625e4583833d15b21f6c4df881d02a624fa53ec84f14a20ed23dfc3bb076604a43df802b077e062c09a80cb14fa25dc59a8a3894fb1f4c086815f14f926861dc89a1077a22041df81370766062c4da83bb076a22d412082af06f206f44f088bb126a29440f8884f119e2c1c43b8a9b15ad2c1e1d9802b02d22c6c583892a919f0de456e826105ca233a4d0c9a107720eec1d983b50252258c506899914a1268644083b3136a0efc4d081991165278609b83bb0f7e04a4470805b13c122ce1dd87bf019622ca54ec5c10af622342e483b5153a254444c8a370b82257c44c8a0f14ed258e46683b491030ed444083b903da2942445c3b5055e07b44458a5c941b0abc1bc8ad904822834488896315f12b1633e869107762b143e287c7143229ec417882b15252b16284869107762b1454448b785ca22da530c69114c2286c449498986420c9c4c44a51855e09045284881877622041da83b3025626d401580c307720abc1208a5103e207bc58c890d120d220627a89530b8223b4285857b1102291c408867d138217241da83b3077621ec09586d50fae0f044da802b0e6a1a4439483bf0ba226940cc83b90bee1d34157889b04820de437a89c7150e267c5288a4905ce0b940f7884f15ba243452b896b11fe2bc42c68865164201144b889b90f9e1f1c4af8ad10f9526961d983b502560ee415789a5077a219c403824106f21f0c57c49a582560f044d289fb021a278406689d3103225224fdc3c100b2016c40c8af2900f0ed412082af116a0c840de8379100e246c4fd490787760de406a8865120d2c5658a899490f71f5c1e0887b03320ee41da824106f2267c17282e714920abc1dd83b3025226d40158a5114ae07bc42788ff12d6298c07f891c8f971f2c436891f12aa20d451586ca90f721ec1da49fb950a267a43dc3b9077621ec52480cb15b210cc4fd487b876621ec1dc82af0766213c02c805b048220c44e149fb848227ea4e1c7d7157e0efa577c12915dd1f5e1da83b307760ee414282af066e090446681290fad20464768810936b26d41db83b912da0cec19c8a3d049a294415783b4936b26d44e18199078124961dc89250769270e59a83b692ab142c2e0867d0d0a1a644aa89c3136e2b4c56a85210a3e20b410889268f97142c3e583b295a719f4342869915a526d64da87c107720edc1df824d15062a6c5398a4a95a72b4c57b47cb90da2a224dacb35076d2b4e56a8ad313692a262e084f515121f2c3f9882d111221c23f7c7ef15d51f063e083b88fdf1fbc4a547c1876e1f041df8a9f12da0cf451f4a9f958e0eda50fc33d069d1f0659a83b68f97170454487cb0f82287c54f8872924b08e43de82af06f225e44888925122a292c0f8825f107d21ce52a8872923f247c55c8961145d21b62e084f5137224c4436489d913a1b22465c3b7071208bc465486d90da1fb45764b0f85960df45874829876e08bc1c481c90582232a576c5c112b22bb44da47f583de243244ec89d0fe9211e3a68846906724ec4198a67105121de43b8986906b273c36c8a291106) (ReplayFast.packedGroup 6 0x27d445082dd058e277c0cc899d02c220524efc10f13be27da4cec0fb133a0ee409383b307462a940cc8a23114223bc4f788450f721eec043805701a629141bc89df14da04ec5408383117220043e488010766212c0e1899b12ce2374164897d1202207a3e4c7c912022292422c0fb133a0664450884510322a940cc8a2311de049c1d983b907462a6c4138801056e206c0ee880b1285206e1dc88ef024e0e8c54d882710020ecc5528199144627bc40d8383114a24345084845908a2c3c1df49018676284245cc2d3117224044634a6d954a066451188a1024e03ec06987bb0f7229144ef808706f2015c4ce83a311de2b944f783b914da0b7416988b912ce266c42588a294db295c536499d954a0ef408d80411339250e1c188a490030ecc15b880103ea250a536c3b3056e0efc50487c914da070c40089e691432a941dc8199018e047445089a30766043c02b884f125226ac49b8af3056e27cc1da49a38332268c55249ef877227bc3f287e1156528ce5528199146527be4f783b3077e04ec5528051104206644728b1093df27bc1dc49e793ce0efa4f5c9eb15492b2e565889c93af275c49d89cf12d220da513c9d5144d25a64b48abd1121211655e884495e72af457949ab957a26aa437cabd10dd24ee55e893a964b2af45924895957a2252572cabd15c92a0e55e8a8291c32af44704b11957a2c42540cabd150126b655e89ac902b2af440a4845908a0f02579c3b50782066445080c7023a043c02b8af3077e0eec1dc82df14b52af61da8abd11a125f61d982b7103625f442e81c311e120061d981db10020a5255ecaa5157a06645114abd87720eec55e83b4938b1ee43dd80d3138922865528055114126ae1e083bd135627e250aca15133d28b651683ba94b30ecc2cf859d012229643e387c512ea227c4b9812f146926761de8187133928d601e83b312e628d40228123135e2c2c1e54acd9492296a596c88f165a17042858afb159a26ec2e8893095572aac075894e91db23b45238ae9162e2cb24eac9d50771211609d884495972b2c527887d159124064b3890091cf0edc15988e6939327244ae8882954b2b045528857078227941dd80c5122e04ac3de8b3502ce2c14598898d01720e741dc8a51050a295419787d1127222b41da82af125e2c04427807b12f52cd642b83c1166a0eda3dec3bd0772215c554491787720ed442b83c107660abc0f6891693cb0ee44ea83b510ae0f0452a8a0907720e0c12089e50f7a24b2528c9d50771215e56083b9076a2a940cc885714a1279e1c189e712812b065608aa514ce030c1dd83831492255c52a4ac195821f545528933109e29441da4ac187662b041e089e907711f5656083bd15520ee2560caa515821f5449e8aef109e29441da49e993d20ed249ec3b312be0ed23eac7d5158224f40158a6714aa0ee4552832d076a2c8c4698a51164203543fb4b238faa24f45528ac1077a0ee41da8a6714aa2824157824100560cb459181bd143a25123eac3b312be0ed2560c3bb14ce2b0452a494581aa2c844a2493d876e299c52a832d127921be426886e94cf27541dc486f90de299c3ea83be949f293c55d47d58e521f524e6c9cd14262ad23eac7d5148624ec4238836913b1a3c44e48479122273c42388e30e6a285a591c0c31645299e53389db127620dc4488923139d211e3a38846939f1d14423493b8e9a24ea55acab5139d273655a89cc94a329441dc4aa5954a27541dc4aa5954a2b1c5374aa594de29541dc8a9b154a29ac1dd8a6f119a0f0404c809714160edc58e8a6b077623341e08199164e0ee41d98adf11152c760cc83bb163a02e457148cd8772233452a8a6f15362a92466ca6b07760ee45378a9b119a0ed2535ca5514d62c3c1da4a6b94aa0ef453783b9158229ac1e089f1033229c44064a6b87722af41da4aa5876a22d41208aa51619203616f837514de2a6c1da880d116a0abc5358b29147529ae19381bd055e29ac51e890894df29bc4ea83b894df29bc52a88b715820eea45bc8b714aa0ee41da88b5156122de45b83b907660f041428a02916b0ed410f88b4940707b448a83b494df0ed41dc88b7078229bc1dd8285119b2334501891495630ee445b83c1101a23345584a6f877222dc55e83c0916f0ee44ea88b6927b0ee4126893d14de248457347c98f920eca56fc2e505ce0d9456f48b7876a22dc1dc88b514aa087c0cc824106fa0cb44cf8921150a0a0c58648b7916e213c52a83b516660ef4475890296672ccc4d38187130122de59989a7076a29541dc82af116e2bf41de4b33934e0ed40de8a55077222d410f8b33077a27e44a981ed109e28f41d982c7121622f446483bb02c22b024a9c9a7077229541da88b5043e2ccc1de89f9030e1b1437a89230e6a19f427a89530b822044476857b111a291c4e087fb064e17dc44d8a6511ee23a43a68ac1077627f45458a5507720ed43fd88e915820eec193832d15b22aba545c50915162a7444388fb14aa2b04348867d0af613d45458509153a1a1434c89530b8223b44468a4711360ed445a821f16661b1444383b3063e0c9437a8241055e25e4406832d1076244c1d98a310a122954560874d0cfa13d44a985c1102223b44468a471382226c53288f712461cd44c485d114c225b444b86c90b1a272456288de91f71b5447d89e31396)) (q (ReplayFast.packedGroup 4 0x8dc41488cb11ce21ac1d9826f13d60b2c1be82df064222a417a8257060a0bdc4c28a79074226c2519c3b9109228cc1d98199154a27144d683a313de0edc1c483b9116208bc42e89ed104e0b4c4708b25143d2a3e5548a8e90930ed442483390fd21fac442484990920ed412087e70fc2295c586484990922a144cf837907692a165428ac1116a0efa560c2df07762b0456e83b7123a15ec44783b50052015c3dd896d0bee28840ca819715fe298c54288250d221bd41738a49109227542e08a270b1a2a3c092886914be28b443c87db0e6a19f43618aab10c21744504895f0769282652b8a0911da142c4ad8a590e52226c57d8931165a271c543888712b2286c56589cd139228a4426886f152a290457089d6923b0ed44af896d15fe298c542882505be292456e83b715820ecc1dd891d13662a624b6caa9151d288616f83bb149228845604add95ba0e144b6833907722bfc4208a1492db25b41dc4add877209343f487e115b92a3e1da83bd077209041bc8ac1133e2a3c4af83b2945b2b0452482df145927be1da8aa5077206644f7885b01a2034c44a8acd077d27be4f783b90332267440a814702760efc4fa88a113ba208c58448a18332267440a813b077e051455281471142216458783bc93eb06644ce881502760efc0a28aa5028e) (q (ReplayFast.packedGroup 2 0x21261dc8849154a23041d9805113fd23061dc88c103da2452424c849151d2aa64248aa891832304424c3b9109228cc1db8a2313de0eea511c19914462a92519ca33076a2a940cc83bb071227bc1dc823715ca29a454189f110b528ce552819914452b961df83bb15ca27bc1db822f07720ad41c48a33077a) (ReplayFast.packedGroup 0 0x76a0ee44248aa90779)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088004002000008000002000000000000000088400000460100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088004002000008000002000000000000000088400000460100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004002000008000002000000000000000088400000460100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 54, 58, 82, 87, 91, 157, 183, 205, 218, 231, 235, 250] 0x400088004002000008000002000000000000000088400000460100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
