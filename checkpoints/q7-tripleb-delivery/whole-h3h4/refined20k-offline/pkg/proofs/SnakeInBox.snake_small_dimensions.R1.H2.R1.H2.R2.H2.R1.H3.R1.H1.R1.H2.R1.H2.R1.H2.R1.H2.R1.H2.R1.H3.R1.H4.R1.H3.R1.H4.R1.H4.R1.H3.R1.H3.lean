import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe6dc6250)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11862926c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1025fd260)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x136e6627e)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10de14266)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x141e7c4f6)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc78881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xed5d3254)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb5563234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x139842)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1328b4)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd4da2246)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfc5f13e0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11f88e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12fe5827a)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2dc578a7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1358ba)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x10d197) (leaf 0x1448d8)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(bitC h 10 1 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe95cb252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x140850)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a1) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12be50278)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xb956b236)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e264)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13625449883) (leaf 0x13e675282)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x120890)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x133e6027c)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x17e2ec5b8b3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe7dc8250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c728e3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1035ff260)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x134838)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb2362)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x142e7e4fa)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4781f) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeedd63aa)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11b806)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12263d272)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5582b) (leaf 0x154878))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c264)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1418d2)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f8ae)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13e84c)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11462126a)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeb5cf252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb355f2bc)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x152874))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d4d8)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef25c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc3d802fe)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12de54278)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11161b434)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdfdb836e)) (leaf 0x19a31461845)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x14227c4e891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c828)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125e44274)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x140e7a284)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1005f93f0)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcb58f240)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x134e6227c)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394668c5)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x116e2626c)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x1288a0)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe75c7250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13783e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x102dfe260)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13766727e)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x7506a)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf5de4258)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10e615266)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdc5b1360)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14267d4f8)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2844f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d5254)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb6565234)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b264)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13be704de)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x148689288)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xea5cd252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb255d2b8)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x139e6c280)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11620c05803)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f23c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12ce52278)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683504)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf1ddc256)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xba56d236)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x125643274)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133836)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd95ab248)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x13f677282)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xca58d240)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13466127c)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13683c)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14be9028a)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x129822)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738e3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x103e00260)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x122894)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x20220438841) (leaf 0x13c848)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xdd5b3364)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x144681286)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023e470881)) (.fork (leaf 0x1be27c4d897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12b8a6)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xb8569236)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12363f272)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x124898)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13365f27c)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x114e2226a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14968b514)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a8a4)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb4561234)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x11f637270)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123896)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc4d82302)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13d8ca)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c5d89b)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x111e1c436)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5602c)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf3de0258)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126e46274)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x14167b4f4)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1308b0)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x121812)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13f84e)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe65c5250)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe6dc638a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x136e664ca)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x72064)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf55e3258)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x128649276)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14426)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14267d284)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x108e0a264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13be70280)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13065927a)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c578a7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11361f26a)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x147e88288)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xe9dcc252)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12e82c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12c651278)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x145683286)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x20238460881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb9d6c236)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x124e42274)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10ae0e41a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x16625449883) (leaf 0x13ee76282)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x133e604be)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x115623444)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x1458da)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xea1941a825)) (.fork (leaf 0x1722a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x122814)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x12a64d276)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c45782f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1348b8)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdd5b324a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1438d6)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12b826)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xb7d68236)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c416)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x124818)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13d673282)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x132e5e27c)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x114621440)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x14968b288)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a824)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ee36270)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x123816)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc4581300)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13d84a)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x111e1c268)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xe05b924c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c8a8)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12589a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14167b284)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130830)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x134e624c2)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe5dc4250)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x14c691520)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe75c738c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1378be)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xda19416825)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xced96242)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d8aa)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12964b276)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45788f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10e615428)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb224a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x142e7e284)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f478881)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb6d66234)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x121e3c272)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b414)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x141852)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12f82e)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13165b27a)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x148689510)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xeadce252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd259d338)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d280)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfadee25c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc357f2fc)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12d653278)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11161b268)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x85)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf25dd256)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbbd702de)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643484)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1428d4)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcad8e240)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1346614c0)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1368bc)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x14be9051e)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1298a2)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x103e003fe)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11e80c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13c8c8)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x144e82286)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c470881)) (.fork (leaf 0x13e25c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf05d9256)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13a844)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x13de744e6)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x120810)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13365f4bc)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x149e8c288)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xecdd2254)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd45a1246)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x16224447889) (leaf 0x13b66f280)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11f80e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12f65727a)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13583a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144858)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5702e)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf45e1258)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13b846)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x141e7c284)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x101dfc260)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121892)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13666527e)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c678c7)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe65c5388)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249249dc93b195d253649d8cac92971fbc3f4885292930c7c18b4641862e225c18645e78b2e0fdc20d41a18342179a31cc6410c7218aa2ddc80f0fde16ec40f45e78bce210a1d4c83d09720ea425b4943928620f24a3c3b1075612d21d1c3a3107925161f983ba92870ed41d784b492830c94087831291470c9418942238442228c111493f98aa0b5462b432f99320cbc64d493d821e0c62481c6291206189a49dcca90bc632aa1d1c3a3074a12d249cc8d90f7924c63428930926f160447a8586926b196c3c3862a9267148428f848c916722cc12f49238dce248a1cec39d096d24c6341848c925f0e6c1d58490925b196432d885292570ae445182ba92531934481864a924f165c48c4925907a12d431583b11189248e37a81d504c9248646f8461091a247e30685d70c5124761f7848c88db1a1c24640c1818211b442143118622211a48dc60d0baa18a248cc6e70806106248bc26b10a106ee42182b5057a015c168848e836f06ec0db491589ea13ec0fa4913849209142474911900e1f543c88818921f193c47f865291b31c7438f848c918b197432b849091870e0c32e862c91830a4c18c46b185460ce418641f58d6223020f9c1f303ea122a460c6b5092106de0db848a917f026404d848e917307c40f7848a83cb07840ee848a83c707940f1848a916f332c66d48b18dee2cb244fc6f71655222637b8b2891031bdc5934405880a291243fc405148521ee2028a4090e7101451f486b880a28f234cc699146d218e34c8a3490c31a64519485f8d3228c242ec699145d1a7634e8a1890b71a7450b48598d3a285242bc69d1425215634e8a10909f0214504484d8fd626d2425c7eb136521263f589b090731fac4d748378d3e264a355c6ab130520d635589808dbf1b7c4ba481b8dbe25ca34dc96510361a6c4ab48319036254a415c28b011920a60f5848a904f210c2f0876f0e81209659f85f916811bde5908515164500be046802f01251a8e01c80328d43262c020898c8d3b28342648a0e8d3328ac23f8a2c8cc7286c4448a1c8cc3291c071c0e3107d101651c8565147501ce20280731081180e4fc89f71102273a041c08313c5021604289f313c61824042872f0fd627cc30189a5136a271c04287eb0d3e27cc30189f513b627744e789c3136620944d14609937221fc4dd460393c6266c439899c810b209c04287eb136e1cbc4d486f713321aac4c486630cc21a6434e86a10c12180c66c8cd71231180e30189268c13182449a46a18d4224fa34ec69d12991a6634c895c8cc319844b646638d4625ea042c7eb0e5e1a7c35586df139627344dc89bb136a26944d3899b132a260c4ba80850d36198c4aa895712a225141a58942810b2594042895e904f1fac397869f13be27844e78821138e26d44d388259326262c435898c9043273c4dc887b1375206e40d89410926250a40dc66312891fae4d5852f13591cbe34f86f7132d1a7e39787eb0d3e1a6c331896712d225844aa895712a2251419189428fd71b7c4bb472f8d56261237bc6f70dbe1a8c4bc46f78d56261a36fc96f0a5225c2355c97d098625fa351c6610d3e25aa330c6990cc2256a34cc69d0d32252a34ec6a10d3a24f2350c6a10d46335c66a89168d47180c49246a18c1224ca34fc6610d362562330c6990cc2252234cc69d0d3224ea34ec69d0d3e335466989148d3f180c491469d8c1224c234dc6610cc6251a330c6990cc224e234cc6990d36334c66889128d37180c49046998c1224ba331c661126e198c34c8ccf199a243a34cc6031239198e304892a8cc319843318cd1199e2442331c603123d19864968609907224a2301c835123517fe00488c5001517ee00488c30015178e00488c10015173600488bf0015172e00488b700151716004889f001517060028863000d15960028861000d14be002885f000d14a6002885d000d1456000885b0005132600088590005130e00088570005124e00088550005124641d8837109d123e41c88351099123641b883b1095122e41a883910911226005883100111216005882b0011120e00588270011120600588250011115e005882100111156301800688a7173400143ef8b96000a1f6c5c500050fae2e0800a87c7124c00343b58922001a1d8c48f000d0ebe24680068757122c00343a98912001a1d3c485000d0e9624180068747120400343a188ae000a1cfc45500050e76229800287370fbc003436d87da001a1b5c3eb000d0da61f1800686cf0ed400143658762000a1b1c3af00050d861d5800686bf0ea4003435d874e001a1acc3a5000d0d5e1d1800686ab0e7c0034353873a001a1a8c39b000d0d3e1b68002869b0dac001434b86d2000a191c36700050c1e003836500090b060038363000908ce0038361000907fe003835f000907f6003835d0009063e0018359000106360018357000106260018355000103b6001835300010336001835100010326001834f00010316004834d001502c6004834b001502be0c78000815b0634000406d8312000202bc0c9000901560588000808702bc000403180620002017c02f000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2cfe59f8a1318352cfe4aa8c26965b2cb45098c18965b25546124b2b9656284c60a4b2b92aa3082594cb29165620945a54b2b942e2d62594ca1516cd2c9e5938b29104a2d22594ca1716ad2c9e50a8b6496472c8c5938825168d2c9e50b8b54964728545b14b2196422c8c4128b449647285c5a94b21942a2d824d1c8b1163e268c5884b1f8b8a2c7a58ec89f1636268c5874b1b8b8a2c7258cc889162a268c5864b158b8a2c6a511c8811442268c5854a218b8a2c62439c87310f6263c430ca2310c121ce3308a4c90bf2c5442bc87310be215c5104b158cc2292a4dac839133a1a8441a881b106226d238bc29d0e2e210a492cc790f3e31ea1cdc39b124926c626180471361186628a86190be617421e0c4c307820eea589c4c3006e00ca4f0c51513c1259e423831f12cd199626486649333130c4d849978ed61db44cc8996930b0fec4c24945898625122ddc5ff0b751ac63588846914b08ec452823c941f01a4261804903b6044c50748d38836234c2104891908222440b1439d873a20f2495c92b10852a0649b884080b314bc02c4315862a211a522c30d108d0c5e18b8846948712fc41e48058a2a17423d1c5cd0f451cfe39f88428bc7178c4024a418b82182a1a3c5fb068d28fe2c18840947b15fc420483b8a2a06421efc04f10760f7a1d6c529075928ee2e5870e856b0ad442144958aca125251cc4c300650af615e884285730ae442142b7856e210a15dc2bb108503e607c883e946f132422c4a3585c221123a0c74110851d0e3a18842946712d441e4a31897a20f2517c4b710791d163a28842903317ec40c4a298f82211a50cc7c5108d1ef63de88468b0b1614420473b8e76210a3e3c7c7108d1f0e3e188468f7f1efc423430f861e211a505c4c3077526ee2c388408b03160442049b98afa21021a4c5ff0691263e42c898f1402180c4fb89f9140610f44f189e713a628bc4d9c9b900e626ea4c7c98f1366278c505898f00c228bc4ea89bd107226743508835103626d4432c831129e21944a84a0b939e274c3048a2e80c326e403089ba838b06fc0e2848a9413211c3f9851b139527be037806b0915277e06f883e8bcf0e142f349db902609724e4c17f004f009c04649c38536122a4daca1912c526ce51889ea865f0cbc64f499f865e32724c7ca3113d91a86350898e933b26744cf41d39722074c5c949a78986078450745539592154c56545599592156456549a3960e061c582499b95ae2b2444e8aca8cbf2e4432f8b9290f3097443c8266932716442bf498d83aa09bc11248a7918a277c248484f8faa1f3c429484b83aa098a41bc263114e09723f5c843033e0cb415a472f8d661abc4294187830e20fa320c641108d03062498374817f02fc060883c8d3f11d42a685408d3b19d4338848c812f024443880968827091c1218850810b28cc51a84050d322814041ca290d3a212c41b80850d3e1cbc3f58a0913ee282c4dc8821010626ec4fc84131319020e4c989a7010626e44fb80811335020e4da89a3136627244ed808313dd20de41b89c3109e180c4eb484b909e180c42589db13e202145054a358cc22942519ca6514c628cc331ca530cc62952519ca05144a218c43f8a2d8cc2293a502c85b140a28c44f88a2d13bb212c4ee4a05940e28c4441c9eb13c628144fc888313ed28c651689d913ae2084517ca2b137d28b651589c5906e2712515c8491342264435586df14321a6a4c8c6a1132126864ce89a09433257c01689608b8b2c4c2e28b14942f2d342e08b4e942b2d6c3098b5c9427304c1478c108fb71f6c4218c710f1a31ba3edcc6f05da31c2197c32f19361f6c64c432f865e210a4d2ccbb0bf632f2426ccc30bfe3312425c837139221344ce872f134920de4258a130d4220da509c99d1345198606d8661094721042518a4681b720f452380db108926764cd804f133928464fb89f90892110c2484a0f807600ca506c379083127d6297848e93e71b9c1c286150c5127860d381bf0321277e2ef8630939b153c2a688c491f7210c3a088fb0e85272e42387bd120a1f12414c1e71051271e3ed884286270c4c42344b9897220f2071c0e3094621023edc7db064e211a4dbc43909210bbe085810d09150b9617282ef10a126c60868032805b00b441f49af90860bac14c82b485a30b44169848e935b0abc156848a93570c7c14b831893531cf44214999888a111c42949978ee21db43b5876f092210fc4cac44110a5262e62a877318ad21a609c886902790bb6176884493131be43818852927b0cec49e4987889611344294985878a106227fc4ff09f6214a4c1c4fd0a06214a236c68908d9260630a848c92ff231424885d30c5d25f642085b10a36160a4bdc5970afd1dee196821c8abf157c42947758eea1dec4294979918a18aa4bbca81152d054e5648153159525d623d896c92930a4c4a4497387da0fbc314497187360db420b496f8fe611d429e854507ae0f8c4b6c7f311b2251e3b088ff0ec90e864a3883c873b0e841ce496b907a0e8c4a385448ccb118422c443b8cca10ea4b4cc830b9a32124b3c297062d25965ef824b17c1257662a8c570f021e0c248443b88761c3a4adc1d9062525663e088f50f8d22be13088af04b9255e5da8bc692ab30742e58c1e929b32944a6495383d20972497c297061d24963158657125e)) (q (ReplayFast.packedGroup 6 0x25a445b885e93a325a445b89d1157d300e0428ab0967b249459e432f924a0cba59dc92516752de650d8b7896cf286c5b34a13980a284a596cc0518062cb2617ca1b185d30c650d8c3099af0fec1ff848c99ab1bcc40c4cd3833e09bc0ea821c99a303a4075848a999f09fc12e4c878be6321a666c05f0125332e41e8a431993237c25c40f9912603e2663c1d51226088a662c0e51089330e56481591595086e01f832d04353306423851b0fea1ef2425c273109532fe1398222997b27e421e89f699332edc4b28c989977303c388894691d3210428d884112fa16c4474857c996f262c62e4cb58b4228ba615c8b712d2264c5344c298c36301e37f86dc96a72da45b844fd94f603ec27e883c93ff16c428c89fe91231834308848c80cf019c0b38890940b06e413a88b391660982042c96916a628145338a1d196a0212502ca050109287607d8a52943721146148717185525a650d80bf143922de4b48387116d301660386f5180932d6439898e9967211c19b89488bd3174c2f4880486cb09cc134434b86ca0d2c246494587ae25123c6c78d19630bb442144558c56115431441a9835220ea657c33306360c62656c27f10f131de4628c77092132164628c849957231424885e10c6132a63f98c449907320c3184ca787ba1522652c2e310a1327e6278ba518e6327662e8c5f127e311c6254c9b98963162080ca7b020229f22aecac90aba2b2a64ccbbf192f2f4c5f449ff87ae14f242fc9ff0c06217a27cca7b09f229f207dca7b01f629f264ac04d0119324e5168b4a99232a845544c8b86420c622b0cac90ac22b2a644c543074e14f2643c5d51009070e0e181bd09152cc60888113091523f632788fd0ca12cbe22f848c859f2cbc0d08b30859b0b3c166445b88b628da63fc54b18fd321624888a70bbe320e465862e988b15346224c8181c620f263fc55110a531f65eb8bea98f703844204c7985fa28d263bc5e10c590d665178359146131d66268c5c98e72cf459d893b167e28b44a68b4a859b0b344284c718a9e1242637caa915793006600884491ef18ac47b862c98db153c1ea854286c30e04315835d06c2234420f4c6b8786282a634c325061d319e1c2878b0c51318e1ec8a0a98371bc41c283cd0b4210624e3c0e110890cc619889c686bb0d841ae841a80cb210c6078c1a80c7018c032848a8bbb177430c4c6190861d0c607835718a70d7c5194c51824a048c5e34c4588ea1512112c19d048a08925ddc0e901d620a22adc8c50ab62eea621c9b911d228fa619c11b02322f1a616c37b0181309e4cb8c0f06fe234a612c28300be09a2611c4a1093e1232610c37d018126660f5806313312f3e4f78bce983f127c3324c1d892223142f686549837210c3a287430bc211a42484c198e261c542464c178bae201260ac0e101a220f42c880e31375304e1748c009823151c472854298131c4c6044c0f8ede1dc42484c0d81c2034441e80e312f5302e2eb86189813176c30c4c01912628d24e1c29913852fd60cb883a97df06b441d49499292211a4a0c941108d0aae0cd883a85530aac154848a97bb00fc10e4bd580e22f3e141826897930c7c18c4999809600dc4cc4bc7838e07242454bbb925a155446249118e3217c440245fb92ca2faa2d1c6e50bf6168c4884b2b985a30245954bb597ca2fd25d6cbbb17a92e5e5dd8bce97032e5c5d64b6d96da2e025c3cb6d170d288e5118b34959f2b3c5724b4f959e2baa5a3c9d115712a965528ab894e72a9455f499393262a5a330c66114e5296652c8a72945719845364a1f94b229b24fdc9e5168e2b424f2c9d1143e2aea4e8c9d113f62a9a4e8c99313ca2a624c9c86b13a22a0a435c66110d629ba351c4c30026078c351466190ba198452d497581c2210406880e7132620f221dc6ed0b9610ea40ac189019a25d2228c81508a127fe5158b4e90bf28ac4f3885f13d326d44ff485d945621744d2c9a513d10cbe3ed832e967b2cf45a04ba598a6318a5d1cc5118c52e3e6298c60971b31446304b79986631125b3cc3318852d966008b2c96c72f745f74b6197b62fba5aecbb517912d6e5c68ba296b32e3c5d14b57971e2e925aacb2916f1268e57889a295b72bcc4d14ac7958e2b6a562cac515b52b765638adc95632a7c5584085810a2a3a5a9c08515192d3e4f3885c94572d3451589c0969b26f44ea484d996621325a5ccb110992d266598cb6945b32c465b498f931e29da502c98f14e902164c7808514f121ce4398a5c931f2d24516887f10c6263c5028a26969321cc5304b4590e6297a426ccb5109924ee653893a865f325c1974b41992a0cba4cfcc93133d2cfe648899e8fb731b43ed4b3d98d61f6a59dcc6916892ce66338b40965b303c59f4a13981a2cb24aacc0b12aa284c60b495592aa308a594cb3d16512c9e59d8b2696472ce45914b35966a2c824d1cb0313452c765808b1c96332bfc58c4a2395f6288a5a3cab7143f2a8c4fdca9513cb29fc4e8ca6b10d7198452b485d93fa217a330c9b50cc22156435885d143e27ec42a46618cc229224dac9e5134b26f44e8496992a226d245bc94f1369213645b884d134a3302426c84d199122de45b8969134a32fa4b4c84d198d1f6e4b48c810fb631da4b4c96919152d165a28c7f0fb631d25a2c96919112d065a08c7d0fb631ca5a0c969190d) (ReplayFast.packedGroup 6 0x2e065d38b80916f26cc54888b696bb2e9c5ae4957974e255a330c9b30cc12d1e4d98a91168d27964d98a9113c928ae4d98a2a957f26cc5488abe932726cc548899290d726cc435485f9366217a601ca9112ed274654889b313a12ace5488c02810b2a440428a9f953e2aca6c8cca11275363e650894c97632e9c5d84a9d95222a7254dca9115352ece5d38bb28637211c18d8333062d36362fb87669137211c18b889b061d362e20c89191b1301cc12e4d87850a09726c2c25f10fa099a6c1c54d18e136064f7825c9aff0a0c4a94d7d82a62ad26bdcad515422a926bccb4f16310ace05b8d3885630ac4159821c9a4b211c3398d2499470cdc28d8846915722ac5be4ca199421ff4651499b9586266a6bbc41d119210826bac07302b30a14457415782b2055c2474a93822a2b1a548ca91022e2a4a6b9c84505e630026b8c847063e077c1874117822e147628e88409adf211c0ef892e91170af415cc88b0571023e054808e9adb0cec6454d6b99ea31326b4cacf1445359e5cb8bb484f3210c3b78744843709e410d4261850a017c1304d65908a0a5c3514d638dce1bd4133485d90ba26ca4adc33b12b535865ba8b889abf0c7c14b892f11360c5a6aec2731ab7017c1314d59867607644a04c8b852e07a46454d578a1a143c2464d55852e2b1a42ec85d10be32f665e89e29aa7037c07281f28437067c10d4d519086123c0ce81ba9a9f092402288a49a9b2c645bdcad315d115562aa8494963b32645fc4b1995ea2c624d1caf5113a2b0c4d18ad716aa2bb45ad8b1d12ae2dd45b08b8916562e7c5c68bb316f62ce2511caf51445352e57a8b1c95b72bd456d4d4995ea268a6a3c1d71a8b068c41d4ba5988e2ca46268b45174a30ec59c8c37196d350e1c2883c9a831bc41c284189a7f211c3ee866d145134f642388130cfe1ef20f8c11b03e201245894d3b908602ec16982ba99232b5c4cd85531921229e46288a7070623da69cc32d026d1c5e38b88449a2329ec2808a7c8e771e34174873a86b30d646888a308e7f2114447873e9a6f290c4658a309a6b1704248405780ae0af2332c71b0cc931e64098ce6988311ec51b4c2f83da1ef25d4c0e1107d2bde0268283046910fe21f844512b92bd657b85a715e9263e4c78a6914e12e9e5d481ed174d2ffe1ff8c2c97f71cec4d4c90913511d0e1af84908e7f0a8c63c440990861cfc47c8742880f101c204848c97cb0a0c0174b7b978631745eb8c4d17d62ff467a41b183aa09fc0d8826f04cd2b762eb8c66958f211c1908d0c913b2b1c56e8ac915962b0444e8ab496f31b8433986dc86d7106c1b5841885db0bb44214b2d965a2de25b3cb2d16cd2c6658c89fa931f263c5454b7998622de2594cc31188125564aa8be517f52c9e59382cf16522dea5bbcb2716ed2dd65938b7492ab25546174a1397fe284a2d3c16f0b4e20f268dc1fd1a3534ce0e2848b1386340a5eec32d17b9337e0bd8cde990f183464340ad815a01b4100823e8bbb1c4c2ee4d3181a22112488c6831221302e3898c0a98270a540d682aa8d4721140dc8c12837f003435141a9837e06a2671c68719c534be14c81d70336278207cc0f9107d0efe28483bf079e282a621cc4310813026286845f093e28da338c671181113f627e8a7c9a5b2bac52c4d2b83ae09021e3c509078d34a63f887c69a4f01c41314d258fba1f0a691c7f50f850a9e15282a7091534861c0862e9a3f26b441d41a9854a06a25fecbfd1425346e68d88429a3b0e143144d1b981e11a439f42ed856e0af405f82ed145d0a8614f82a109150f1e1e38ca49a330a1413448678126219c04a4b2b96562d9a68bcbe917f330bc5fc89549a2b165c5c8410394f6040c53e48c7883a231c20f4d138a32145c2464d11876a12425c9c9f9014a27da5c8c58111e228f2455cb9111562e4a5dacbb51435343e30b89809a1b211c18788b50629236e42089b911b61612635c50907b631aa685cab50aa62af45694cb5907a0e1465a4d0983be341e19283189a0b19f4340848c994b1a041ed8a0a95b30b9c652499b95b2266c55a8abc9a07069c0eb82aa9a03168467d4cff854a2fba1bcc379018133f62ae8561092133ee3738385083533e60348cf7809228e267acc31187d1ba601f86e8914322841104877811a21dc04746e98dd21b841104cf39082104446f4cf19082308c4bd48df81da032446f884099df16c429e47458e8a210a676c04d047533ae42187d70e221d12674c593079a106246fc591184628f23a2c73f11be1d12673c51b0fe61f22672c5f51009338e38c8ce18c2a305a66fc841030e146c6214927870a249a66ec7110fe224c43e44cdb8dea075413349b7886e26da04ec09d013e2142497c847063e24ba49cc8470fe624e266cc40909420e4c610421b807e086c19688ad0439327e0ec8c73864a0872602c6ed0de6214a5b2c1a1112220125a2cb45124a327a5a2c843124a313c5d28cb718e52ce64928c72965730145b24a1b943630145954b23924a2ce24aacc0512a92bae4b48b4494470b3c51149fb859e2c8a45bc969116e27ec5754b27859e2c9a5aac2cf16a921ce4b488728cc322dc4b48660931f25a44c74b4792d222dc5a349e592d222dc4f24a2b916e25a45154abf916e25a44fd8ae4932725a445b899290d725a445b886a90bb25a445b885c90bf))) (q (q (ReplayFast.packedGroup 6 0x36d472d414d88f63022057c1c11a46053473b8d23015e053442388131caa06840a688471a4602bc1458e79101e20244098717120a07b47278ccf04ce360403986f50536165c1c2836b184e210a73cc8f50e2e210c3eb87f3145139de38b8a089cab0a6c72a8d809ceb211c28887dd0f7d39560728828880f211c504871f0e3a271c20388e89a47038c0a68d23108e282428d871d0e3e271c3e9c5970fa5348e0a6884703420c0c4098cc5146a09fc06f878d1052099c72a48f1908e146c6914869828e050443447d399ae28f207ec0fd091d1bbe37787d28d5f1abc0fa838311e11f4e40487d3103126a62cb83f715011cee4d4873a878f103c1e34e73879a249a735c40d0a0a0c262d88c14829b07040a68321052e0c2473581991a1a03946e74e6b829a1bc41c28297034239aa738c0e51ca139be51b8c1f017e0aea736c4f70e5d39ae1818903039b1e3451a414d83d20732061c0c3029939a62308a2e9b5328746e84cf78b5216120e7cc65167507360e081cd1086073c05782af1b02100c37185971b5227bc3388df501ca26b4261811b19ee12340208a0c984f309c3a2446f984e265c1e588c6839f073405782af1b021c5c42181a10f161d040e781cd055e02bc02d80e50915073e2cb86f1070a189c4c284031cce0dac1ae8461104e12420e6c1c1108611bc0e6806d060628d406f81cf179d11be181846f0342394e3788e5291e313fc25c41d18a7e23c42a041cd851600ac18181d1039a28d23a0c84308ce1dc43a04e679a1e319a732c0e31cc7045c08a89ba9cc32f5c6ea8e0a9cbf046408d81c49cbb16446ab8a3c88df1e3c51a445b88de116a72dccc51ca137c66f88c5486130c2472cc4031026395e28d8c0c8613070472b80af06120abc6c04e57838206841818a351aa61e346c28e558dea073c729c385120536061428d809ca3037c2454e4f8ce607b46564c878e3a321a3dfc7c3121a1efa726c5931c97100c51e4e49908e1c44504431d95a6352a188c31d0621391e3b388e50ec5382e5ba8e0a9c8b07f42348d8c9c8705ec6d94e41870210e420d4e0f87fe383a71fc3dd0a8538f65cf8b5c968f37dc5a385531ad138ee2f286289b6b06f46da4e3996fa197c5c04e37837236a271ac3db0d5938ce28d8a28992f30ec6268c4b193a325a718c1d504e63772194c049114909de19482769c5f2ecc4264e2d809e219a715c8d918f138a60878d08936301ac4d84e27838e37145e34e2597d2284a711c1b91ae538862ae8a109a33017c68c4e1f96ee2e2270ec2af135a22e467b47e5935a1f9270dc48d017e28da70cc8d70a8d338660c8ce10919385e4f78d18930f27e44c389f6927b0c940ec893c9bd3255c5e18de89c2b03544204e13824a1ac26c6c5051b0614ea5a5c7f11b1928b65168b4a9c23342c6db4e0f8de20dec6744e0d90be287a705cb891c132e7c5e14e0783be38161378d849c0307a47004e0383be228a700c337148937fe5508aa914e637626fecbd917d537ee141804d10cd37e64f789c8970f2e1c32f8b9a9bef2a84511c9e51ad235f4511495384fe254a6d5c18d019236aa66dc6e719b535266a48b2695b72b6c5aa4dd39a922d525d9cd91169128b66c88a2c96bb2ecc5ae4bc597662f125e1cbb31785263e4c78a9c9a972bbc6a54d97950e2a6a176c88705d9361e0398d869aeb374c42045db8e26176a6b6c4031ae9357e6af88469ab33564423495b92b6211a6a3c10f1ad9346e1198d1a96cb06340c78b6483e30f0c6cb405b80b607c20c9c1931a8d33663088cd89beb145c38a847b183d304e0eb8c12999b1b84603409d813a33322b3c72f0ace1df42f14d999b32315a677c3dd19dd37ce190830e957f00ec4d84a23957e288a6e4cdc918a937c63bc8c5696332b4c6bc48b7916e2c626f7c32105420c3a6f6c31f1a1937ae1da875e9bd32d845eb8b2b17d62ff46238843186a262c6d84b39971a2ce244dc2a11135379e6018a72992f3164649cb3b1646324a5d8cc9714252e765ce8bb09bcb154c569426583aa09bc1324de393f202a44fb488790860af444382b693eb315462b895d05b60b644fa4de1850633b26efc17f011937761418d5a86672ca4626431186660c426edcb85173537666dd815315a5372e1418dca95272a4c4234da3908e0cdc6d14dd793de35fa6eacaed1a95374e2828593147d37465428a9a97372e6c5d843c1879e0f026e7c1190236122a6e6cbbf17a5372e02482349b9336bc62b4dc7850627bc41b4dc593de33da6e1cc03155537066018aa49b7f11d43c1894696e72dcc5c24dbd9b4a170467e4dbb955635ea6dcc5c1142135ee55a8d0b157a35ea6dbcae9163136d60d3883a9b6701ac024808c9b632e3467a8b3998ea2ce26d7c2d905b6123a6d6c3810c55281602f8a049b2b011443347e59b2a122a3f0c7e50fc2214a13bc277068d2e065b68b808c9b17b43264dab926625126d4c1e904eb09d4612488b9116210a6c3c4031b0d324e197899f1925369e4c486dc8bb7176c2f988049b4b2b240ab8aca9b4707a43204da188ea251a6cfc84703be31a26cec52f0921333e0f68673199d366e1a984169b331de43bf8852922f09c448b4d978a122512649cd911b1e324a6cac8b913c1364e59f8d8e974b32845d249a3974e32844d14b4599422d12615ca91136630aa59ccca11671) (ReplayFast.packedGroup 6 0x32023d4c7110f513bbe6ca8e8b18493bb61d283b5128d2fee5fd88429dd705cc04e4ee995822b5a773cde31b79376e5be865f1bb532ce42381d9196536766888d9c9dcb26b449e4ee39c8212426f4cb6916ea37a2770c6e3079a108a66ac59d1012335276fc9b71db53b760e08ec89bd330d45be865f17122d6c6f44d07866e341a477c8ef108d3b6e2c98ed29a8b351441e4c898b620f746444ed9907a0e145194ca78b62329a76bc5e1092137a65cf8de89dab1c742f98b649da70f246bb4ed1907a308c047c78b08d632d2012c025011d37b66f688469d9f2e4c27c8db901f93b361e1841898c71a146314ecb863e076419d83189723066c5c84ec984fe336a112c1d5044939f641e849f1cf939b646c88ee9a8b0e145174915922a39b20cac1951a8932067438c809813038460488409d8f23e43154e658d0e1a244208c231cc9230619b88c09d8b077c5e4473b8f1e1cea761c0c91a1e3a9a35ac3d50d6a1ab2760c7fb0bee1d7a6cec4f91b3a03f2033c11500cd099614182649d7f09cc6634ebd838e079c6c44ebb98da231275cc04917c93ade01280969d6b23e43174eb380e63ac614188ae92e325c44bf427b84f609ac1314d29908a070439f44fb89f60eb2477c7f11a5223bc3de4eaf97f23ab64b28be8985320fc6148eab9082271a754c1d506c930a633f881308221b9c6144ea789423082549c847052e2a4a752c43f1b31016605280588c6720f41c2860f080620f42cb8dff18461bc41b583a9097223143a185df0c653a8e41e8c23145d1d0e469836b0e8534660ef8d188b771e642dd4ea1908e0a8c6d14e9f878635da2ddc70b0b753a765e3825c919323243184e9b80e63a66141826285030a041a44dc79052371a74bc61118593a561c28597084539be462890e9bcb09bc6f246af8d5e20f216bc2d7108538a624f8e6e999f0a8c71449d1819a333a4c9c99313a1348e691883c920b24144234e5b8fa621026f7cdef108d391672d88448c470c1c72245578dfe188a240c4810aad34f608d8d3c99cb1c4c6724c27984e21026dac66b1b6926a64d488409c9b39344204e139c26211a749ce03108d380670088469c47388c422495992b2211a70cce190a8927860f789e08b331e442cc4e918cee321a694cd29108d381e0dc8e069d1f006c00c80fc9d1b008400e80fc9d1721140e481c705de3a2a744c17f1d113a2e0e481c7107e3a2c0098e509d17096c5e3804b134d3a260268be48fd7210c05e82f50fd53a1e422888f1469019642187110fb20192742c84505321a8a741c7930f451efe3df88469cbb21046118e5c8dfb211c6e78d9e8d6f0684481443b8d6e1bf421d49af90860cb4421819b135d3a0632e83ac9bcb20f42c886f504e639f41c28cd71bca18aa6adc27104d60b32311c28f1ab5188631188c50c420daa714c3391c5139fe28887d9143139f641e845f196939ee139803904392326464862c9cf302fc4954e7783360ada734c03d04920882478c8f1108d399642088130a2233cc72e4e55908e204c33f88f191e2242c6604e4f81be2112725c84505d20a5c6004d1f9a3e122a719c8470fe638ca0d8c813036132c663f850518211e3e3c78cb08843234c210841b00821bd410e4e21830e05ec420851b11b533962eb8ce484fb2d1c7108d68813f027c13e809293a327446db4e3b808200fc49340c3829e030a6f2c36b11893246420858b0b5228fa4d7c843017a26ba453c60f114d278615689e09143228410f4ac395522b0c64849d190ba2bac5388dd1155627446f286ee9c7327bc55f4d1984e6346270bc83f1bbf20f4698425585062f1c12a804910cd348632e8d209b2b07546ee4099813236526cccd9918a9011e0238dde9bff1bc44c245578aae156a6bccb691c71354e1e582669a7b00340f18101807628e207eca7b14fa20fc08080fc93cb07545e747a9908e1fc469e47a58f4a1ea44a340a785a20b340128175014e024245bc1c11ad91bbe42e8aeb14e2374450f8c031bfe2a844f288b71afa35e2057c1c1015d101e3c58e3a84cf1bc41c28416815f099c37788471aa6101c66f8285005636cc0578a090e2e2e4472d4db58c1e3332203c6ef04ce101a13bc3c51a8105c6173817104ed354e377884704ce282438f871d19ad348e37883851aa617546914d5387f6165c6118cd7073e28ba691c4530c5133ae37a8d8480af015c15a42d781760ad415b82d715b1333e46c8c40995b11946c64c278b2e392a604c40318192e460f38db48ddf1bbc2cb826701c6271c5c848fb92ae2d82377c0730806254a359c185069116662cc86ee88df13e468884908623308c73442e59086119c3b888fa84db36946b4426784ce331406f882884cf099c423880f1012204c0e0826d0b2e361c17282851b0a097437a806b00de270c421846f0bca33aa172c267108e070406f8813015e36d46c0426d84ce211c40981c11959099e136826705ca09b4156805b1ce10b9615682af13de03946e78e1d0082249a136c2670d961b5c46e881303820c0c07181cd146a034406f8d531812165c61386b31cb609fc13685970b6239946cf426d8056385c6d9826d030e05d40c28e6506220b92613cd41070a33ec1e583a9097211543a14c098d66016c72d46b39aa602bc6da46af8d661aba482cdcf1be5099e0e080af03d2254c035806f135a)) (q (ReplayFast.packedGroup 6 0x3a624b6c0ed031a250c1d1896c92f3179c4bc4f1f816e373c2458f1d8092269a78dc7b50f7631ec78cc6cd18193c5e41f89df1acb35944214f15907e3c4e28a8f1181be27ba787c6e7180d277e4ef8b6d99c614544f78dd7178e01245b64f078b6635d2671c5f319c53c0613789e49223175c4884eef81ce20fa774ce0d1b812f0e7048bc31d8722ac5c24eb7907a1e2c6a2409b81363ada445c8430522222a42ec85d1b2e29a42af42799086178413c4eb59bce39fe6a68db70aab054c2aa4e7984e62f72477c93111dd213e427894b143139de6e08a1d15d539b61e183fb0831390e7218840869f076419b8dcf069d283666b859714191aee2f186bf0d761242721cc231e0120ae015882a8d031bfc34086ac8aab2ad46e044f58ee213d42aa4d37870a1b9c3154bc58e661ce44814b899b9e355239dc73b1b2e29a47064ab395662e22330cd370cc12f0e5d08bc2973f2e845e24b77973e2f125abcb7716ad2e2e5bb8b8a96eb2dd45ab4e2996ea2e2a6a5cad51a9536de56a8db6931f263c5564d2d931e2aba042c98f010930ae6158a7295d730ac55248a198562aaa42ec85d1a59217e42e8aea8e77217c696448991423c1a241c73b1085115e2418457091224b43078c82855300541544c2780e2309a70dce6d108d384e2018e9a91bf237c4204185851a061247bc2e911ed1ea63d488468eaf07543ab4dcb9cfe211a6aacd55108d366e0668ec293a3147c4e84abf80d62afa33ec6150cfa3392603c60f180d237e1ff88de9a931c4471946858d0a31aa6a1c71718012e2644e8b891a9134de42f8aea99df2ad42a98ee8994714140c4849f08be2742620c93119812fbe4e1819485530aa45f74ad995b23002613c07319e12afe0f08abe983f1bc43a14b9d9a6e20f2130c1c104c12db60098d3c96b3221c6a182ec948324b442987930ca924761a88d9a91ff0ec452146cd91fe21120c2c185066a0d221b6c6f50d9a098a1b4c36906da150a47fc83f11f3100c0398d7f038e037c73880491a7923de3c682eb1a86240a478c283109505d60ba818515b1209e224844319091d6e27c8d1119091d5e1398eee8eab39dc4214177830e05dc621474d908e19b43fa89588e9712e405f878d05691cc65e58c988c7307a4460436786ce2472032c8430fb21c44032849111f2346a2f3c38506d5101e6b185e681e7211c0f4831681e303cc078808c869f0c94151831886532e6c5ce88ab16d90c8e6b482b99d1e34446de4253908e1a144784047907e31ec0238f0b098618e41488613038206e446287550e9a20fc487806b0572011c78584c30c720a4430981c1037223143aa874d0e9620fc48788ff04a60e2c1a888f70f1a034441e80e30f161bc464181a10baa123444582c9058e145c62080bf056a0cc4190884712b219b40f68dca8573307432a838b06a217e42f985f70eb623dc246878d03d60a0c6e58337058e328c42389cb1026098c06886f5107a320c2038e2903420ae2129c4910bbe29040fa86c503d60a0c19440478c720a4402387310e9d011e41f8c7b1e16004c0e481e50c260704462883f121e00b41298ba91c26034441e80e3008e0e4c41e404780d60a0c0234253907e03840e08613037218e41488f0b002607240f2825305ba20fc068883d01c60c8c47f8757118a1d543a6874b121e00b41a78cef00d6004c0e481e509860a443098cb3050636cc0c38175030a14f4352868b104e356c1318813184d209e714848d182e2d9415e434f898601246598283114a353c1a782c9058e372a3a7c83f18f50e4e2d889a8869f092c462834f107a14a41a889130726307c5ac4393891a02ec49585d70f1618b21a7c4910e9e290449585d31c350c8e26188c50e9a19542fc85f30bee1d6c6e5848d058e307c73c8a3684a73c2c31c8613038220fc462890f0716124478681b90382184c48783930bda0c8c1a7834d002607240f2874b005a00ec1968f07049629040d0875904a6165c4dd81871b651d6601d877a8e63045c28d8d708d170cc418f89588c7320fc0e38e710c2607040dc88c50e9a1d2c39884091086243c0f0875907160c8c2488c1d0c7217842f68a410d16092c78747598c260704462890f0e9a1cc441347558eaa1d6432a46399d6a18e2413c4c30372210c41f802d0c26209c1c682831c862104068883d0f16230c6fa8734904f210c41f8491104e1e2c7864f0f866200ec783c221043e1bd40d0862e8e9f17841258a408e63210c3988613038223143a6874b121e3c1c1c6838b107e00b41418f0b0986390c4208f0d108637d43a74f0d81a220f2785c83f1e13071c7384f078922210c2f087310c260704462874d04f23c1641e875381a220fa3a7c7450e6b175c24647318c2606e446287350e6223223a6c7530e9e19523a5c74d0e96195271cc1c71c722f1a5a2cc3518762d12781c3c9124d3c0642084031a2933a62018ce89827071c60940c9907a03b4064878b06fa3a8a77fc2830125341e0ec8d069dfb0ab46c04efb83863602033c067108101b60368af69c7f1fd471f4b89958637525acc843146e02fc49582d11b5e25b25abcb5716b222ac5c4455f90ba287a2adc3dd0e1210d203fc07f012d120632d86590902157c2ad4ef98aba15846d6c8c51b5a32aa763cd210cba0e047634ef794e2374277acdd51de7045456f4ef18f3e) (ReplayFast.packedGroup 6 0x211442381e9037a113e6c48ebd0c26113c22841bd939e217c6ef8a6914e2359c696838511be02ac422884703d22fcc042859315be28f460d849f176e06f40558283108a211c2c98d6f186604646bf8cdb13de14544b941bd87be070472781bd1b0111464218df51b19113e42283e183922e221efc96518ca2da444e8dd3191e2f2c6f48dd51ab233ba1aec9af1dc102ae42280ab108e14445c840ab8fca377c3a084030a6602ac135c8431bea1cd42c988450da21b5c365826f0372243c1ae8927079a0f246078041108611ac29c8c9f03421d142418d428157204c42281d912ce0cd43fe8297063614146af8ded0c1e100c29986d1121e197432c86571ce6249c7818d01092201041e185650d3e31140278425030e00961f583df05060f840128451198e113c619826b01562b6227ac47509e91d066ef8d350fca249c1e188430f16183c3738f030806164c29986cf9b3625cc60c8c0b0be60fb436786530e82231269ac845052e100c6b88c0c8fcb100c6ef87e5198b211c40985111cca33cc42388130a2224e41e189268fcb025c42188451bbe100c2828df50a661cd472780e5182a39ac0c3802b80560a2c0d98db31e02065c3f247358806249c3738d9b07861cd47334097998a204c04b4cc5908a34bc0ec892f198a373a04bc505012d33de27c8d111a6906f628a81bd19ee123270cc3f7046638622fdcbcb0bf62f5c5cfcb771d862e7a224c9f9089227da6fcc04d050637e2693c2831a4d3cfe5be8f3d9c3e36a279dc1e903da39d267bc3c31ab9162e2c58cf69e730a443514da98cbe38226a4cd49108d01f642387f300f9359e6d4885c9a6b34d407e4b45976e25946b34731991e1cc45fc8b29174a32cc5a24db197fa323c6d843bf9a0a0efa656c1fd060e32b279bc3a309213ba641e8a5309f23ba2798c8470fe234fa4b8c8450c2618344488c011846117c48ec78d05d632d2299c84501a23cc420181d51c2609bc37a83f7050601cc4258971108e00b478587f30a2201e40a6cca907fe0fec46c8593107a0e146518cd7112205341aa8d21123a0fb449c89590aee14ca79ac0df1c713cce13f8e2d838222ba4b8cf310d9905362828593070a0534246897f12e23c547168c10877f0efc2464f318a0a01e460a88449e170a0c7854f2f9dde3cb6068842686530ca45df4efd9d96393c77e47258e4a1cac4644edf8382393c76f8d809e571fec6224edf8a2a0ab478b8ed09ae3045c2888d709c330b0476f4deb98fe38621d2c3a51bd53c2e0bf8c9480f3141403c4ee1957e3942766c84711b2328c4774ecb83823c5a74ac6f504e625e243ec38510fa017c6b189789bcb20f41c285930c26183c6008d850f1a1bd41398e7d1bc9397620188131e1d226e423831f113535766c38d5c9c0b13e45084bc396e22f0a6aecceb083133766e18ecf11412e464098c089467370c6f3435186aa0d4451945338a66290a219c7d919b90a7e14f8b9080f310cc03c4bc397162f0a03cc84501a201e24b9c3851d9a397203cc97300f200b46ae4de59d9a22426d3cc131ce1357641e83850c260a0c2c98cdb1b4e184c1418cdb107a0e140c38db3108a164c0ea88af1aba01bc6c589c30786372e600878d1cfa22426d3c843084e127c0ea8d5d1b160f0c4484973908a03444b9856d00f200b40c382831b6621142c9883d084e0e1442181d501ca270c06880df112639c45e381cd0a2a36141d48de492e725cc6ef4d8d80e6335c1b68adc92e721140168973030e0a0c6d98f0a9a6f11ac3ec878b0c4631dc1608d8c99d33144765497399d2211469b8975108e0e14141807307fe0fec49185a90b66236465187f31272335c50c83ed12e61f3c3ea8c830f0e19644294d3780f20a0c42281e91b1225d2674c0791233211443bc1b903970754702407f91b2282203cc60f108a01e44238813080625d203dc8470b460e14373881308061efc3e789351b4d01e62d8884500fe0764698883d0806061c2c9802d012e15b440986e7070a01e42138843052e259c0e580df112620f41418db300f62f1c0e6821d875225e20e5ce4b03960872213c9191079088e0dc826f17a9025e2018975108901ee03d8877045a088a03fc6e3079a34c441e840300fe109c74a407f880634c441e8187005a306c1c2807f00be025a48cc46b1d6d01fe37184030b263b84674407b80f601fa211c78b1a6d01f642387111b9501e63738403030e00b40208919084601e403e8427012d08760cf831f043901960fe8233060e0192488c60d12213c3e33f8f0e97132e244234a0d819a03b45064ee181423b82794c43f12ba111c6cc4f2795423ad26a8cd3b1aa131ce01f8c729e472e4c07e4f218b263a7a78dccef15422b0a78bc84506063a1a714cb711c5122d611b88b504793c5622183c9082d347611186f51a39277e41f8ddf107e34c47918f17107e277c78a8f1b1daa18342f9871d100a210c748831f03be0a5c28a80e11ce23bbc07288411cf61b34163c3850b2e3c841d4878d057a0b1c6e789aa9e4720fc072883f1e2a31ec3668f1713be210c0ef8f230f1a0bac41e83850b2e25b474c8e91107e277c78d8f259daa210c0ef8e789e4720fc4ef8843052e3c5428a831f1e363c7e76a8f1f05693c8641e83850842183474c878d0c4a0ad42f380bf12fe0d7c5ce4e99870a18344bc86f50dce)))) (q (q (q (ReplayFast.packedGroup 6 0x324422884308a1325e5b08c7d165636c2629c8a118ba314c516491597462faa357c83d0d5e119448a8b9c99230fec3424c5396761d5a627cc7d185d0e9641e85910a0a119462283a50ada2e72620cc3b15b130be5c68bfd147a35ac615ce2f18ba2e3a606cb2b17fa2fee5c68d6b17d728f45f4cc5d174b28b45c7cb3b13a11a3e3478693190525565f4895496532ca45c74b3d9652313a59cccf5171d2b6667a8c4e810b02145624a41810a227251ecc8d167927466468d929143323c59e4757991e364a3a2c04114151b2e37a86cb04c51b4e1378e9480ff01fc42343419882211a0c0c341030119863a288408c3f00446fc455b8e7633722abc591195912167658844855307bc1544457890a115a140c3ff050113d623384f486a30d446154433831227421a8c85d114108c60f4823104c50d2e2d883f70ab503260648844861319846e840e78be2039a130cb690611039e384865281931d5c05580c9038209cc1308d191ca9032606880ab04e60d4403e81df0aae14cc2fb8505107a16442358df5019224a43c584330f321f7c4878659139a1bf407280e712ea16a451786d30a76187c28a834a8fbf184c3078d8486a30d4471846fd8ff63cac75d461f907a11ac3c58a2f0dfa187c14b8bfa8da71f7c3f18a4086a302ac36d86d11caa1b2c36986d706a20efe0e08d1886a302ac69885f70ff619f472a8505107a1644235878b1bea03241a88ce1077e0f6c71b869f195528162828dea934710342d88c4292e71bfc3078e6e86a319741a8865292e320f41c18c528ab70e3421c855a914f1bec329487d9d4a110479440ab908a0384055428189420de20c0c18105011ace5b48b7d0cbe382a213c03f1d7d02ae21380ab108a1acc10dca05102638dc10d46b38156109c359884f902638c2359c4271bbe328c0558e310a2233cc236807b084e144442286cd12e901ee49c840f1922183c03d421b80fa210c3f985111a4a086a2c5c6e1114d109e42380ab037b21140ec805f05060d940e381c903790c265b88dda851b0a3435941bd908e016c4d686fc815702ac0de884507ee144418440ab908a02ac43e43678b263cba0f8c6f504de183456e40ab9bbe07c442280ab037a0d9c2c581bb9e7215bc2bb884f07f6211414889711a62164c213838500e60a0c28881d51a9e3acc709836d01be369c16e825500923c544528201040606ec2948e89195225fa427cca319ad162e1b38073108a02ac2c58265837209922c5cddf06ce0e140de83ff07f6236436683ed8a2221143f98ca3127230bc50c8cd711220fb470987d50dea18bc49a865901ce236c2c585b3109d0d9e0de81f101560d9c0de8511090730344224367908a304c0ea8291050614442c980df182a3cbc6d389ef030e015e0248eb913b6098c452891305ba0804101805683e302ac4228877113606f42c98ddf03e20fdc2d880e3150107c60de8ddf194607c464680ab090607544b28bb716d2311c5f989cf10be021456f88451796278c1418a3d16fa197c632836700e60fec66b836d1b12224456e8c37134607544b28bb7188e2fcc42f808501f629a45388d671a5a227456c8dd318aa315c5ad87810f06255c5088b61145625ca4d1ca5310ba34b444e8ad91ba6315462b8b5b0f021e0c16c8957142236745b0886b12e50d9e0de8ddf090628f4632865f16fa02ac14189e3070a328c0f88c8d03aa25945db87f30aa62da46238bf3139e217c042859315be2f2c5348a711ace34b444e8dd316b6255c5b08d3114a6157c66e899b1baa35847048bd717d62ff45968ba517f232645cd8b8516e2384459c89a3186e1c443ec8d4908d61e2c76c80c91dda0d9c0ea8f3510890d9e6c28cdb1d2a0d9c6c54b39939e315462b87810f060b645088d9d13252b6644e8dd316b6255c5b08b2b167233d45fe8f3517d633bc7304a3d8156075442281c11a5e037c6c0497383aa25945db8bf31b86266c6ea8d611c122f5c5f58bfd165a2e945fc8c9917362e145b88f351c2107c60f8889b908a21f62c98f2f10851f960e08efc83e306f43668745108a120c055859315be377c53487e512fa16c43da8a8103e2277c61147e596d2273c42f808514e2359c696889d1ba631941c28ca3108a0a5c3668965176e14cc5f985931796278c6988a530abe33744cd8dd516ea255c5b087e50c2607046748ea713be38442468f3f07863c845eb8beb17fa2cb443e8c371a6e11ac3c5835f1db121f61c28845052e1b344b28bb716d214cc62385931796184c0e08ce91d4e2df44ef8e11091a197c5b88f3f07863c845c28bd708322e6c5f586f30dda32645fe8ea517f233d45c68c968fcb0a0c1c28845052e07542c98cdb0832277c1e18de51d4e12323a2c80f1e0d120e0de88451d22120c66b8ca31c2d120e60d8f0c837b211475085050156211c0de83df9c0e21120decddf01560a0c422884703d2113c6ef8385037a02ac1418845108e07a45f989cf10be02142c98adf18362edc5348a711ace34b42418cdb1b160f0c1ef8845108e35fc037806b135a07a4141838519b6164c6c583c31136259c3fe8c010f1e0bac4b8887d0e8a31121efc8431dbe0f7a3a2c56d07511d067278d808907273c42f8a6914e2359c6968c1b176e02ac4228bf3010a2b7c0e083df108a211c228cc331add06f60558845108e381c6ef80ab0506) (ReplayFast.packedGroup 6 0x334c4c7885d15862b6c5ba8957156a0ffc1fd893908062fcc4b28c47185e0d645df83410d4a098423d853d19ba15c62b88ade87430fac41f8c7b1cad0b8e5db8bbf16c6178c17141d1907a165c1c28419043a25e4611847507420d8c0e845e39cba2fcc66343eb907e03441f586f5107e31ec40981d51b0a071c41f845b85061b2c78843eb907a0e143a08c1f107e2ea412acc7b1d22165c6ff8c23102623d4404880f07d60ffc66b88d90992116c12a43eb907a0e1449a8419083626ec10e83eb075509562cb81d51d66384c12a882704ce354c462868e875720f41c2868f0d2a1a3432c8621125a252c3be85e3075623fa60fc83f18f6184c4098eb3050620fc63d883d0b2e0e143a08b8f9bfe2244264861111b2184c7488c23102623d44218b8f053232b25c7c83d070a184c4488c0108b623dc3c685df183e12e23a0cba915be20fc63d88131012203c5db874116d2273c42f8aa119a6263c529885d15862b6c6ea8b7512ae2fcc632883f13c6311c61b884312ca075469f81c11e6a2df43598ab516c633741308bbf195637f462a8c57193e0b643c1844b175a21ac575826d9af22e3c1364d3f96d2273c42f8aa119a6263c529885d15862b6c6ea8b7512ae210c196883f1a6f31ec41e8597070a2fcc6328c47186e0a0c4b281d51d66362c457841b00de01ac43e89c3180223dc5ce8d3717962d846068c7d0d6634bc7224741975220fc63d883d0b2e0e1452988131012203c366841908360dac020887d0e82210c41f8c7b1012203c41e83850b2e1b3420d887d06d610640ef8297065a2ea452988130c26300447b81a1173a077c421829716d2273c42f8aa119a6263c42e8ac315b62b7c6ea8b75176e255c41f8bf318ca278c6238c3712ca35fc6a3803d00d62ad467b8cdd14d22dc45e1827d16c62e1c5958bbf171a37f45fe8d6b18ba324c62c8c4b18762c745e58d3784560aac722474183be2da44e7885f1542334c4c7885d15862b6c56f8dd516ea2edc4ab8843065a20fc1c28bf318ca278c6238c3712ca351c55a8cdd14d22f0c5b18b2b171a1d041308bbf1bfa2ff46b58c5d192631646258c3b1a2e2eb46bc827d1d1e3a3427c8913118a12223a0c1df1a5e07043a0421d907a0e1410e472f9e7a1cba1a8caa114a62174554883d06a221ac6924d35908a271c777839390820e4a695cbcb12ca325a692cd4d198634765508eb51a9a158467b4b8f8a522e3a112c1d5065a39a4112848e9a33045442085b1108a398c1818e5f052e3202124c1a11a3900f6196803d0492075410f456d9b8215b2674caa113c61cec5548ab5157a273c42f898f15860c746a58a2315d5337655089e30e762aa455e89cf19ba35346db85c11b4a378c5754ce1908e01ac0378dcf1bdd313e5508de7189d337639d8aa9139e2af46a68db70aba1aba377c813050a38b22b6c9e3139e2c6451186ee833f210c0cf826f0fd615b44e14cd3931e2902225c9f913ee2844225856a971f197c5c74187986e210c6fe8bad17fa345c6b58c3b174632740c3472f96e231f45c28bfd173637343974b9d83420104349821e8e971d2c5ce4cbf850a32b64f788ae80b3123c489805884ef0ff413b42e397962efc2fd82e28e5f2d8c68b8b2b0e5d2e3e5c08aa113ea25747478b8e993f30dc4218c4717fa35ac5968ba3147a28b44e88b3b193a30ec757427d9542273c2af8dc104f9028662380a099331a741e04c53908e0cec087832103d20c4a627c31d0aaa352a171cbd305c51cbe61d872e9447112477344519bc6288a13ec27d03fe1142515c84305220cb42af8a2b1857294c5c98de305d635425fdc5e50f16394a398cbf30e612fae6328c96844707541114b8f9b8215846b44b2f987a2cf44c58b2917d525ce1a181d505061f860268e39115e36144f781ad19fe080469547599a2e0ccc4c589148e5f2cf45948c2a8d6b075469346af94222baa340c32d1c76334a335cd9910fa1bb420d456d83c21d622b5c44d0ee9159e75a8d4d1456378c6d24451954235a47738a22878f259465543a5908e1fd469f4359979625941ac4099850602621c5cc3b145a2cf464e8b8e86b32d8435742e39c4a2d9c5fd4187947a32b20c2cc9910b903266e08f231ced02866b5898b014102be5e3826881432e34629409d9c6221147358e310156114433580a1013a21140648d471085028642388131ce902764228f0d108a03444228e3101561bfc22880c910860a5c33587e1015e16443978c4f0bee1fec35a83c70a0a0e2c1838c450d3e11d4232818702e2013c4b98c0105c61e3404e85050ff61a7c0278c450b5216cc0c3805f0dc217dc37f880b074a15b43c986810ace19640508a3a813b36d42b583591d821e7c79d8283030a0c6c04e40a181423bfa4b9c1c703920964482438b8c1e1b844b988c5190a0d541c58c831dde2e742ea8b2e8fc303246b2472f9c62114439787e0989f0f1c33587dd185238aa3f0c0ab1b6a1b32397c8451c62204c75046af9656313a340c83d0d5e1e1c39745678fc2159c429445183aa38c405584510a221fd464f867f1026032442185f71852386c2078ca507b61a04020824b197d331e4b28c2f96c637f45b38c2e985728f46154cad971e38ba655cb631bfa303264fc6cd08a2211471888130a2225d264cca1d1ded114642381df08a209cc6124451908e)) (q (ReplayFast.packedGroup 6 0x20fc124883d0f160e1463d8597053603740ef8ec5199e3cd46c287fd0dea1c44366841b178a240c2f38ed912e21784776849081ff146c41e85970f160e141d48d450e6e1ce43968461178a335c72d86f50de626ec40787df0b52232446184810d7624b206ec83d04920c8441f8c7b05360b345fd8bb713c6294c4e78a690abe0b9c56f802d04c22efc67486b3052e3b140ef8b6916fa358442f8aa119a6263c42e8ac315b62dd432f8e3d156a2fcc4c5863912ca32bc19a8c4716c637f45fe8c65165a2e3407f8321052e20f41248bfb1d8a077c63d878b045e0d7430981c701ba00ec73840ff97962c741998c5d192631646258c3d176a2e5c6bc827d14f629f47478e8d020603fc48b822485cf092441f8297107a31ec14d8ec50ffa277c3c5807103be0a0c35a81750dea1b340e842cd907a165c3c5838503820a140718d4503be1ce46b18902853720fc13dcc7b0806204c28d848284930924423800d107e35920c0c30103010926422883f001a09ec067829b0e2e067c34a8249058b210c14b8a08853709ec0068e23107d09ee422883f1086003434a824904ee21dc0064277907a165c34082771d22271c72142498d2a003441f80a39086204c3518e85108a0a6c0728dc6805b273c051400d908600b4659883f1a6220fc006856c83c316c432640dd8492087a006c00d1089029e14f8efa801b0034750802c801b20fc698800c81470d445c9833c801b210c196869501ba00b4148883f014e20fc00681dd03c239c2006c6951cba210c06e883f005a0a4406f8eef0146003442140a3858a30040e38bc70145029e60981d50506271c6a7827b03aa210c609832d1026029c06f8e71014727bc051427b84f620f41c286f10f1a029c48d863284f7354447f8eef1ce201cc7108eb8814f07541418d4f051a20f41c286f10b2e261442182910f1a0b9c47b891b1d46068434980bf1a820adc039827b014d028e13d884305060a34024826310ce0844138888b059a028c05342c5907a165c1c286f10f1a23dc1d586911a461d3206ec83f01a220fc34a8843005a0374148884703b20cb417f883d070a165c6b7811b1866252407181cd145e02fc738884305560b143aa40dd907e34c406e81d5005a0a0c6a78695107e146c4b2884318262f2c5b489cf10be2a84669898f14a621745618adb176e278c49f865f186e31944e38adf1baa2dd44ab838b14d228ac19e80e501be3bbc6048e71069e27bc7108bf300921cbc4158b7c867b2a844e78a5310ba2aa441e8eb510d61d02146c2ff067a0a321c5cbb716d2273c42f8aa119a6263c529885d15862b6c421883f005a03744e38adf1baa2dd44ab8c650d2a0a0c0ea8965179624fc61b8813001a2fcc40a89db0dde1acc79a8b6318fa2ad45958bfd19ba2ce41308a3d163a0e2a47fceef107a3452435c2c119ed03c64898b9c81bb31945db8b69139e217c5508cd3131e294c42e8ac315b6037456f8dd516ea255c34a8e5d17e6210c016883f127e197c61b8c1312ca0754141800d102a3ccc4578b7d0d663cd45b18ab5165633741308bbf1bfa2ff459c8a3d145a274459d8c5d15b230ec68b8bad17020a0c4f18e71009203c453d827d14d1205641f802d1086304c78846af82ea3c42006cc13069e003473840dd907e1a5472e80dd00e21d3a00fc01f058215843578b188e9f07541418a0f1d391abe52989cf1dd21aba3a0caa1139e294c42e8aa9107a0d447028eb48d2b21143a7468f88720e34740464d81c23bbc4d442e3976e2efc42382e31956204c5f945e3936e28fc6bb86cb06d23b8a0bac6130c1e0972016c83f1a6220fc0168175108e15b669a883c87d70da46bb4175908620fc0ba802d03d20a0c75583f70642211414b8a9318a63554079811718661ff42d88c011ac61e34175883d070a165c2038d1913760dac4b589b7085210ac77883a1918a19320bac845107e0344016883d1a6a20fa016c845107e0344016883f004f210c755883d0b2e0e14423829703be35bc6198c010506336c6c58847052e077c18d82830c8235bc619811b02320c8447b81a1173a08b411482430556347c0ba8ce1004d0d762cb83850506336c1178d8b173a240a016c845107e0e8406f802d019320f430f835c805b20fc068883f18f6032442183a107d615b41c285971bfe3a4428d807f184e1844140802d1e1515b663d8e91070a165c6ff8c2301be0a5c36684339a8201041d58c0103922f1c0f989b087571bc43c688f7075212e42ef87428743385c41f80d101923a4441f8c7b0a360fac2cb86f1070a261461185990fe609b463d851b1e3109b603f861107fe28340e889350b1216cc2d483aa819320fc068826c803f294c4e7855f154221745548abd107a278c1d08e8f1a2233dc6de801f01922c621d0c9cf0abe2a8442e8aa9157a15b2136c83d10860cb441f8c7b074201cc1ff83fb04da00f606f861f157e3a2477089c30a2a066c611848d007a20542198daf017e1d52136c83f18f60e841ff83fb11b21b3428d87f314a60fac5db8b69139e217c5508cd3131e21745618adb19d22dd44ab8ab5107e31ec2018bf312ca31944f18c37116e1acc5b18b2b0bc6315462b8dbf0f0228444358aeb04da1a360708ade84db210c62b8c5505b22df46238b6919ba09845df826d030d178e5db8ce90d662da44e7885f1542) (ReplayFast.packedGroup 6 0xa440e68c151cfa0ea403c848d112219340734649907e34c441f80890d2a030c42188470c921bbc035806f01be34ca324c0890d2a030c006883f03820a14324883d108e02ac28888df0d6e0fec76646b7908e144446f883f01561a147664693838234bc65f464980e222ba228c7d10f123352061c0c31e090f6614281c105fa03c219ec38504c605d436940c3907e34c40618bcb139e217c41f8a69030a34b45208b6917522b7c6e9869501562a845618dd516ea2fec5db895712ca2d84554859717e602244238a530abe11443598c7d17fa2cb4632898b0e221fcc19e80890d2a2ea456f80c3179620fc05589cf10be29a40c28aa115522fec2288bf312ca34b45618dd5176e1acc63e8bfd14822da46e98b7512ae2d84596898b18ca294c2af828303aa353c14181d5107e2fcc1ec8ab5157a34741308b1d165228f451689d11676317459e8c3b186a304c06f823119590cf662386f3163a0984793802d1d1e3a344f183f7067a1bd460682251869114614186950f16165c0448847038205fc22887110fe60da4321cec90c771e2c1c289030836179c4bc85e10c8618fc24887670e5625c2228c83f04a70e140ee417f8b2e0e1403983fb07fe248c1c540c3907e034406140f1915e3a1c035806f054d030e04486951752094c63288470fea146c5fd81d512ca244456f883f0f160e145f986810e2237d42fb8cd7064618ec1298bfb176e2ea456f89cf10be20fc53481851a5a022442386950d022a845618dd50d66294c2af878b1222075428d87f50e2237d42fb832313c600b41308bbf075629045b48dd316fa197c5ad895707362fcc5fe8b2d16e2335c4c58d61070a31944b282830b2e05fc02683d9188e0b8c3ac8c35175a0cb479a8d7919b60d7422889030832030c078463b803e311c0e880df046107460ea828319b6240c0e881a119fe1aba1ecc83f01be25ca191ccd7070a33641ec401f956a294c53489cf0abe278c2ad8abd17f62edc42f883f030a34b45208b691ba62df432f8b5b12ae3c6c6ea86b30736007c1308bbf07562ff459683230eb1094e3a980890d2a2ea442389110fea20fc3c58597070a094c4078809116e077476e83a30836179c6d687110bee265c3218e4687b31c24423848d12620f64631874514521ab4198824b173a088437a8902859b2444388878b0b2e0e14751846119ae1a4c44886490c761c945a5425384a6165c16688470a36094c67841dd850a0704457806b1c8a07740d48d630d6d1a066488680803f2a844f18a69003e20fa3a0c78b0bae27ca39cc90b0f8506a60ee81a88e5f2ff459686f386662452228c9e31d1e114235dcc1b1c2d1216422848503820c0c777883d039a119465a46a38a0a153423a8ca686c311541b045e392e212421b0c36b06c21242044c5e30d2a022441f80ab06a220f429988450d9a277c347469398463a5c246468f8d0a328c611848d11222ffa340c9111da10e8e41e823303fa32ec3c583a28c9b195c46289b71da5178e4228d55011220fc44d85e30c73210454988448bc7210c04485590adb20f4071808e8ac72f2c4b28bb08ab33854422408f811e20f2280c6fb0d4e32c223fcac91596156477c856318090fae5d68eae875725946fe439b92ca2d8a1b4c7711b41022604483519a6220fa18ec7e5108908c65e3803b1c4d078621b83ea8113022442281e1045f0a8c70041e1907a09245fd82491316311c41e81e10b2e3194422808916d2273c42f8aa119a6263c529885d15862b6c5548385176e0c946b781df1b3e3a4c61a87170ffa29a42af835116fa197c5ad895706d22fcc18e822f07fe0fec1c586f51c2508be12481e10112367c38b8e930ffa0da4422832503be0ab4157883d0b2e27bc11786f5046108be124883d0f160e1420c8903045e2e7218ecbcb12b6259455a8c97157a1acc18e82b9189d0e2e41e878b120624842eb8ea286d320f42cb878b070a1b9c2018cfb0c1e179c7638dad0736303c23383a31dda12521a8c089108a078419281df1b3e0ab41578e930ffa07044ad8cbf049220f442288b703821e2c5e781f106010cf641e878b070a179c7208903181e178479b894683c321141928841011203766868a0f055a3342044c83d0d2a165c06e8249108a022466786cd03c209e613c86f503be24f415682af1c72279213cc711107a1e2c1c285e7083639044818c0f0bc226dc23383a30f4a31820f0c845011220fc07ccabf009a0a0c772806f1391022e1af8ed6811321140ef869501ba09240f08311107a33642d883f70a36165c3c5838512de1c446fa87f313be12344ff847f05ce0a0c4be87a70f6a09e46d585e306d20224045849101f2140434741e1908a1a5406e81e106230a8c68342cd8622335a0f0cc65108a077c61a86cd0fe60b344ef8249107a1e2c1808bf314a633a45fd8bb70d662da45be8d61139e217c5508cd3131e21745618adb16ea197c71e898b188e278c55a896516c60b9c56f8cdd14d209845df8dfd16ce2e345fe8d6b18ba324c0f08c3b1a2e0c8e5d681039af209f4767810286031b9c30781d085cf0a0c038817503a21bd43738d26859b092441e88450382077c1428d630f160e1441f8e4f0536375c35b89e08537146c5c8883e83c3311c4c58c9a82072a845298ab515d620f41918df681bb211441e883f01ba31ec0f040dd852e))) (q (q (ReplayFast.packedGroup 6 0x3932040c83f003e31ec1b3401f908a20fc0408847001a0454420801f01fe202c40880d101c503fe00f800d022e3022071c01f049220f43a0801f0c1e00340408847022a21040878249107a022c21180e301fb1fb427a892c81c7007c201860f0dce0924053c3850b2e1e2c4bc4081908a20fc34a801f001a00b608b8b90803f0924422801f17f63c1200fca69003e25945e58bb70cbe273c42f8aa119a62da40068695049200b442281dd15be374c623898b01c6211c619808116fa2d6c4ab8b61107e04646eb82ad17e6263c0c28aa915863bd43598c7d17fa2cb46328c011a561cc461a826105d603fa040c84703aa30cc6bf81191bae0ab40c98d851ab22ad408d81dd15be0a0c4b28bf31796217c4c780a7034e278461a8201116a0114043808101fa278c4fb830915522b0c77a8abd10be334c5b48dd316ea255c534856717862faa071c69501c620fc016800d003e21140ee8adf050607545f987f30256046408d8c33060a0c2c6bf89ef1b0a01bc0568d1f0bf23194600888f020504ae00f89651796038c5db800d0d2a0924016884503ba2b7c4e7885f1542263c41f8a69030a2b0c6ea86b318fa2aa432f8b7d19a62da46e98b5b12ae2d844c58c4717e631943978b1d04c2034407fc1d5107a294c2af8d251e4e2af47478e8d156a244c0a38de081c709240168845107e1c443f9836901a21a54124802d108a0704141883d02fe165c321402d908a007c006828303aa00b408c8c33066e375c6c28011015a0aa2016c35114d2007c124883d17f625945e58bb703c2140c56f89cf10be2a844c78a5310ba2b0c6ea86b318fa197c6698b691ba62df45ad895716c22fcc5fe8b2d155200341ce8ab5157a1a5441f8df50f160e1463281d513160a341418ea108a2157c6928261163a2cbc59480e3147a35e451689d11676317459e8c3b186a304c19686af005a09245fd878b0d2a3a3c74684f901fe0892016cdc104fa35a44f18ac90aba16ec096812b01fe00b4158834683c3003441f81c104fe075412e803100de0a9c78b8c01107a1e3412941dd82c207460888113178e3ac2097c28304b9038e5e58b44803f211441f82490d2a007c33e800d022e1ea408787fb01a2022e201883d0f160c0200fc84501c6022c2fb800d003e1fec41f850315be30cc5f9869503be31946c280d102071bd45b4883f139e217c5348185001a2a844c78ac31dea2df46b08cd31ba62dd432f8e3d1866043c55a8aa9157a092441e8a53070a165c3c58bfb1bea07c42af8903176e335c6928da90bc2179c20d826107362efc1d58bfd165a040c2f0883d0f160c2c38883a309220d7c4b88ccb0e563bc47234103814230d43918bc506d2178a07fc6f5070a165c0f88cd712f1022e41f82ff003e0a8c0068c3302361a5412481df1c8a3a1c6008c810a2a20f43c683850b2e0ea46658d4508c2335c6c286f51206106c2f3808a81c7003400f82490d2a046461980ff0ff620fc0ef88b7197e0ab408182851ac60e142cb878b01c6240c18e8d4507521c8431d41039e2e20f207fc01f107e092407f8d29107903fe1c2878b03b9007e422883f01a2007a016c1d515922b2c23f812d025e055424085cd0826122200fc2cd0cbe2df44e7885f1542334c5b4850315be374c5ad898f0d2a20fc5348185158637546b08e3d108e092448887f517e6003408b883d14a60e142cb878b108a2fec2af8c65003e0b3432f8b7d139e217c5508cd316d2140c56f8dd316b6263c34a883f14d206145618dd51ac238f4124883d17f62aa45db8a530abe36a41cd8847001a319442287f517e600b430981c9038e0bbc55a8abd1a4a09845df83ab17fa2cb40f089e31316040c4228eef01fd040e61a8b39147a28b44e88b3b18ba2b6461d810307d500b634a883f108e20f4422824912221fd46fa8cd7005a2114006839c805b07543c583851b0a07c40e8401f988e0e8c4c583231bea278c66b802d16e209844b281d505060b8c00f833d186a04340858e3900de0cb44e180ff1ca21284611819b055624c41ed87450456087a07fc847122220f43c585970fea351407f873703da35220f0c78b0b2e0e14006811707ee16c41a581e1191231da1cec10b12e50b361248695073a21143a988450382211c3fa871106d220f4166859707f6190a1cec845107e09241ec883d070a1e2c0ee8844864717dc42387f10e22244441e83850b2e1e2c0ea8323093e0e743324503801a044442286950a0305843a74089908e1ce43de400d908a20fc34a800d0112211c72c44fd904e27da222c7490df62812006c83f01a20032073c8470fe20e1434786830c1a17a44ac88fd121e12443e787930df613fc1d6844510a5030e42386851d9a03b4347400d907a0e1441f80c3001a1a5405586490112211c28885331946039c03983fb07fe2244766880f101215bc14181d51d661b2c49a84fd03aa3cd441f44fd8dfa1404487446f94f629f427e846f0a0630142f34537939e156c6e189e31c3211ba171cb9f12ca0b8a073c0c3001a1a5441f80ab0112211c342883d070a164c07085f71946224403c88d9091a24c471988050a6e14e420c862501c628ba03cc5930942308403c8a80808f02ac70c870901ce1a8c02344fb870a164c62a8c5710fa19ac3c187811db6231427d849081cf02ac41e80e319b20e141fb859305fe) (ReplayFast.packedGroup 6 0x16a42d987f30ce62de437085990f861be43e688530d22115a03cc03700c604c463d88430cfe330419686ff0cfe1fcc60386e9049617dc71a80788157016c784808180be019e1418ea880c7211c06280af108e35544218753107a1e2c33880ab00ce37d4192830f0e2e0ab415782e500c60204249803f1c3902064238d551086019c01b8753107a020471b8144815f02ac4238273064a00fc11080af108e0316055827318663092057cd9f1d260ab4157822d044e018c0df80ae815707a44234037818a045c01b80ab0a363552055c0ab108100de42180c50daa1b6401b8847015621042088d1304e6077c2ed8132806f0314139851b108203a45dd80371849031606287fd00e61fcc42381e90c820abc141805b178e3aa2062c6db0daa03143de8753032e1b6c36a80c50f7a211c0d8803f0db61b5406280891086059c096818483632104207841111b1065e423883d018633cc420840f11b106160398283006e3aa2062c0ab10821b32058c0c501623baa0bfce8d1d1e109a0a2c78b0b1504ce2ee8c728157030c055400d801a211204ec09d0059003672c8285001a01cc4228e2c801b211472b88450dde017c0d8800c8263204c63d412d82220aca01bc1c9038e2cc45e38829006e33e2021c8411026010a04ec0c3013a210202acf3d11563822023c04700aa28b2061c273108a03a40618a0f178d030e5dd8bd4813f013404f407998522362016c84501562104016884700f20a6a055c00d010b088c422405580aa2742016c00d005a20fc0558e4a805b030c422800d0232046c0db802d020501666a682b900b100b60428845018620fc08a8079108200b2042c0c3001a211408c811b036e3c0404280c3112e076418b8845001a039e08c811b036e065c5fa8229131902160618845001a046408d81b70206030c08a8841107e01e442180e7108a19c40068119023606dc042812b98021e3c31940e78186211441f800d0232046c0db80e702070ab478040e7908a20f400680e38232046c0db8d728187211400681b9108a030c15682af1e020032061c3251a1a20fc03c884504f502ae00681b9108902166b9800c8103344c64c848c80f3003448c4059946639fa02acc5d039d011e6328a3c8087268c420401f801e187a006c00d008e043c1a8883d070a010c42380ab003e1a542c9800d022e383c7988dff11b1010e5db80e30cbe2df45b489cf10be20fc53481851a5a29040218351107a13e4529855f1b86266c56d8b5b008e00340848adf1baa358471e810d01561a54423884502162f1c00f81330262164c02a87f1070a0e8c61b8c4718ca01940fe823312ba39745f985650d660f1c5df8261028a1a8c4f1899313f2378c0ea861f00b22fbc1774055801a007c0238043107e211c422806505220bfc698883d08ca015451a8c811239010e0218847001a043c0234043908a011c006804300ab07240e382ee808720fc040884301a21a540558e5d001a010c02a829913de3ac2021c695107a0e140558e5d001a30043c6804301ca07946c286f500f2007c34a85931cd901e634a801f107a0e140558e5d0b2601e475986d280f3184c6e54047908a1d4c41e883f025601e402381d912ce0a5c18f800d112630cc0e680ab06ba1a5203cc83f008e02ac00f86950d9a277c299868f1e19011e4228f0501c6197c5be8b69003e154c4e7885f156a021441f8a69030a34b478d8adb16b602ac42387f50d2a003408b88450ea6294c3408c3701862b7c6ea8d611c7a011c1fd80e7101e20242bb856f18da078462385330bee328c37e817f1122315c6f888fd088a194a023c0e30cbe2df45b4801f0aa6273c42f8ab5010a20fc53481851a5a3c6c56d8b5b01862b7c6ea8d611c7a1a5442380ab108a1d4c3408c3714a6157c72e8bf30d0a1aec3308c65176e1acc0738809020638441308bbf044a02ac34a80e3108e39745f989cf10be20fc53481851a5a3c6c0618adf1baa007c3fa86bb176e1acc0068117108a1d4c529855f0cc21a044218c370cbe2df45b48553156a021456d8b5b1ac238f4342859318ca039c40481031c2209845df83ab17fa0e6c595893f1946011c59c889113c628f403c8a2d11b2123449889d11c6617a459d87cf18ba11bc56c8c3b07d635e45a38a11025a261a112cc470a6613ec1e341e1803e02ac42387f5001a045c636869507fe0fec071868110860e142c982910bee328c46c8f2b0dfa335c44889311c661a2c5b285e90f9e1d2c2488355114e13fa0bfc0e3003e273c2af869507ee278c2ad8e1104c22da45b88b9f0156319403988471cba2fcc55a8593078e2f040ea828305c635e41b68175079a099c3ee875b168e155c27e412d8f0e1ddc27b865b1d05040e0558695003e003408b89cf1b86156c29b8a7b14fa278c21d89830b62154471f40e781561a5400f800d022e237c76640c38d2a02ac00f80c307f60ffc2bd8ecc818720fc05588470fea1a54071801f001a045c299868f01861c742b9880f10123cac63686fd01cd02ae00f8695015620fa071c845107e04ac0718e4f0d25038e07181030ea620f409586e7108222dc14b8385003e164c0068117038220fc18184850906073436b836082571d4c421801f0ad9040e07181150019038e040884301c6003407fc0430d25038e423801f001a045c34a881301c6057c00640e39dde)) (q (ReplayFast.packedGroup 6 0x11fc25e8a8288ff035c25d8a6e81af12dc06b8a5a879f13b4082847e8653129438a84c908f2118c194437189860f3c1b844118822127a242c41113ce12144f444b7882212dc4d245678fb62d022afcbdb17e112ce57884b28ab72bcc259408381062a3a2abc0831519127e4f384b688232d3420889c080c3018453b445780c229d2041c061010629e2213c49f14b901862ab845710fe218c0308427144d155e24f8a608a73127c52f453797c614ce5e68513977214365d58503972a13fe5bf84fd96d613ee0cb84fb09fa2ccc4128b4289fb285c5a844fb942a2d7a259cb03096512b658084ac89472bfc251446f95f612820cbc4f7032e13ec57c846f161113ee2e28b1689ef2b8c27acacd09d72adc272caa309c32a5425fca7f097b29ac25dc0d714ad12de4fe848481af26d442a80d71491036e4a880da896b253c06d44b391622c7c2378b10895b227c58d846f161d128e4448b1508de2c32250c881144211bc585449f893e21ec0308860893f035c526448590ae035c52540db907226743508835103620c406d44598e36118c2898a368323138c0c8428985121b2413141b5907a139c0da402d9082204c22c4023907a008c01644458b961b0c387436f8bfe0dba124c291049109d626182748303060441e417f8b8205fa0d8c4c90361089e2648226847308fc43882388123024404a435d8e3e0d72112c703044910f625d883c887717fc40f416382c62102030c85900c2280430189f713f2280c21e89e313ce274c21d89b280c3121422289e3093e1214030843b13aa26f441c899d0d4220d440d80db10c9127e4e789d30c1210ea1ebcbdf07ae2f82244c8410afe23ac2c1448794f613ac53e427d84fa210a1bac4930c220e541ba418589c6061206dc0db12c5111622289ea890b11144f6448381a60364414407580ea044c4d3447f89e6041c24885c1091d11be583817d16091166206857c82fb16e40be8840824f04a4093848a880b11f426b408388b211bc2028699084e020a237c0d714a111665328a630cc6109c512886310fe115e06b8a4e884f216c22b844513e2109c4ee4457940e220c222c42713b2275c410843b882226fa213c9c5082321244d089910d561b7c34d80db92be0e644b040d781b6035c25143f588fa16bc2a243f388fa16bc12942bf870a1b9c48142998532066c15f41b586fe12fa0c8c47309b903be28a81b50332064201ac3c90a7500ce1f983f5091900b608380ee803f130c00f80350065007e00f802d0271103e06a883c82df166c0b7883c87e3034c422415182a2123a1f4c6c50d8e12421f3c5190a2e26021f2c94b0ecd0eee420859707750f5e36086bd09210eee420849907ee16d449b43b98bae1764421877a876f17b41a5877487670f4c2a143a9908212642c343a38bee1e7449443738b7a0f5c29082cc86e30ef413a436f901e207a048c86f01210a7623e829c861b0a8c186436786b612421b0c76d0ed6214a1aec49708f208aa1adc0af000e189a1a8c5ed015e0d2e3af890d0ec50ca6286845885731fec15c43238922231430685d30c590c7624c85ab09ca137a185c4e509d2214a184c655119e194a180c6350c7a18aa172c6bf10a50b8e23e875c85af1494291848c859b1fcc15cc47d0a790ace1fe84188563016424642a989ae239c26c429d8fe61e7429e85210a3e236424685f30eb90a6e41e828d08be119424684910c2a174c314428d907a12dc47384b484fb17943eb873c84f723640ca42758d1214841fe83ba84cf12b4259818a84a7146c3f9853c845b146c1164249852e0a740ca88468467124446285eb0ca508b63fa853c84571324289845f08b108a623c84d6844f125c0d842258bfe20343cc87ef103d088642387cf0fd2078642387c5120e1f020dfc0e9108106c623c871f08b1068e19d830c832f1bdc59241958fe217dc3ae412f8ce619ec097418b89c2233c26f418588e6137a0c0c4e308ca12f20bfc5e10ede182a0bbc1d7048a068c11e40d7948e035c005c83d093900260058833001105c6005882f0011059e005882d001105160058823001104ce40e800a8263205c005412d9006002a063c801001503163d0800a81631c3400540078c0e001a057c605000d02ae3008006813f17f400340038b9e000a04ec5c90005026e2e380028133170c0014089890e001a040c3f1000d01e61f4800680db0f9c003406387ca001a02cc3b9000501561db800280a70ecc001405186e6000a023c3710005010e1b78002800b001c1ad80048003062c0004037818e0012016c0530009007e0288004801b211441f802d1c621d4c0318c7b0a3620f4098800d0fe60204070801f00b63c2200fc0890d0e1a24721400d80c6027401b8753107a210c0b8800d01c2351c06f8e8b13320604420851b102605dc021801f00be0a0c02688291ca2270c6fd809f016201e40ca88bf065a02ec16b886900d9003606280e103aa0274550875314a621cc4c789e30e762b0c56f8dd515662ad4637883d18f600dc031813114d2383402c8b5700be337c04d8843013237240558c3700f22f2c00681b904e900365b48e29015e2edc73c817f12ca015447d819d1b8231f46d2800d16ce35a45be8d7916e60ca45d68b970ac6255402340c580c604c403180370ea620f44e388e8808f2ce46208046815f20f428d8c430c1e) (ReplayFast.packedGroup 6 0x87a27ec0d909f90de6567846e847f100430d8378813f08f443a823e800f027c003863a8e1b26cc243883d020a2e4c24f4703908205e403883768def0a5c19085c683ef07dc12e4411882226ca2e3c84305d6171a379c203047d147608a851c882310441a48cbc8723185c1c846e98ec624043b246df81b2034c0f943dd8b7a0f7213ac04f04e91b661ca86d8862b0d0c18a46d9880230b2366c8410b261222364c8410a221222363c4a116f5075e0eb848a846f08d44568236816b02d415a44a195ea128206dcaf501b511be57a846e895b2bd4256455b95ea156a259caf5096500be14181d5009a229401789128c9b0134326445988ee11621f3c61707cd1b1613781d504d11b0e190833703d2045418c44dd871e137219cc7ff06721d7a2e7c5cf11ae173229bc75d12121d7a158c505108216bc15888dd0a6d1b0662c8c5b131630dc272429598aa315c3c1829489b70e3c27384da827b04f409c85a70082106235fc8410a361a8a222c0cd0312125c23084770d751106232854d09c61252167c4410889018616780610d7a29c2030c06115111af653d8a7d112a299a14acc55052a315a35dc4530b711ae630a86b789522102357c5af0d5701c442046a3908216bc25489b88183185c06041e3908e078c63446a1878a282a34dc28f0d3301c412e40fb94aa1a3c41e8a85150e03ec5338a1e8d2b1ff419b875c8d271fcc2858c4518e21512319c3970c650b9635c82e48d2320f42718467146118ce2de8404827f04f4436813e8947004400b8829034e09fc11a44a1894627ea167c0611515036e50d82cf01b625a42504625831a189229cc0e90c65126e42085b50a710e4624d83908bc7178c42343b98baa0ee2275c53710810b863cf82e086eb0df41ba429585b613aa077c29503ce06b40774327864e1e9c189468f89c22962341c847135a0c3a340c4030cf716bc28d856c8ccb0e5c26b46638156124226ec4e709b900a60148094893f11fc24f897701f6299a242c4e70909198665b8b3a8ca7210424c85af0b09150e38283970c9d15062a188e10a8119360bc80928b530ff41e185091949054659d8c310b51053e0a781508c97076419d89aa8c931c44607876486f30e5424d837886eb126c1ba44eb85b2123c3c084ea8b2b16543c488188c8717e411c41af8bf206bc31dc76711c61d82319c84101a620f42cb8488849b14a4126848e8c5b013c02683f289d714a4248416b809e0fca09bc7d90f9102ce059816b026d0fbe3ce8194856321042d784ea80a301441f782b0820f1fcc3de410594f629f40828107091d0c560268234806f04dc01b813a824b211c18a82af024a26b218ac847064a0c5418b811903c504960f181248bbb0c842ee462980e201cc4dd462588a6305a2b3c8410806204c244453987ee26ea270c9690a7111be167846e80c325a403044bd92d2036c25e44bf92d2036c25f419781b60b3c4b4819681af036c4b480d6896f036c4b484e115c9127e4b480db093d11fe4b480db08fd10464b480db096d0d264b480db08210cfe0418ab0850f24942b34183867e0bec14381830691187e0d682348c2b1274305c83d0afd182641e81b506fe139c66446078922303c2f687628087145c28c85af08fa027424684ff00861012302c6770cf212322f1c7f30fae178a2abc3970f3a192a25ac7f308fa151222bc0db12d211fc4bb8486884f24ec59f894d084d102e29f88ed0a790e1e14786ff115d020e4b48557070e299c50e840b01050e1e22b808281b7036c1c384b4884f32e4426440b884e01821c8c40b07223082301c48714a902ae05587648b0710e41c085830c03234420d45ff8bee1da22fec83d0f1611ac14643a7874e1362055c0ab0eb917ae27184710315178e3888a288bbb0ce418c4181907a138c23281811196290a242c4e309210ece46289cd0765104620886030909093e5ef824f17c117662398765076a137a2ddc40508fa16ea2e8ca7b09e629f22e7c47109be0ec42a345cd88e215141d884de8b9701b424845c9817a04da1f4cbdf07d22f822e3c0bd057517161d383e30695170e53d84ed14f916ee1aa84de8b7328dc24641ab835620ea2d9c8c5092217ac32a45a9987e31d2128c251091d097e13188a904bd166e24b849b0919162e1cb83a286ef2104446816281830ddc060458788e215342a2408987c602242a24583870210e420f457f81aa21122bec847022a31a21eec47d07ba1fec29e456d8b2e14ca29bc591075114ce24c85888a27211c19d86408a1b12a406a89b8886f211c19d8940886b0f4c21b84348a071e74202416f82de059451f44ff894e129424644fd81a6122a27dc0e101a220f42c8849d137513de1e9854f18210d1619d83450f7913d607080d1107a12744bd4125908e0c9408d831282470494091848a88a71c6438d848c813b026c229875c8007000c04e875c89d7210424c85910b09139661c8c4888df11bc59a44bd897a2ae224fc49f152d035e06b8a6c8943128429b8bf68943065c2998be6832f065c2898bd0832f065c2868bbc832f065c2818bae832f065c27f8b98832f065c27e8b82832f13942508b21032e2cda272c4fb16dd128627284a109ee2bf2272c4e109ea2b9a270c4bf09d62b4225fc4bd09ca2aea25ec4bd09c22a9a25ec49f097e2a6225dc5150be6195430e85d0893f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b405547158ac2330c1e74709978e1cf2380c17d0d5e0dda370c5ed0ed1198e5508ab51b2e31bc331443b8e021fe42df843a8c93335c36640ab8eca02ac04484908c87278c3ba45b39082164c2018800808720f40218843052e0f2e175850885bf23141e5409d8b5e1414147407983d20272021c8451e1a01e4422804305be0abc1568dd68b171c242c54043927a010a2b4c39517fd144e2fc85f715ed0cc64628722813b0a0c40d404380f2010c04dc2730ef1010e42280790f3e20f42d9847d0662010c38887f30eca38542d78ce707e6146c404880f096a265c0368649070216ec2bb88208087010c422879f0b6616e42ed8512808721143cf80790b6620f4198847d0de2026c38887f3013a38542d7804319ce0fcc25a806d0c920e042b485ba813721143cf85b303d2172c04d85130b73385441e456989fe15a44c2433183d21f5c19885cb186604642fc883b1bad16ce42285b318660cdc68445b3908a01e419b87151bae0464684454d8e0a16c427b8547918a30741c6890e8a7f07642be4079908a01e4786445d8712284a1e5c38f0ca10a3e238854d0fdd081e46285b3071e23f2040c4ff0b7101e640e8403108a01e430781df127a0ab415782df0102100c0ef860f199a204c21b4081867635644098b79051e01340fd8bce80f3207420188450f3e16bc2a383e9181611f43ef81e9064a144c38b82ad055e0b7c0ff807907960f1422e407981020fa40f487df08fa302c2d784030dc2179403c8283179e1a5c29f82070c2e344c1e0881f091a190c3938a368103117428c86a1009e0a0c04047278e4e1d8a289c3e903d216bc2e585131b3e17e428c8c3310760a0c411445d88fa16bc27f86170b76344c246845d0921144e27f85128a8f20742d78403108a20f445d8da31026146c286453f894e077c23e85af09fe344c350804f01032f3c0fd8207103d01e604080790a7e151c3fe811706251f7e3eb87de90470c940f4847d0b960c5c68685f90ffa046429e8bcf009e081c11e48218ad2234a3bacab51542299c52a89cf0822287c3ba481f8ffa207c34a47758e1a2a943ba481f8bf214f4027823c903b20f42ac481b867633b2198c3310fae343240cc1150fed205e27f848d072a16bc202445d88ba28da0fdc1fb040e08ea2e5c6410ffa11f429b45138c82144c3fe85af080a11f42dd83951832344c2e547db88fa02aa1f4c47d0fb507fe1f481fe902b210428885930acd200e239875e9003210428287ff8b5e26ea3fbc1d911451fbe2a388d70b0d1fb668584268fd3367c45e8e028f9322f4187477586f2157466187c913f227dc50880a90b82369224dc59309351d861a48a1e8cc737643b08ad3180617043ba44e5987a312c62f8b3b065e2ecc42686631646316462d893f186a13923f2cb69170d1f7e3888c788fb71fec2fb85368f2731643c944bf954211be25f83791afa11ba39cc3fb0e711f2652a883d06f211bc2b083cf879e29ea24ac469092911160c7851f088912ce2598b268ab7156c5aa477789662d52030c061153912b657784ac8edb100c0f4876c8def100c3b646d98eee210221ec43d1079185e30b86d88d870a4c361462581da1892375c6f710850b3e37582ce85630ac442046678a320f6c2d782b8896f199c51d446f896e11ba3e2c59d0b1e0d82205c7fb0b5e102a3e0c5af0a0a16222dbc7f70b6d1de60f48ddc8e1f2b4c387443f98aa315c3bf8c5712ba10fc3bc89948b930c842e447a58f4a21023d4cb3b0f251e960908702881711f420540fb81f62a6a3d0c1e90eb51e662d788da8a8723142a14793865e2c8c6c8899f1692363c426435f8bbe195c317435391aa1a7a183c35f06a613620ffc30703fe0b04303478985b20af23b6c073050620da386c9cf14aa1db460185c10e19155e2f9855686af0d5c20c477b95da12b23bbc5af1a26236a30fc337091622e430f47758ba233f23b6c9cf14aa20f4601849f0b8628421e7c3cf14f91d9e09c8885027516d62da86648ec336ec5698c03198604123adc28300e220da331c99f1b1d13b653d8a7d020a14bc27642f599ea323c17a44a189422aac5748d7a884f2ba425042f5989a317459d84268543210c19080bd05ea0a8415a45d98bb2198a3acc5f904691d562d785ea887b138c233843c8e2b07bc67f438997822f4c75640c187120302284c7151085141e2838509091916de2db843a8ea7118466b474f9082146c32947498a3e1d1623b8a368e7b01c46bf41a383d2068a39dc8411aae1b3239cc5190e710dfe41e84e706fe12e21f4c8e507d10d5e1ab841c8e730f6c35041658b4e05944dd45cb8b9a0fd405585cb0a790fa60ff82c108e909365ef8be1049e09341f444f3878a2512276c4ed09e6124223acc0f0ece251c2f6847509210ec61418c94874f0ec41d347238e46124239bc40106f6106234dc6ff0d351cbe3c084908d83311c62586c08e1b2a44386449f952226cc24f40db974e26cc54880da88af2a444d98456897b26cc54884bc897f26cc54884be832f2e9c54889b315ea065a06bc9b301ad12de4d98a91096d11fe4d9847e869326cc1a4433f95220cfa041ca9101062a7a391c5ed183a2334328472199ae31aa34cc2850d311c660398071147d1c5605e83210569109e6508287084d1c3e5a784a08c3702f469c451d908e1474563421f9226) (ReplayFast.packedGroup 6 0x117e246845f0e890a8623e85228347005c0078013108e26b40d14199980a160a00ac843002a066415044f38a4213ca25bc6f11a41107e3f8883e868f1e2c63b432b8d160af2138c8c5121e1e741c78c1c82db0cac0b68271068d0906151824084d300540098dc48413083410482b484830454683422b8c02107a0b8c4db11c213720b3c28500e2077c134414588ee08aa004c17102ce05140048c05096d006e00d81a504811286236893883cf0a0c0f3825c886b16f421a4239847a08e402787fd0a7910d61cb870508690f9653384871ded0d96561877a85f720c425c425f8dea097a17bc2f705f621421b0c36107c904de3888136805b20f40168d3081f72b5c4118ac0805b198c01689e3069203ec250884d14aa299c50f8c030032174442d859308060d940b0870d895220021b2c02d13c60d2407d84a114ce295450f870d108a30cc14181e906c91ade2fc86488cc700b44f1834901f6128452a8ddf14ce287c386805f108a10be6198d7e805b046c08c885d021e00b442684a90b7a0fdc2c98e62805b045456f84270cc61e7408a85bd0d6e045c016842f1079198e52a883d03d20a0c422882f139e10443478663143e34c4533442f908a16f423e81e90c821ff429e842f01a2101235bc1150d6d18ce3ce8632834f0a2c02681a7106d21962088a1e8e7f397c39f46238b260f343f3862290c71b9c3078ef890c307a457b485f880635d242ec84510ba036441e485d9b9e0ab4422485b954204540878aa915be2ad455e84271b7a2b4a42cc9970839213608a8840905f2f1c43c48218ef63bca250c115021e2b7c25046e38dc60ff441048258f3e002a40ccd9500763092299c5af0a65200e0f4851288e3070442241a3908e048c0d1444188e211023fbcc0f0ed11fa66078e46861b0c3442347d3908e291423e86488a7f14fc42346f38346211a1c6c38d0de515262488d8307aa15223d1c7a310790ae62468d0f05711f2623384c08f870c7c46044f9972613e46dc81048f37378c4fa47898f3e3a1a2fec83d0b2217f2244c48d1122129a005ce87001507de070882510810676421819d0f11000e0f6885510820a140e08d890f761ed42448597107a07dc035806f135a1eb439f8e870f3e000c08787bb0f6a1eb40f68855038221041428d890912165c41e873f03ee01ac03789ad1d0e1e7c001833b1a11000e42083f308fa015400182de8e8b166c3a2424183b2244c120430d866e0c323cccdcf055a19022a2c54500da14f23cbc0bf017a0a32097c071025d1e5641e83850bf91dd63c188028cd319a42788794876713dc62283b30e45173e0938318849f0f5c294824e85733414672421f85720f543fd847d0b9e16ec2488c0f0bde1da201bc037043d1ce646c87268de7197448746ad8382254a0bdc17d02f6140a172c3d505ca1ab2362c8470f920c4a337c7fd066e11ec4a346498ffa0cdc29b449f8b5e0ea2129c09f047a013c2d8825288af115c24f883c8c3737cc423461987320e5c0bc808c8bbb0a0c36240cd819a1bca2dbc10f0bb90b7e3cc884083fb07f416f45698c92210229cc297108914c63898796894f129c2b4449b89362102292c7e9108d139640c884687a31fdc42343b98f3616da1a2c4e507d106c625281b0851319bc39c42578dea0a22127c24f17bd006600d801902090076010801d020901d6409846d068900ee01d8845038e334402580748077096421b88410c2600ec38e871f04ae1a243ba846c84af2134420803b0e3a095c42281c9038e210440984890e22210c486871f0e3a0bbc6a387c30a62169c42183b9108212641ba82d70fa50ee641e882f0c35095e292885a8077210442281c904ae096430983d10d0e1e5c64385f30c322d9442183b917ba00ec020892710790f46420861307a2149442c43d190822114409884d0a722f1c26187988077210c175803b017a270c1e8485b8c2621663ba82d6909b100c42043d18d0e03b40c6818f0be61ea45b283b910da0ad21dec3bd07a11e8e2cb884c8f2b1e543d148578b4e165c0b1425190821444324424f97c2093c128485583821a6220ec593083610741c083c9181d00e601c8cf88c1320f42cb84990c11213641e84990d2121264f789a6907f14443ec8a28907311841134837802e004445c833b046920d606a86b68a87183c2a1439187220d742464833908e142c3f981e08a471e7429b41b18a4606c209bc511026d20c61b58484905f00ec27e47a991b212342368618816b210c17580b51085118e288848d08a6118c04046f388f202021f4cc47187a312c3608c5f0f510c563ce83e883f307e437941ad835a0c523ccc4ff0f3120b641e8499030113061c2878b098120ae0318c1090531c5c14b8a2887a30f4450547978be6305a082c105107a121a083c8470a36041a32dc65b0f2e19421c1c38319950d1616b83448e37211c46c871a904b100c27a4823821e2ad23efc6730fbd20861e288c6903b373c0f1453b98fe14ea40dcda506f11c6e3f889ca84fb210c3c584610e3609f2206c40d0a0a1fe62d884fa8fdf046c58940bb8176123a3bccad309591dd627f85688ec710443b1454d8c1e14142a644bd897e12f42a983788ec71a3c6e843778e221c9a198c47d0b7602ae29e80ab0a8904a62e185d1066101a6420812900d20dda393c7f308fa0b3425a85bb0157)) (q (ReplayFast.packedGroup 6 0xf0c2b2869f188a013c212817d0049025e6ef80970056249c1e188430f16183c3738f030806164c0a686ce812f211414b84031ae213d2015c4031bbe331404b8843108a377c20185051bea053439a8e4f01ca13ec206817d005512de5e5896516c10d5e37884b706ad1a3e0358f1c883f211c388841e88a7114c3a645d59af22e5a1c4c38917f10646372819089ab10d407d8820896f12dc2ea8cd687c31f743368696829b2114068868f08060754709826f0dea0fdc141807310960f8442383991e161fcc28884d502991a8642387111262107a347c4d5108a0f84423851109f50ece3f983b287c31a84347840305063acc0448843108a3af41f046a1908a1a462c9866e8ce71414339468f8a0a135427d88448d03151424846738a9e20ac76d45919bce1642337c5191e59097e373825e89731e1c25c40359b0600d22eccd79178100d601a84908b9f370c3f644f99b8613e41f14509902607da21fc95d087e3b6a20ec76b180a1072000c2eb108e0a5c5c480010a1116de423833705460c5a2c6ca39091514c638885311c91011e533804701ae16322c4c589108116460a986c68a2b2a842aa43838e5230d20b5c83d0f161a4424283830921025642380eb1082036441e88130e9e036441e80eb0b2e2102048c09102d602520a5c62d011905260a4814b0119105e03880730751018e20b80630a810b1e163883c876b12643aa42c78b2220b20c6c18d1bbe0634698866f0b9e06341da85b70bb23b5430685f30e3a20144218e91063e077c14b851501c239c428c80e5108239ec04482c68cdf0634072818d0b6e31ec04485cf076a210c0ef866f0f1a0bac41e83850b2e25b474c8e91031a0ed42ec8f248cdf06341da8843052e16dc28a831f1e3e17663da87bb18f6175e04484f48b9f06341da8d648b6f063478943b596da037c0c6418f8a8a32ea0c6c79d0c1a17cc002818d108216ac25487f30e3a1e742f9847d0ed221042d7851b0c1a022426f89b9076a1ed42f48491199e15120c6c115031a16ac2eb81eb108506362d580ed031a063c3d482a30a2a1cf40f4833703920c942e745ab8be61c742d2c79d05c71fcc17144eb9082144427541db8fe60a820ebc1db03ad16561fc8dc117260f3a28cc49d107a20d228bc5191081117e42088310a2e0b7a1c4cbcb07110f9671e8ec308bd04061be83e514a9011e53380468097012c0ed810082430484325402980de00a22c6cdc30c060f8a253c4a508b10d8e3af87750e5d014e0298363094d0df61be8dd11b2e1af4432458981121b222c1c5a50b3e214a2aacde70d8e109c2aa45318fae007c67345198b2e0ea2283c17d047513ce1a684a689c316843ca44dd8dfe160a259c3fd0d4112b627e8844894f16bc29e4497957a1de21a4c3491ba2365c35e8760808f011c5388d9707ca29543b0433f907a294c243876280930cfc024445f97422d7222bcad50959109e56a842680c30184556443580c22aba041c0610105104622b8a7287f3115c55243e388ae2aaa1bec4110d1d0dd620884e086930d2434742398f1a1e7c51a409f813e08e21b2c50708bd0d4e19d8802869b146428b881685771e6442340cd831e0332149c8130d0109f624c85ab0b1a1622134c71f0575051624b8144844f0fe421a41fd90be2102010c1d5004107ae0ec87c283231f8c2ca403983b600e20bdc2930b6d001600281fc8013111c004415d83d609a2093c67909e5005600880148247184425340698e2220ca024c89d06ca12ca023c34909c1007e00f8047108a012433b86790f6a01a427f8613094e035436c406980d206fc5e340498f761ed433c8677025e0b7a023c047108205f43dd87b5009202244dc4049808e210433c867709fd011e00f815d0ab100ce1a983b2803f011c03880470066132441e87ad0f721eec33981ed0506097413e8845052e07240e38bc7024e125c00f80491d55007e16e8321191605ec337817d06ba089c3198839017e3ae400f812282f71b0c6a380778f3a0cc2024c0330ce6011c02484c9108a016c3844049907a011c019867303da04542cb84c9108a02246a080411c4e1cf2023c83d0f761ed433c8677108202246784033907a1eec3da86790cee1374302883d06fa19e44488845092619cc33b81ed06ea011c1a6803307c62112019ccd700661d6c141873d1d7a049c63d82830de201dc42280e919a2389c02480410f3a05ec40c819110ae209c20b44dd9082308c72d43e381d219cc0f6828300b620ba1bac83d06e90d563ce84dc857711e41f74229845211e426f83550bb108ee3ce84db030a1242059c03f064a0464059408981122112091cdaf0575022647c840303b23a6c37a80731afe184c14188b70eda0fec1ff88d90a361fcc31685af08fa1e7441b8cd70be61d7434a87690546022423e83fb07fe23643ce87f300e6100c6bf862d106e335c2f9875d05461a540e481c70c260764411812300f22f24298408987e615141f1808903fa1a9c4bf8c0f047608d41c28203040220f416488868a6324c42984837899234f45e343e38f3a0fd42a282710b9a0f8c27f85f30ed120c63ce881690333bfc433817d0a05008613988188037008400d4823880607a40398e9b1afe081410181c918a2387418c45318a62210a3a2c92d13121952331c07100e62a02300c58511ba26ea2c1c60f040d) (ReplayFast.packedGroup 6 0x1841f681011586156c5ad89571552299c046884115be048c3bd80af01b61e740968a5510ca19d414e40af811a21042d78123107a165c1e5849907f60d1404688410b5e20f424c83850b2e0f2c4228843065a0a441c684db0cba0e3c273837f036a0eb43c78239017e105415a8613015d0e360468841107a165c3298809101e0a4c1e583fb0b5e0ed4091879d08fa1fcc25a88d90a8a120424881d505063acc2f686cb0c261a5c3b443458f3a1ce214ecb6916fa35841308841024630dc3ce85190fe621042d7847d0a8a311c63288db0b761c9c409895d0f6623645f986670719093e23e879d049d04b642085af0b2e0f2c24c83fb0e71036e4208843065a0a442e382d5135e16bc091879d08fa1fcc2a2851909fa16ec2e684c30922236437040af83423482046c84501aa036c2d781231542273c0808aa9156a2af44228bb70cbe2df45b4837500c20fb4561855b16b6255c61b8a67107a294c2438293093221946e08bf308ae1acc04680db107a04b44078809015d04b641e80db024619ec1fd812d108a0fa2096c269011223641a0408d979625942068c7d16562ff40968c6507d2311c14e86330a0635ac027828307321cbc046424f8cce09ea096c83d052619ec75981c7141e3342057c7f509320ed41c285af02461e741f9847d0bee12d41aa866711b20c743b483d503161204096849109d230141ad80af095e18bc3068080832b20f41eb824f06fe1e3c69d40db908a0354422834516d22df44e78375154201840808ac315c21dec6b08ab5176e197c1f6855b16b6255c61b88431552299c41e8a53090e21946e0855504c22dc45df80db176e2a844e7810115522b8441e848714ce294c432855504c22efc55a8dc1108a0d141ba806115861dec359865f16fa2da41f6855b16b6255c3fa8c650c2a0fa4623879d08fa0f742fb8355032a3b044f187b30d7a35e43728bf30dae201c40686d1047e195438a827a81b72f2c25b85fb12ca2f4c5b38e250e52311c23e8d6b1746319430a863306aa278c35e8d79172e255461d8c9d1896324c06d86c08e5f1fcc23e879d188e05f42a282a9071e02ac4ae87b312291ca65b48b7d1ac209845b885fb176e2efc5e58bd312ca389461b84b716ce2b84421893f04822ce46328a3d145a274459d8c5d15b230ec68b895517e62e5c36b86d11af20de42ae856104e11c5624083db0a811b965db8bad082230dc4218bfd1ad625945b18cab18aa2cac3c184f88bb3210c49f8c3717fa259412084b396c6345c59584b2868b211406a8bb71542273c0808aa915c220f42438a6714a621942aa8261177e2ad46e08c6506ea0184561877b0d66211432f8b7d16d20fb42ad8b5b12ae30dc421861508fa18cc1aa89e30d7a35e45d68411068a2edc4e78375154201840808ac30ef61acc554883d090e299c52988650aaa09845df8ab51b82185431989e308fa0d5435e8d79175a10443ce865f16fa2da41f6855b16b6255c1f48c471d82065c5f9823f1e1e0ff413d4345979612dc4b2845d172e2d9c4aa8c3b167a32741a283e98dca210a1a2cc4718962e8c1f48c9301b731644fa895d1bc6158406d41978cbe2da461b8843176e2df45508bfd1ad6176462a89f512ba0b6c3c18de30ac2093c0cb8b6312aa2ed45b38ba3068917665fe8c3712ca1762372ca0f0d9f304c66846bd95420de4773846e8d2f02bc6414675956a2af4337c6c70e2a1552080c37502010d9611f83648c032df45b48d6104c20e3227ccba3122a28f462a8c57145a0b6c27c89d0871b2dc425b85fb181900ce1c680330a8d17666b58c5d16762d8c68b8b2b18762ca4625879282a3387c5b884b7170a2cac5cd8b8d0bf605422afc65f16ed13ee32f8e3c89f3093c24b42f596c238245958c7d171a2ff417a44b398762ca456c8c9d147a2e9224fcb610ef62cac3598b8d18fa28f45fe8d6b17d105464508bfd145a05443ab432f865e2e8c59c893f188d125e68b8b3b18763272227cb7d0cbe2d6a212cc7d181910465ec8bec881b2f5c2af408381062b121f6c08311390a1e64682868003000442143e3903a211a1efc8ef108d0f2e24f884086370d2427c42f181b22112135c3cb108503360c480cc84cb1804420421b8cea12ca025c10d0095079e0f3841082db0bc40b641e786fa0f8a0dec46f0bb106ee1348488832324b447e417f956a154c24b414d80e23cca052c1c703cd025e03886ac804b21140708024812717e404f4045808a0294049407b8bda195c0bf4025812e0094422821b004a025c42780971bbe328c0128e310a2233cc236807b012e1444422808912e9025e42380250379015e40581908057211c0ec8966804b009404b884507ee14443fc4025908a00944218690804b377c0158845004a025c02b81bb00ae01cc422802504ca377c02b8385012e0ffc1fd88d901120fb202bc0970056009402b80970a2213d44224057908a304c0ea8291050614442c980df09f619bc6d389ef02fa015a015c0971bbe328c01583ff07f6335c072c8d90be61692015c0971bbe144401540978a0a009442383df1bbe00941418845108e07a42278ddf0057164c24f4025908a009442385110a1100960158ddf012e100c0a6826b102621140ec8967066a1ff414b831b0a0a357c6f6860f08060534368890f0cba196432b8e73124e3c0c68084910082))) (q (q (ReplayFast.packedGroup 6 0xe5c28d85af115e184c3ce83f3096a0f4c21883a70a8d0ea60698972874737042b08378871b078c28d85af011a20f41a1c499070a1e2c1da8445043f165c0ea82830c5222bc131861303e2335c369416b90ee02340f181d502d60a0c10f834301a61f8210fc08d03c6244409182d70b5e087a0b5c12312220b5c41e86090b2e12641c2878b1d6e1e8c2308cd7091224c41de816b18ee1784309890319d509be13781b91b0a036406981e4843f199c27f821e85bb16bc2cb844519ae0ea20f1c84505ba2104423811501d603a40f18a0f13590b7616e88410109079e33a866f0b22180c0f342dd85ba21121bfc98b16710d1641e823f070a1e2c30786e7051a119c49083fd12f10b7642080d505b90b9655089cf02022aa455a8abd14ce19d4363886510c61e2c52a42dd844e183c04686e71d8e20f43c58385047e2b7422a81cf0922146421e42b78be600143fb421f8f3a1c4410f4227908202960388a0f014a3342111ca1107f1073e22281ce815f169c146408d908a210c04681171ade023428d8845015e06fe1118840832f14840728932815f211442080711c2a02bc0c6808d1c2a02bc41e8841126608fc0df80c7941e1c22057c83d011a045c05782b7044d02be41e80af17e608fc3078c65176e2a844e781011552299c529886515c2121c2aa8261177e2da45b8837500c22b0c3bd8b7d1ac2012422789571082023461b8ab5126637040638bcb096e17ec4b28bd316ce1e7413285f31c4a0a7400289e312aa1af42ea40af98ca2edc55089cf02022aa45338a5310ca2b8441e84870aaa09845df838506ea0184561877b16fa2da46b08049089e255c420808d022e0af40cb80af044d0ade1c280af1081031e11f851f08da24cc29088f3070a183c3738935022e210c19686ff0be20c2432b832f0522031c403880d0f621e7405b8ed509760b5415b87970b3e215c30a82e50a0d031e2f8860f0dfe0c2432c823f070a210c19682910f3a236405b8ed5097610ec3e382d5018e0b7415b432f91b2169216ec5830f2d065e04689cf156a065c3d8832f14ce294c432883d090e2a846e08ae104ca08e44f186bd1af20b72197c47d07dd0b765db8375154201840808ac315c21dec3598aa914ce294c432883d090e15541308bbf175a1044024844f12ae176442042bd96e230dc5e584b70bf625945e98b2b17fa345c14e4197907a2a840808aa9176e0dd40308ae100922b0c3bd844f12ae21042438a6714a6219455a826513c611f43ce8dc10aaa09845df86b304721af46bc8bad0822176462381971d810236422808d057a20f44d782cb81a627ba15ec08d057a01c403982c98b2e0f2a15ec08d0d550a7661b884318762cf464e8b3b13a20cbc516408d908a0234143c1b90bb9012e025823f0f3a2104421832d0fe611f430a80eb01d233440b881d713860aac15e85f905c60d8c1b888d884cb11f43ce83970b7a0aa20e7c371091902de3fa879d0bee11f446c8768811b210c422808d108e0a5c05b89af03b2036448240b7907a210c422808d108e0a5c05b81d90b2e12642d7857d0c36099421740b7908621140468a931081023604680b7108a26bc02584fc82a726bc096cabf09f902de05b8c47176e02340a989cf06ea2a8403081011586299c5298865155220f42438de70ef21acc422865f16fa2da41f6855b16b6255c61b8843044e165c0e7883d016e2114046822718ca12642cb879d188e2edc0a989cf06ea2a8403081011586299c52988651552121c6f387790d660e1432f8b7d16d20fb42ad8b5b12ae30dc4218e5d0fe217dc11c858b17e6278c14e83d716c62cac143808d025a2112143cadf0d8e09845df8dfd17fa35ac1438bad1af2351c237879b078d073e5e58965081a31f45b382c915be159c3638bf304c2351c5fe8bbf1ad62f4c5d18d171876073a164c5af107a12642818283009a186214ec83d08e6138c3af83af14850a1e6238ba307ae048c13489311cba2fcc61b88431a2e13e461d818d0112327462581bb19260ef44ae8c58844f1e746238b6916fa054c4e78375154201840808ac314ce294c4328aa9107a121c6f387791ac22edc32f83ed0ab62d6c4ab8c371086210457086c704c22dc45df8195179612dc2fd896502422f4c5b38e251ad62e8c0e78c3b1a2e25545f98b971af2319448a8c5518ae1e043c18a11097e278c1138542839f32741438a2d13a2073a0cac841025b03a4075858b02f22afc0f28bc70d36036e1d18399076102de41e80db0b2e2114046812d0ace210c148832d016e2edc53389cf14a621945508101155220f42438de7011a054c1ba8061158621143bc80db025a2b7c3638261177e333c42182910d6616bc41e85970ace2fcc1dd89e315be12640918843127e299c4e78a53090e2edc32f8b7d16d20dd4550806107da0404561855b16b6255c1968c370752161463283fb101e20243ce87f1030a23640ca8b631bfa2cac5fe8b39147a28b44e88b3b18ba2b6461d8d17175a35e4237847d13f227dc508831d0ad617fa05bc04d03aa0a0c12e8263114a38e410080b705ba0ad211cc5f70f3a0e3c00283a30c260e1a096c84300961b3a06dc83d011a21144208109070a02be0bc885701d203ac4218291065a079455f8e3919a2066c15582c905960adc0e68796811b21145db865f16fa2da44e783751542) (ReplayFast.packedGroup 6 0x38f45548a6714aa21940cb84b7186e2dc413085fb16ce278c4218bcb008a146c2d78c65108a01dc46d8813101e20245f98bfd0f3a16ec0248965188e24fc59c8a3d145a274459d8c5d15b230ec68b8bd3178235e40a98642809330dc4218bcb139e30340638c5518ae37c44fa8bd30efe261c00c81bc8047011428d85af108a06e40118049107a165c24c829301df18a46bf40498afe2114022851b004612a42d788db1026381a011c0ef0afe21140118077008a0a240248e5504dd03be41e80450932165c2d7851b0c5205ba076c7d708a50126422851b0b5e210c3ce804905e2146406988db102603ba024c26908fa20c4076827a8047008c02280490f420a4c305404980ee0114141884500461db40f481b90a3616bc28b883d05e6012429889db00de01ac4d684a907e20b840c9862d0c3d064e03a83768093146c00a83f10d46204c6eb4023908a01dc02281b900461f7c0e54023808a008c25486328047211402281b9004620f414981ca804715fc42180450a3616bc0c9802310260bc41f880ee8047311c4e78375154201840808adf00922b0c3bd844f008a210c05e884505d230dc23e8bcb0a3616bc6328b7d1552299c011884509061bda011c51714aa21940c9881317e6075c1c781971c3e05ac25484fb081a2f2c0b2818b004625940df41d78b5e12a428141bf93ea10920cbc9e30aaa079c0cac9f913ee2e4c22183ce8327236c25441858e0e0ee203ac845009a0a0c19d81e901aa01d455f8ee503f601bc0e488b282f705ec36f884482ef0e142cc86f1024619b424c879d0fe20614748871b09b628a4246880f0f9a11e40d884df0bfe0c74257830b06b624b437d82cf092105be422828681df03bc6e3416b96fa387c2af887704c1055e420847d0c2a0d5209fc79d08fa0aa209cc47d132e251a063cb2b17fa35ac5d18c0d147a315462b8a2d05b61e0c4e8824d092d01160228844811b30d461d8b3d06fe28f4516866113a1011602281be80970ff449c404580ee04fc4208045021205e470a883d018e09944218a0f00ee089c668819b01d603a40eb8385009a0cb4046828300e200ec5f2817710ae012c5ea814f0f1a085c3cb8138808b01dc022813f97f616e2022c077018e089c42185b904ca2104038828303aa183c50786f10f3a08fc09f817d0c2a03ac0748cd102e2270c5e38193055617e41978371078a1b8c6428275008a15945f2848e827f183c378838506be08fc0cb847d0fe63a443ce82a9096a15141c78c85047617142cd830107fa0f141338d40818f06fc4208077018e035e5fd840e818f21041f4408d908201c40ca408790860a44196886501ae30aa03bc84500ee021c42381e3011a04fc70384030f3a031c08b811b023216bc23e8517107a211c0ec81b701b213f409289ad0d6e2fd2063c0c70f3a078c0438847064a356468683d10e2e1ff42d7847d0d2a17cc1a68519066104fe5db89cf06ea2a84030810100ee2b7c0248ac30ef6113c4ab8087108e078c04686b303b225946ac85af02ae100c373860f027e20f41728261018e311c18a8c65010e02344c58bb7139e0dd4550806102022b0c03b8adf0ef61acc5df8dfd0092113c4ab8b6317962f4c7128b2d171a22840f18a2d0eae2cec62e833312aa2e5c6bc84a90c66190a0abc8471d420a0c62383150f3a262c23e8bcb02ae045c08c8c331bae361415685cb0bf2027c100883a82af2fcc4b2892f186a2faa0aac47d0f3a16bc42383130ffa19242f98d1301561c5c68640c7810e3a8203bc087108e04540f180c70aea15e42b98d590a7e0f4412087170ffa01da063c087108e045419281e3011a031c703840307a2283c0ec82410ffa1a0c2d782a1092617cc689856d081d031e4238115064a048c0ec857d06261b1438b82af0ffa1e746ac80c70dce183c2d7847d05423b1c2f98d130155021e0438844820b273c0828dc080eb338c09182d70ace16742c7860f0dce1c443ce88130806089446d84a508da01d436e85130df20d843e2865b099a0d2a043c1e3010e204c2d7851b052620f4201850c814b1de466180a4820f1c44083413f8b2e12641c2878b0bce25e422a84850f9102963bc84570ac20f3c6e0408790ee273c1ba8aa100c20fb40808ac3011a078c043896517e62edc5be8b690cbe0c542ad8b5b1796255c5b080a515be1dec3598c7d027e203c40488f5017104fe18a8c65027d02e663281230e22311c2d781db08fa1fcc2f9894705ba265c41e8155050602242f9879d06a602e419885a709fe014c6bb41558ee6262c6068c35065a1cb405e82eb01020a6426184fc827f262c3888c470b5e146c0ed847d0fe6236c2f989470932129466b8283107a05bc0aa80b98bf207543ce862d06a6027c11b84b50156091418285291226055c05c813e82ab0d641c18a18820b170c1fc859505822842043c87702d6021c1518d07023230cc056c33703aa0a0c6eb8d85015a33fa043c38d0752299c4e7808d03c6021c28d85af0685021e52a886502d607541418d4f071a05b44b28bcb176e0dd4550806102022b0c1f68b690ab62df432f8b5b12ae2d846328bf315522ad455e80d515be1dec3598c7d17fa2cb43378261177e2f4c68b8b2f176a2e5c6bc8643074e01bc0358087054e22941218247048a04146e0837915922b2c0aa82f71d0e0ebe0e384fc874f)) (q (ReplayFast.packedGroup 6 0x1a94130847b0a7a05942b841bd833a031c63d851b09e9067606380d1033a1bd40638c7b102607546c281c7018e116a0cec83d070a06f40df80c7033a09520dfc0c718f6184c4098eb30506031c63d883d0b2e0e145c781bd833a2b7c0638c7b102620244078bb7037a2da44e783751542049c0308a5306fa2b0c2ad877b16ea255c5f98c65018e278c6238c37108625940ea81bf03823cd45be86b3156a2d8c0b28261177e32ac6fe8c5518ae327c16c878308962eb423f83f900eb35e403a881a837f2da44e783751542049c0308a5306fa2b0c2ad877b16ea255c421832d018e34da0dec19d018e31ec41e88f50112031c63d82c8833b03840634193908a271c28c839280eb14a403a400b822a21042d888451cc60c0c72f8297001505de5db896505e905be55089e306922aa455a8abd139e0dd40308ac30ef2115c51183f882cb2a844f1834915522af44e781650d8e109c2e08da51bc60fe20b2c3491552273c55e86c7084e157411141538a3616bc393412780c20fb203ac65f00e9031e4228843003e031c075c0e901d6049a052c0a50919049e5078d32815b100405640bb908636bc196892b033a02ea025c6db0802012a082c1c101db01c40ac40c7908a007c42088b71086031c423829701da20f42cb851d079503b642189af108e0a5c1f880d907c5031e4208845003e22dc06384990b2e035e2d78a80818f007c1428845038220f44d78841116e0fc44f788af10261afa056c3fd11b102962fa82e2800f001c3134077861612e4429407597022a844fa895d00320e8a022ce3d07ca074c5a9401f80ee005400f8841008a00542ac4045907a2fec042401f802a007c4238841022a210c011cd551089005600a801f00460c5475088448047007c4228ea10f3a005403b80750ce20d3405686f10c1e3b1c201847d003e21142d78123108e07a41418d5900461c5c14b81ff015630d467e87fd008a129427f869d04360f0402787590fd10116056865f139e0dd4550806102022b0c1f68b690ab62df45ad8077002a2fec41e8a6714aa21945548ab5157a02946b08e3d1316311c00f8c65179618cc4f18965020a2d84387826116e217ec5b38b8d114228b43ab8b3b18ba35ac22e8d79008a190a03ac01f108e07a44228075055a0abc6eb8c33046101d600a8075003e008e42381e90952008a056c4a9108a007c750801f108e07a403a8015003e21144238023055a0abc0dc8f00804716bc28183950f3a16ec23e85cb004617b42f987511a26173434040238b5e140c1ca879d0046172a03ac01f1ab101162728ade804719042f987fd1a260cc200ac4a9003e01dc422884318a6211c14b80150de216bc1908ea103d203cc3fe851d0f3a11f414185bb0b9a151424888c50bda177c1b186eb107a165c641841702e900564228843108e0a5c54985af1aaa1db428e811b0a2e20f400a84ac803f01dc02288450b5e008c00f866d051239740248075054602b45fd89110912132423b8ccf03be08b40278043038e30cc4248bc6815b0a2402481230a3616bc4228843031a13fc2448477031602b41448845108606342d7848908ee132402482a304d60bc40bd822d009e07cc10c89af1b9e27bc2c640ad907a1b0c1c284770fea1bc436c87b3199e1d242a284af024e121203ac045003e01dc144812301da01d2021c83d108a3a1c6c28211008501d60118045003e01dc144851b0b5e01d4022801f00ee0a240248843108a0a4409180bd05d624ac16a80b680eb20f409188d902ed012609180e50375007e03b80450092008c03a84a9108a035c14181e900e205d408a801f0de2048c28d85af10861b0c6a38c8b018e1ff43ce80890b760f042e68c85081d01d603b8045009212a428d85af02de16bc28d88db102621140448165032601d406c80d302a602b203ac0750119064e4218321052e02f417582b50432172408c8c33135e375a0b7c83d0112145a0a9c1c7069d02e63098c8480930114024883d00ee008c05c85970de20e144c283b50932048c28d85af08fa3a4403f88d9031602042bd8743095e049e2ef8902818f146c2d7879d0a0618b446c86190e4d02e602285af009220f424c859700ee008c33186f1070a261428d83b502460eec141879d08fa140c2dd8e9111b2062c1cc8081012212bc48185df0922110c6a9408d8f3a0dda024c84501aa01dc02281230092023409380b9094a13fc30288910bb502e6319808d80920114091851b00ee023425286050bc502360118b6916fa273c1ba8aa100c204045618adf0ef635845548a6700ee01245fd8a5510ca065c1308b710bf6197c1f6855b16b638f425b86f1008a048c28d85af18ca236c4098bf317fa2cb405c80c7011902e602285af0a36236c4098bf31012203c0118b6916fa273c1ba8aa100c204045618adf0ef635841308b710bf6197c1f6855b16b638f425b80b91089023604685e50f3a1fcc23e85e30e22140c74886790d761ccc39687690c6a18f431840c797e6008c4e78aa102022aa45338a5510ca065c1308bcb108a259468b8bd3178235e41d486428093011403b8049024e031c74884fe818f18cc024c0770de20114091851b0b5e01242cb8499070a261423e8e9111b2062c25880808093012425480448093008c5b4865f16fa273c1ba8aa100c2040456183ed0ab62d6c56f877b1ac2) (ReplayFast.packedGroup 6 0xc42188450246024c3738ec7064a05520b2cadf0eee2d6c4ab877b1ac205dc07b8bf282bb10dc6774093850601c43ce81230e7a349c0e486f51d8e055410182131c3a14143e9847d0b5e024a09dc003029e210c19481230276184c307860d1aae1cf42b4413b8006053c0128a67139e210c0358bfb14aa21940f48845061a31944c58c4701be30d41ba8101086a0fb432f8b7d16d204ec001884301aa037a09dcadf0eee2d6c09d8593079a210c19483570fce1794378879d02460fdc0ae873b0e26346a09dc9e30182266c3bd8d611c7a04ec03c820d12b504ee3f680f702750556186895b02a905762c983f71c321c8c3108dac829f18e409ec8430006023e2ac883d093a023a09dcbf302a103e628c88da81eb177c1f040c1939e04040238dc3032901ae422800301ea04f442280f50276211445b80030b26037c03580d50d9101ae00180df108a035442280f501f2000c0ef81c1050a1ac419488b70b26358c366850f00d6343c33e82b909fe0dec5ff80c10e6e16041b584d1181e149c26984c70dd2125438b8491148a17bc19c406b850a0704457806f00d626b4379413d8e06037c09dc64b108503e60e08079034e068c4ad820313c903d642281c103be000c07a850b050a358c07c881502ce04ec00181c10a160a1407c80d5102904ee41e80df0b420e1442180cf13560a5c18f87fd06ba343c031813b0082083c20c87370daa02b424685e9090a14643a5413b9a5e04b60ae8cd080c70f242a7806281f31a646c486cc81eb21140ef80031ade210c06f80f501aa03de42085af03f903d613f81c10d5a1a646c486af1ae9037e270883c81bb1c5c60c8a450ffa27fa067c3c30565000e00180a3908a0c4203fcc7d1c4a01fa003c7c51aed000e0038d31108a000c6cf82ad000e04b4422801f0382000c6cf82af055a27bc0ef8cbf04be028c19280270c1e048c763815480871e14334403789fe054a001c007014603740678d31108a037c49e851b1a121ff419a8283004e1c44044816d03be0c9400f847108fa16bc3c481050006361474385170156207c17c80430a52104c100820502d200da067c84501ba028c00380d1019d037e0ef82af055a375c11840cf804e1c4400f84711e6601ac03780cf135a0fcc3c486a905c50376422800701a2009c00380a31cba1b9c422801f0a36183c76380dd01bd03ce2d7847d0f3a02aa06fc79d0e221fcc23e85af0a8a11d206ec1a70259033e55f8ee4815316bc20186e70a2e12641f38add0b5e100c37383850f16145c2cb85e701520f9c689845501821242063c4e308ce126426040a989c61f22051c0070ab100a64208105003731ec00f4007803621141178029108a006c6cf82ad055e3a4c3fe8d9f0e2e20f42cb80270f160e1424c828d19961184051883d0932165c45b8edd000d028e00a879d098a14dc4a385f30e56122448184c30dea2f1c4f24007907a1e2c1c282fb0bc2001a050cbfb107901fe5b380a080532114192884101ba006e41e80c70b2e01fc0138845019e333c0448279018e2114067801b002a03e200dc0c7108a033c044802703be20f42cb878b070a07041428d630832106c0208285157e0c9419d804d1dca006c01480a9029e028a067c0c70a3621140ef80890fe6033c0c68027107a1e2c2cb82e70795033e41e88450112146c2cb83cb0382077c34c8292819331ec53340c7908a31ec41e8841003e07040b381df10aa01c412f802704821fcc23e860f1d8e08fc0f880af839e32ea051c13d027602fc057407f908a01fc013883d070a31ec2cb84991996132c41e859709321e2c1c2828d08c21e8c149851b043d01fe00f883d108a070414b8285093a07a403f82931082283c6818cd080ff215412e88410d5e165c3314027804e211c00580c71ac901d664f893f00fd009e42280c7001601d406780a30e2e067c06480270589028e03a800b1c46031a03ac845018e210c00580c9004e09dc43b800a804f032400580c70145002e421800b1966031c69880c700ea0324422883d0b62009a064c84518f6031a03fcc370966210a03ac8451086002c0638c13050639c407b80f51b6500f60e084a31b01009e07085191351002e0638d31018e009c0058847032620f2005c843018e00f401381e905063aac1fb8321108a0a5c5498c531aaa03cc08b8c330ffa16c46008d630f1a0bac41e83850b2e101c00589bb06d625ac4db8429085620941d0403d908a031c0688027107a064c0634027908a031c068803d018e009a01ec845018e01d406f80c9018e03440638c7b007a210c03a819d02ca0e142cb8dff1d22146c03f8c270c220a041cc8f0a82cb31ec74883850b2e37fc61180df052e0224219407580ea031c6ef4075818e034401e8e91018e31ec28d819d0b2e1bc41c28985184616643f9826d18f6146c2eb403d818e034441e8843065a031c63d81bd00e60ffc1fd803d018e31ec0de83ff07f62364044851b0fe6294c0ce8bb716d2273c1ba8aa1024e01841be8ac30ab605bc5ba8957156a031c63d840317e6259463289e3186e22dc3598b63165606fc62a8c571b7e1e04508847f07f21a344218c5718aa0b645be8c4716d205941308bbf00ea061a0dfcbb702de1acc5b489cf06ea2a84093806106fa2b0c2ad8b7512ae2ad41ff83fb1272100c5f98965188e30bc1ac8bbf0682)))) (q (q (q (ReplayFast.packedGroup 6 0x10d41f6877701be30dc41e8487070a16845298841108a3194028871717e6008c0018847156a33bc28587f50ef605545ba804916fa197c0388d6118f638f453388651b861fb45b88261173e023c2ac883d00ca000c42387f50a161684028871d00d21a7c0c083db0b3501a600188450ab220f4420806518f611f442386f10a161fd40aa861506aa01a2047cbb707362efc59583ab17fa0a742c5823907d6278c4ae8d79078e12f46238b931bc60b44196851905da35440d0816911ed01a607a849080cb2104422805917962b845b489cf06ea156419f843507da1ddc06f8c37107a121c1c285a114a621044228c6500a22fcc0118003108e2ad4677850b0ef62dd40248b7d0cbe358471e807118f60a0c53388651b861fb45b88261096e17ec5958bfd053a09944868389163a278c6bc86f1097a018c5c98449052a18046238747088202e445740519082211402c80510092197c5be8ae116d2273c1ba8559067e10d41f6877716b620f424383850b42294c6328845011e30dc5f980231082000c4238ab519de142c3fa80710ef60e940aa8c7b1ac22edc5338e3d0d6621941cd8dc316561fb41308bbf07562ff414e83eb07ba1e742fb823908fa35e44f18769049212f45c98de301761e344a1816906cd0146422884100a201660bc8071050603a45dd816304ba04d471340519796012432f8b7d15c22da44e783750ab20cfc21a83ed0eee2d6c41e85a114a63194422808f186e2fcc001884719de142c0a2877b1ac238f403289e318f6299c432831b0fda2dc413084b70bf62cac5fe829d163a1fcc3ee8e91183628a402c80510b3606040b34065908e16f43ce8373112200ce28584b50aa2152c65484f7118a1fcc1668397076600cc1c08439075a1c2c21684f10331012642081051089011e42387d900d1008e421808e80070124023800301d6008c16380650126027404b87b302f611cc1f740978006008c07580470092019404986f30139024e01281e90c36203c3d987ab108a024a032c5390093000c02380491086000c0ef804708d2008c38b884505461dc420483270ffa0da2024c0651b3d011e00180eb00462114023809701460314342804903d6011a062c0eb0112028e4228d6f008d025e0128d55101e1ecc3d580939a8e14142d7809303d20c84460409381e602241fa847d0f3a0e041c785510a96251c18384d9018a3014115407981be07041f88285197e358c0cd81ab00f101ae2bf870c808f000c07585930046210c0238093101e1ecc3d588091222022405181bb0bee0f0c035863a80f3216431d4047808e210c422800301d6164c011809701460ca403c880f0f661eac4048089031a12241e18d77132e0d4c31d407983d2011c19d88450de6068c18982ad00f2080c1058e2713c9028e0238ccf1089025e001884301d607a4023833b108a008c0e08edd1b0e024c40787b30f56202442c81af10c1024e02381e9086d011e4218047062a028a023c04701d6000c2828843004616bc051847d0f3a024c40787b30f56202425a81390eca15442a5841c8127008c04b800301d6028c02385af0ce604cc5f981df18ca141442188450b2603744dd873d0c26024a06ec8431316311c32f8b7d16d22ad44e783750006154c04180eb004a040421a8cef0ab62d6c09180df14ce30d4011857909322b7c52a877b10ca358471e813d0f3a11f4421898b188e197c5be8c3516d203742a6860717e617442e78150827b05444f180c10fd904ce36b86d104e1011e4218047062a011c00180eb03be210c422815d0619011e04b865f16fa2ad44e783750006154c0418b69004603ac2bd8adf0eee2d6c1fb89e308062fcc2bb83ff07f615bc0ef8c650a0a30d44218845004a384c1418101086a33bc3bd8d611c7a011c2018eb30c2615dc151830d066e1ed422c831903f204cc66b4047988e02344c58c190f3a05440ff87ed1422011a099c5f90c49025e421800301d6211445b80df0b26025c28c80d50b65025e04b81318a322002090c5190c51024e0ef859301262002075c13d108a351c00180eb108a008c0a787ab0f66210470a883d0b420e1423282411dda146452140eb908203ac309860f0e7903ae0758559107a0e1400185a1108a04f4011814f0f561edc420818d18f601c414181e90d96018c49a88c50c561e7409885a10f561ecc3db87a7024212442428171071e0eb4255859b0c9e111c1e181330a7503ae422813d108203aa090c1eb0fb503d61e681f501e901ae4cb8d768047008c0358121107a022433d41658a2216bc654415d9222048c25389310e421222090c023000601ac2c9857f0b1101ae0ae800300d6211406f8843024221020aec7a500d7008c001850b108a01ac654817d0d5e1c040b1851902b901ae01180a30fe601ac0018eab0a1621040f48559107a16841c28071050605d40b2816900c50596420807108fa1e74462827104ae320c1a8816482d31bd437386b482cf0e142d087f30a161bc41af806302cb055c248415d8b4e06020aac3d50a9e150209dc7fb08fa16bc2a44023908a355401188430a4a0c5207cc0d501f101fe61a807f1085008e0118003029e048c09d86130c1e1834759873d0e7504ee001814f00d607a44e7802502020dd421a8843108a04ec0ae8bb7061a31944c58c47186a0fb45e5865f16fa2da40b2814f03d2) (ReplayFast.packedGroup 6 0x44c0e28c7b0039008e42282fd054a06a474381a118ce20f200ec8470fea19fc422884112220c5417e801d0dce183c7638841108a211c3e887cb12161ef4406800b01aa146441e86170bd60e140e78346803b078438b8e87039a334441e82bf034206a2005c60f0b5a24b406a84231079001600f8eaa800721140018023003a002c00288471026100c28886cd0526103a017c107108d007600280230006211c28d8813003a100c2d7850c803b008c002883d0b2e0d12002c02f006a1e74001884700460194404880f0246001400585110b260124012828303aa1fcc2d7847d009a0074365817500ee021c032804905060754001884700460014005802f0b5e013400e80250246035404683f707f615dc19785030a260e640a4408d806a197c5be89cf06ea0014005802300920094080843507da2da456f877716b60a0c0ea8003108e01940178593009a00741318175188e1fcc4b28bcb18ca202440781230a2230dc5f983cb10020234252808f10860bac28887dd017a084410a860510520ad2047cbb7011e255c4cd849e810f02ac0b283f50a8a1a4c3d7871f11b2152c13883b7010e0f0c0588d76811f299c4e78a5510ca04043ce80c1015e370c4f1852f025101de1c085bb060e15dc115401d8b5e164c00e404d83aa18b414188430522304c452804d059501263ce80230246000c4238005001601dc134893100920fec635408d8b2621f421f8381071e19741d684ef0cd501de00188470fe20014421802f05d6008c091800b0a220a4423e808d000a210c03b802e811b199c46c80b705aa24ac05f81b1010224c476a832a805f000c4238023000a002c2c9883d070a1264163879d00ca1444046802505060754047808d03aa008c00188470c5a0a0c002800b004a20f41ae8499070a0b1c3ce80651012203c2888593114a02440ea8283093214442c985af082e22bc017826281231fcc2d7847d04ca04fc0b883f50a8a105c0c583990aa205d413186cb06160244101820112fe113466b8420811f16bc23e8265027e105c0c5839902ea1b2c0488f15090a23141a88c82811b000c4238023000a002c01a807d824620f41ae8931058e14442c985af082e08e409d80870d0a236403e8488810f0fec66b88d900fb22442f4407b9d2237fc244404d915e098c1028203040202d4713402f83aa0a0c4218291030601344528205040608047138b5905a6356c0b9802f01d20eea03bc0d300ed01960018023000a002c03288470a2216bc07c40658f3a01940118003108e001400585110b2620f4163838509320d74141862d03aa1fcc2d784050e9e14cc0b8871902d2186466b817500c625fa03bcabf011d01960118123000600140058025030a034442385110b2620f41c2849906ba0f7c498871d11b21efc66b83c30faa1f3c13e84190dda01da022c57f09522a0201ac003108e008c002800b0b2607042d78285115e00762548662803316bc0e085110b2620f420b88ae800b000c423802308a2001438887f30032164c03e880f094e11f40ed8123027217cc2318cd71d3d006600c8087107a008c068801480332da44e7808700060014011809d0032021c7864019979625941ba8a5506fa10d41f68aa11586156c0a68adf0ef62dd4423883d03aa1fcc1418aa908fa299c432801916e22e2c0228b6118ca18b42d781c10d1e1c444c58c470a362fcc6c28f3300de025c61a8c0d18fa2f0c5db85e30cee19e410b821503f613fc3b38141011900665508515032e1c4400c801d1226094c0d281af0ede13b2002c023010e0a0c04e81d500ca000c051883d014a211c25381230b5e1f642c9851b0c5a32a43ce8d4907e612d445280550a5a092c246889100f617cc0028034815f29544e78a6710ca0df441e80c11b86278c70c83ce814b1a3c14181d5035a13f2032c087107a028c01180648147021c1ec883c813b0c54043883d0046000c42383d902ba0196032801481330fc4699409783820fc44e18cbf03ca1e240cd81ab05c501e64e1807881270ca4350408f978e0a4417882eb017a0cb4743848b03ca0aac1618298810f075414180230f160e14047807306da247c043408f83aa0a0c01184990b2e031c3c58003108e0cf403880d6810f07547598cd7099208c2034c5fd1996132c00a406583aa0a0c17f80f1019608c2011c8450046210403280e1003d01962ac883d0046009c03287410006211c63d80691082008c0328559107a009c507878b057e06840d48cd080d31fcc23e823f02ae02ba032c023005300a44224051907a08fc2d086ff0c1e16a40c088c5040e0c2446785f1046612341b2839f0369012646c80a48083273c533805080470104032804d0092008c30786e71082000c4238069107a16841c280cf0f3a08fc1ae848d0f520a0c03885f30c32193400286511e2a187414d40698e060102032c0490046183c0208003108e1c14381883d0aae1b9c2d08385019e0e42020c0490dce000c423850b0ab220f42d083850b46033c032880d0046183c11f893508fa0d743ce87a911b212342e98099044200140348744804701242ac883d108a008c6978065070a168437388410db61064020812c80d316b4349406580921b9c2ac883d0b420e140678003108e142c11f835d00b312844234051810e0302024c841108a01640328ae116d2273c1ba8559067e)) (q (ReplayFast.packedGroup 6 0xa47598ebd03920bba014c01d000a00242c9870c8047211c0028009004a00740918593005200140048847003a16bc40a85930046184c7598044804700140038009004a211c00e884502460fcc2d78003022e11f43f985450046210c14882eb1796259432f8b7d139e0dd4080843507da2da456f877716b63c6c3bd8d611c7a2d84632804f102a07543ce8bf3050600cc45289e300821fb45b8826102d617ec00c8bd3177e2edc05e8208805300a41fd870c80531e7446c80e5006d008e42387f308fa1e743ec87110652352402a846311220ada00ec00902be000a005c47d0b5e1e74332828309ae0e640a540098006210408a85590012001441e8c1b00e6211442387dd0006007442081d0801321040038003001601c4422858b005200140118007001621040388239108e1fc46238003022e05544ae80088047001c2ac8005107a16841c2884100e2002c001884501be162c01180299132047408f8bc7070e036a011c83d108e0d743ce87f1022e0554014828f03021a7c23284410b5a16fc26783db051a1df444880228053210c420807109ba304c14188af03922cc2011c791032100260038bb715c2273c1ba855914a60df421a8845107a121c004899b0ef61acc00280df186e319432f8b7d16d20fb43bb8b5b12ae002c42388410006045c3f687f504c205545df83c717e61854028400b908a002c2dc401997fa01d4421400b9082000c08481d5176e2b8442080070cbe2df40028b69139e0dd455a855301061ddc5ad89570ab2294c1be84351e361dec6b080df090e2114038828302d205d463280090fda09845df82bd17e6211c00285a1070a001c0018117019e08fc1ae87f30f3a016446c848d08da018c36881330976250c220400986fa370c0648864800f00240038005107a306c039800b003239cc35688448033002c001884c8017001c0028847001220f4422800b1ce60a1400c401d908e02b4419400b800e0014004883d051621044228847183601cc0018117038204bc0258e2c801300240028559108a07040f48d870b2615fc0984009908e0024422857f0ab2002c0038005108e1f747078843094e18146a44009800a15fc2d986b8800f211400388410012070400285930006045c2d7812102b1002600380050a3216ca003c007022a000a003c0071086002400180fe80172104002827f003234bc0e083f1197d002642380050012100c40985930d721f02004c007108621046978003012a2cc2003c007008e0012003c9cf06ea0024080843507da2da40018847001600740118adf0eee1c444c58c47000a114406f8a6717e61f640e08bb7022e22dc3668c65101e00a45e5896503aa09fc7998cdb00622164037862d013230d4204846b14aa219400380050006045c254849a800f278c060899b0ef62dd44ab8b61181a31f45e180070fd900a642380030046045c00288b70d9a203c388859308a21f640e0841f0fe2024c0f6849306f6357414286ef0a6a358c018885900f21022011c1611e65007600283d901bd002e0e080ed108100260028c7b0d2100164228005004e000c0048847014207a40058015803e1e74423847d022a21042d780d90a320aec28186470c91001642280030012211c08a8005004e210400580a9107a007c08d8015000a000c0048847021e0454420800b003a225c0ec85b7004e1e745db89cf06ea2a840938b6915be1ddc0308101158620845ba8957179602a40168bc3081a2dc4632847d12ca01fc5e98bbf0fca190c35c85b4802b0a7c256400b8012211c00181151082001400a880b102203440054015800a000c08b81f680170014013883d0e82001430780030012211c08a8841021e009c41e808b0846005407e4009908a002c004801f000a000c00dc1170a11005600284030c1e1b9c01380a68017211400d8009800a0024001815f1026100c08b86a2801321040138005108a000c08481150dce045c3078ec7001200143078841004e2114001811102260714373802319a1002638887f308fa07840c787d10f9616fc00540078216051c01e4005804e00a4422801d0006045c0ea8283000a211c08c811b186635fc6eb8d8500de0ab43ce86af08fa172c2fc8d1f0402027a002c003000a009c014884503ba001c00a81db0be6034401a40078052009c388800508a2007414181d50006045c3f981230c5a1e740ed847d0b5e17e42f9863f0c6e19144a3836f046a08f44cb8725028e092c0d8808101e6335c0298009000d00a6422804900520014698801480533a8400287f30052009c0018117107a0e143c5839d0b5e11f416e8609093210f42a28322809300a400280030382045c2d7804c8053211400181dd000b001400188410222044c0e181d50d3100760018117004e00740148e55022a100c2d78517107a0c5403280490029019639f88448093211415180030c1e0bfc20186e71866034428c81cd107a165c10e4029804e0c540248845000630cc0ef801d0b5e00a401381170246361437a804d002a34c441e83850b2e145c1fd838a809b21146b683d90a2e20f2024c029003a009c4238049002a244469880348093007401380290006045c2d7884500920f6418a4049907a22dc28b4035907a0e142cb878b09320a340348753150100a60018111108a140400ec8450036000c08b80271082045401488450222) (ReplayFast.packedGroup 5 0x40c422883d0006038a012c845000e001408a8841080616bc08b8517107a00744218014803b045c00e4015908a04544208403022e16bc28b883d023612b425481ef0b660052002c845000606e44228005055a0abc7808002800b0c946868005000e2114755851b0a11008e6b98002800b00140ec83251086001c4228025003e0a4c24c8d590b6e343438b8022804b002c42140238b5e11f43ce8523066217cc1a6401f9082006600180848017211441e8e150b5e11f400280070f3a002c38b82a30eba17cc1a68019108a20f470a879d054611f438b875d0be60d342d7800708060076409850c80333564254833080171e740028325108a000c683800b127a34342d581b30e22204c0a984ff003e1a2409b400b83b20c9449e84a9061e341c3c4871102a500262f98830800f000c48c40058ffa1fcc1e84003908a000c00c810f000e0074004800b000a01f4423401d8006002c00c884700123974002812301260a0c01440198012002c00c85af000a164c0018117003a184c307860d0cce13fc077401d8012001c00585af000a000c08b840b0bee1bf43538308803321144238009000e002c091824f000a057442182910fea000c08b879d08fa199c46c807d0bfe0bac16a892b017e033404089311daa1a2c443400b8032000c08780050012009400e80df1086006418f800703b2000c08b883d0b2616bc20b8499058e008c0028009004a000c00e883d0032045c2c985af082e1264044800b02b613aa011ccb30f3a11f414185bb02ea14e418b87fd07ea15144e68d8304e217b412b86970ebd006600c8847000a0024012801d107a12642c980030b5e198c0114019800a00240128847003a20f41498bf30006001c42280df18ca197c5be8b69139e0dd4080843507da121c5338a5310ca370c4cd855b16b605fc6b08e3d070a2f2c2c9896516c200b45b8826102d617ec00c8bd3177e0d7403d8bb6805b20f4243810114ce294c4328dc30fda077456f401d80060074087800516d2000c0038009003a273c1ba8025020200c42ae84d50cbe10d41f680fb0ab62dd45be8d611c7a0ed401681170b5e161c13084b716e22e7c2fd803310861ff401a81170f5621140c6857f05be0624128403580562112019c1170b5e161c3fe8bcb0c462edc5df856317a62cb40b28845005600d44b28bcb0066319403f403598ca1cc2019c8450546045440a8da2806300c4001810f003900c600280090006007442280310006045400e40318062164c6198eb30e1900c600485af000e00142018673026603da014c10d021626bc4f78bc7115d008e0a1800a803b211c00e8023000a205442280030506))) (q (q (ReplayFast.packedGroup 4 0x402d89ad0c82172c3fe85f309e50026002803b07e50016004851b0012045c027825b04b2000c4238005162602cc5e3400981a200ec2d7879d009e096c12c80030012130c1d74009802a002425a85ab0fe601b441884ff0e3e08a2004c79d0392211c00087ef178e26b426480090b95005675085af1026146c07c400b81860062002c8450186210401082b1107a1414005881311ba0014421802b0ffa0fd4295806a800b0efc061884100420014005881303b209cc61281c90249002e07b80c2800f00e466840058f3a183c02b847d0a0a16bc3fe864907ea15142c385ed0aa2152c248827113121dac0214003908a00644208003108e001c4098815004e00bc34486870a3607dc22f40038006001c0028117022a210435c84030b2e1ffa002c845000a001c6aa8293003d000e0058003000a006c725400b907a000c4228005052e001c3f5800b022a005442084030b5e0072005c845000a0a5c001883d00161faa00dc8450372000a002c005108a000c08c811b036e040c0118845000a009408a80071082006a011c0050006211408c811b036e3c040118005112e076418b88450006039a011c005108a000c08c811b036e040c00281151082009400388430052211433880030232046c0db8023025500a60028845004a000c08c811b036e) (ReplayFast.packedGroup 2 0x7244f240058006077c1398c250006001401f81df1866389a002c01303be0c9408c800480130a4c42340058d06211400280030135001600280011079001600580051c62000a002c8410a3616bc04488131885000670a81d5000609cc6128009108e000c068800504b2072423e800100123a82000c79d0076)) (q (ReplayFast.packedGroup 1 0x402e8a0f000a000c4228bc700cd00160018845002e044400340018006017c001884111e2001441e8001108900160048845000609cc002800f0022) (ReplayFast.packedGroup 0 0x18006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x4800000a00000804000200000000400000008a000000020080080000000, 0x4800000a00000808000200000000400000008a000000020080080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4800000a00000804000200000000400000008a000000020080080000000, 0x4800000a00000808000200000000400000008a000000020080080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000804000200000000400000008a000000020080080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4800000a00000804000200000000400000008a000000020080080000000 (by simp)
  refine peel_all [31, 43, 53, 85, 87, 91, 122, 157, 174, 183, 205, 207, 231, 234] 0x4800000a00000804000200000000400000008a000000020080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000808000200000000400000008a000000020080080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4800000a00000808000200000000400000008a000000020080080000000 (by simp)
  refine peel_all [31, 43, 53, 85, 87, 91, 122, 157, 175, 183, 205, 207, 231, 234] 0x4800000a00000808000200000000400000008a000000020080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
