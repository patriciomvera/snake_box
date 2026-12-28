import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1161a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c668cb)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x116a2b)) (.fork (leaf 0x11518f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10d19b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a433829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb255d2b8)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10614b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6565234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1111a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1111f5)) (.fork (leaf 0x15629451883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11218d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc56831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1161ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16a2744a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc05792f0)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11b806)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235462855)) (.fork (leaf 0xe618c29833) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x111195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d639c71863)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10f18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4d62234)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x10815f) (leaf 0xb2d5e2ba)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x114a27)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x110a1f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11318d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11d88a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23344684d)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5d64234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11a804)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11218f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4581300)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xee19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422644b889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfae1908b3706450f8e779843d1de90f7e79d84eb1e7907a67a581e91e990f5e411882f10cd0f2e37e86fb033d070645781c087872a4455941c1915a067a0b8c1c1159505b60b6817103550f06438887315c90ece5348a7115c90ec640083af8fca218a1d6c3fb166e0ff21d5cad711f62e6447a42059ac608146b243a982ba11fc0e143a190ca2e4443143879166067a1bcc1e90a0d023e0478ace86af133c56c427b84f609dc0ce434f83560c643ef886a810b021456a434d87ee0ffc04a843903410d2e565815d08fe09821a4c15d084d0d1e56b87e911e50d160dd8aca86871d5c18c434194aa0c7219ec995132e067a18cc87510de06aa18bc611158d0c5627a84ca86270e141b5831186160c340ce430f8c2a2b1a17dcacf09ea02340fa42f9822604540d042f3811a2b3a178c30305fe0672177cac7071e0bb604080d684cf0a0413342eb958e0e3c04280d685d30c24183819c85cf0b7417181a085b73db47be426384c63712164c2631b850b161318dc08587098c6df42bd84c636f20f7c1ef19b90aee0f78cda855707bc66c42a983de335a153c1ef19a907ce0f98cce854b07cc66642a383e6332a150c1f319910a7e0f98cc6844f089c658429d844e32ba14dc22719590a661138caa852f089c65442878016328213fc239189109d611c8c4684e708e462242718472310a137c13d184d08be1178c1684db08bc60a423184623022127c231180d08665fc824f04322faa135c24f17cd09a656087d284b72b0c12d426786fa0daa132c1091591098e6dc80011b7509860db8aca84bf020403d424b9332266c0cf403995a60abc01c82b6846b307c610822d8b3a2b32115c5b915ad089e65281b1194d07ce6618cc502c3058456741f199662c7465a41ef99a206d466941ed8bbe2b4207acc91191e318c58b8c6481cb31e40728c7a8017002c6458c7918f604fc00582290472322c07a8c391892316c0058239027a322c07a8c8d18e231cc6318c6518ae311c12f8c36827f313458a8c4e81eb31ec63c8c2f161630c2005c26101ea08e46258229187a08d4616822f183a04fc0f781f103e6089c0f6800b1ef63de45d6400b80162eea0f6c1ed1791089e1158bd283e7089c5f041f183e62fc20f7c1ef180104fe1168c0e81eb08e4114813d045e08c462f8c61189a313c6248c39187630bc6188c29182e302407a821903e22fa45f58be517b204fc5eb40f597f22fcc5fa80f50495098611c8229027a31d463b8c6318ca094462d8c491876097e6138c1f160e3082128cc6518c631345888c4e849f093c5ea81ad17ad093e0f88bd88497188c5644239987e06cc6204229827a08d4615413d8472092c114821903e22fec5fe8bf517d22fac5f28bd9027a2f5a125c231181508e61178c18846b08d4118822d181908d61178c1a8463300c0018c04845f30440d78c12845b07bc1148bfe83df07cc0f78bee83e7089c0f98bde844f08ac1138bd0845708ac1168f791eee2eaa116c00b177108ae0f68bc6845307bc10c8bec83df07cc0f78bdc83e7089c0f98bce844f089c1148f771eea2ea2114c00b176d089e0f68bc4843307bc0f88bda83df07cc0f78bcc83e707cc10c8f751ee62e9a10cc00b176907ce0f68bc283e307bc5e581f103e63dc47b78ba283e7002c5d841f183da2efa0f7c1ef03e23dcc7b88ba483e3002c5d941ef978207b65618bbc80172afc5d7400980122d6400541eb80122d5c00541e980122d5400541e780122d4c00541df80122d2c005400780122cc40054005800a2bd400341b5800a2bcc00341b3800a2bc40034003800a2bbc003400180022bb400141b180022bac00141af80022ba400141ad80022b9c00141ab958a2b0457041a195862afc56f419f95822b1456e419d957e2b0c56d419b955e002a0cccaa90015064e515800a831f25dc005418b92e6002a0c1c7fb000d05fe3d7800a82e71eb400541718d36001a0b7c697000d05b62e3800682d7170c00341698b82001a0b3c5bf000d05962c1800282c715e4003415f8a7e000a0a6c53d0005050629d8002827f14e4001413d8a6e000a095c0070a6a0012094c0070a660012092c0070a62001208fc0070a5e001208ec0070a5a0012081c0070a56001207fc0030a52000207cc0030a4e000207bc0030a4a0002079c0030a460002078c0030a420002077c0030a3e0002076c505001103ae281800881d3125400440e787660022068c3af0011033e13a8004819b09cc00240cb84e20012064c26f0009031e1368004818b09a400240c384ce001205fc2650009028e1318004814308c4000409f845e000204ec22d0001026e0b98004813305c4002409782de001204ac16d0009024e0b480048123059c002407982ca001203bc163000901d6051800480e702840024071813e0012037c09d000901ae04d800480d3025c0024067812a0012032c0930009018e048800480c301e4000405f80e6000202ec0710001016e037800080b301ac002404780d20012021c067000900e6032800480670184002402b80be0012014c05d0009009e02d8004804b00ac000402380520002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0x1182137c00110261f9c3dd41eb83d62a2c55641b1949e295413783fe828706c41de814702850c2e18584e280f706bc053808d00f508a65278228875b2b642708420847b10ec1d64233800208f41dd82328787256c4b48967091e0dc2004c009078512065398a7906922b3a1f8c00907e10e762408009073a143c28e4175836a10ec0a981c5029205d2267cad909a62d24267410982120432052c1b30149132e2658ad889ab135456c45678e2a2b322b2c71915990c7618e8ad48abf00043dd451783d6145a06dc0db158d156e3068ac68ab3183c56345578ef22b422aac8fd15ad154e00082328aa3211c569454f8362050a18dc31b15a90c7e18f8ad486430c8456a4325864a2b521dac1df07690c8e1918ad4855f06bc03d40d581aa2b1a06fc0df158d035e06b8ac681b3036456340dd81ba2b1a0d6c2af15a500b60d6802c837b06f456542ad855a2b4a0dcc1b9159501b6001806c83f307e456741fb83f62b3a0fbc1f7159d07f60fe8ace856f0adc56942b5856a2b4a158c2b115a515360f58aac8a93210c569454791e62b5a2a1ca3b15b1150651f8ad88a7f0024559453d946e2b6229dc711159914e65208ad88a6f28f456c453594722b62083c107159104160828ac8899b133456c45278c7a2b22221c1af0b0910fe31b8ac8853718fc56442738c762b22118c0090a3904fe21f844315c502b614d80ad1932326c6488c8f01ea04fc0568c9901ea323c6488c9b0c9a31ec63f8c69046231340f68c4e827f2b1c08d8c7918fe31a41188c4d0166313a056c52704e631ec63c813f04e631e429a8527015a08c46358c5104e206ec11a826d049e141c1358be315f62f9229ac27318f2149c5638c6518d202b4118413f98c631a409f8230815b31340568c4e8a6739fc2398e8085232b445bd877885170a2c148819c8a6302dc05a819c8a5f2b2c0a881c502e114b668886d51a2514ae4b1880310d50ea602c802b0751042e0858ac88a0f141c5fb427384e6320a1efc3df1e8114a61ef8f3e8a4f09cc6424235846a308a0ddc1bb186514964208ad28a4728444fa819310d10b9671582e51c591486178838106e1147e00281a08a37367c0f78d9c8a3335cc6ab8d4e86d338ac43b8e2c862b0da4587837285670acc569428782ba10ba13ac247063909be1238ad484a32b3c0fe81f5085e019c1ea405780ae159456441bf837e2b2a121ca4b148e2b9211cc5930b1a2b54563838101ad08a652a8ad5048e0fda113c36f167a0da2112c31515b107ce121843907f507c6242817b08b907be56881ef044a1e7c56541ef8f462b2209ec33115a9039635d86bd033d038e569880513fa211a05ccacd0e322dc438a400b83e214640f781f3045e3304113827504de002c09e8229047232846478ca3189a09440718c4f189a32446478c1f184202e42f98ac681c7309c61d80e5189e31346488c8f185e30c40718619159103966248c37188e317463880e5190d09be1378c57050e03d46364275850e03d413a8c711912002c651451989f233a20f8ccfb19f214640f88cea8a3308bc65e82a505760a7627c8ce6845f0a7428c8273191208bc13a8c728a33327c1398c8318f231ec64e8c911632323a139c22f18de31b412882318432314a117c21904de316210cc2730a32146c11782310a0e086228dc235184914660dd8c348a0f141c5648bf30aca2fd2283cbf300ae2fd2282cdab000e36b2281cde5000a379a201cdf3080637cc1428df488072b4c4048df4874b100c5648eaf074a3ac2201ceaf08063ac2280cf1108e23c4a27fcf5d03d63d7a13fcf6500123d9a13ac26f18ba09fc0dd8229187109be13a84ff046a09ba27fc1bb186d08d660f8c21046a021456344f999be1afc56844f795ae375c3f78dd883eb07d456744ef876e0d32276c153038a06fa272cacb039201241a241bb985e023c61841b7991e324432f865b035501e656581b700f206ea271c58d0b262b1c56a84e1070208fc18e44d98e2e2b32268c87715a5130e2598759078112d63878acc89671d743b0831885eb0bf417a81a0895f358c6b28765159912a65be89f4894f2b64539898d146d128e4c28987033d1276402838515a5126e564863b02ce126632381aa892f2b4c15b803907fe0fdc0668095034112563c08785158e00f406c44938c262b1a248c8151036067a247c0ab1591015e2b3805715950f5621c843b03410f4e1ea83d30339059e564863b02ce18da246c091013610b2238c471140a2b4a1d6c1490759120e2188b210855083e6b1820f1ac911de330866315c90e1e45a838688eb174c49043df87be2b52239c913121e06aa233cb1f037911862e88aa10ef1117e0e08a3688b726444c7819e88af345c696445592c62482227cb5d0c81113656b8a73115a1fa4225c8fd16ca23da086c10d159111263f68a230741111e1dc83f288472b2c0b88b210689107e444841e83cf3c940f38f2688430efc26a441f8c9625ea1f6cad70fda29cc1f6410f95920874087441b821e2b22084cac916120422115c36d168a0da2047c08f04562b2220cce4f1cc9105e75d81df1d79101e7a38406882b2d1c269440d877e1332205cad10bba2a7c3bc41e983d23d42203c1e91e9d0fae1f58ad4880725b456b43fd94de299c57243f389c213521f8ca9314de1e8455943ef8b9e16121f6c1c111e5)) (q (ReplayFast.packedGroup 6 0x5a40d5467587c63bea339c2fd055919be7738ef8846b14b467f84fe843313a428b40f5843203d411a43e987d210ba336c0830b8900fe16d803f037519ae7058e1e8067036c01980d6839b34440e68d128cd306842e280370bf9112e2258ad6826f13f427a81368ccf10ac59c842e8ccb0a7415d4009943a0022331c48b159519860fb842f086e0f5421a820315c5197614782890339029604580a48cb7269429d465990ce2e2c43446558aba219a329ce730c9f395472e46219dc60f8c2d38eeb1df61882321cdc7049a3722320cea3072a3a9230fc4370c3d150e6b1875f1ac904de29b8ba10a8504c66488c8f026204dc0d0463f88f22b8a31ece771d1501f603e82ae8c773a2c74d4639873e2b2231bc0530bbd060e56b87df0aaa060c436462f863206ac3ef886c8c5b0e041b546298fda2864436413d827a0682313cf1b09163c72310c575082e07a42bb829d080e0aea30fc43515c518763f287c5130a157a30dc36f167e0daa224c5630891038e569831903561f2c0714619886a11e421746178b1a110a2d6cac90c8a16b4293461588ca07c2309c5b3088513ae2758ad48c2322144408ae48c1f02bc058819c8493092456a460d942227dc4fa41fb83f22c7c0fd460b815e02c42e3460583b2075c1494601942217fe4fc89f48bfb068c58d81a88bf717140d14139827604e457145f98f821f642af45f7877a0eec0ce43d1933a0f4456c45f589d6138429b45f395960f7c1a545ef894a17ba116c22d158d17c60f7855688cf2b2c23383448bdf13ac29a43df842e087c571426995aa2b4c1248a0b04d20f7c50645ed8476154a2efc031016205e40164447888e2b62177c7850f022b1c05782ee8bb707640eb819c8b9f2b4c01a85c28b9b08fc2a945cb8f2a1dec2ab45c9842a155a0abc1570a9d171e1e783cd033917160e281c90341170e569824708de06b22e0c3c70b7f138426b427595aa13ac56a82f106fa09d22dec03b039206922ddc5e108850e561ca8ad485270a4c14a819c8b7326243f2855e8b6f16dc1c88ad48b6f24cc56945b58d422b4206fcac701be2c1406c45b1958e04c42bec08301b50aae7658ea7055515ce7418e948ae3396473a456f9cb239ba2b6ce311c8d15ae1358e1a8ad3381c70d45059c0e388227bc50509ed14766b48d7c8a3735a46c145159a7a354a283cd3d1ab1107e20f8d2c852f0a5c684450399de3422280c2971a0513fe6778d028807100c2b98e848807100c2b88e708807100c2b78e5a88070af42b68e48857b0a6428d8e32853309ac2818e1c84d7100c1358299057a373a201c4031c1109ae27f826b0ad6365227fc4f90ad235fa27cc4f90a3a35aa27cc4e30a0e3552271c4e30a0234fa271c41f09fe34ba269c0010fce21b441487ba883f0a9c27c8d18854f0a5c1538d0484bf06bc00782e904bd0a5e14f829719e1077e49d81df083d0fbe457858d035e1bbc2d983ee87bf25c43eb433b8a2a0cea10cc2190af908d610c8c7f046a138c64b429f84320a7c2698c8083cf079c1ef457983ce15e22bac5750af116be7788f008b573bbc78045a99de23bfa2d3ceef1dfd168e7688ee08b433b4476f459f9d3e0b122cece7d1d21166e73d8e908b3339f474745979cf63a3a2c9ce4f1ccd16467138e3c8b1f38a471e458b9c5238fa2c3c2a91c25098e6c482628b0b362c13145839ac235da2c0cd351a91002e0058d248aff002c691457d98fe0a7a10cc57d043231522becc5118d509fe7aa827e85773d4c13f42a59eaa3d6214ecf531eb102b60568d0c849f02b4685400b815a002c687422f849e33ca056c57d053a0aec15280ad045e32fa2bec24f19ed15ee1278cf484ff3d5c13f41e99e9207a21efcf3907bd15e679b83de8a533cd429445779e6614a20f3cf0f03cd15d678681e6891f3c2c24744179e12123a164cf0505910b1675682c485873aac16143a59d52105c1d28eb4882f105c76045739cda15c672b856f9c8a15b6717851b9c32140e2018e048553375415442a39ba60a8a150cdd1054113de6e6829888070af420185031b9613dc6ed45038a0637a2201c4031bed098e6cd826284e33664138426d9b2e09b2282cd9304d50af62b582bd0a0a364428d8da08a0b14146d7456b9af615a66b3851d9aa2141e69d85019a5613fe68a84f99a020a9e14b8cec853f325411a429789c613e4153829f196e324c14b44f989f23382271cc7d09a7314463341bb97ca06ea16dcbe3037509fe16d827f09fe3d8a13fc27f1ed50b6e16d84d309fe3d82269c27f1ed1079e0f38f230a023c620f3c1e71e59123e2478f210a023c5a247c1e71e550b261648f1f0a023c52164c1e71e510b1616283a51d710b1620b8ec485870b0c1d28eb68587105c76142ab85560e9475942ab882e3afa154c2a9055613dc6f142ab8a0637c2154c4031bfd0a8e15182a909ee3782154c5031bdd0a8e2018dfc85430a8415184f71bbd0a8e2818dec8543100c6fd429985320a8427b8ddc8543140c6f54299880637e2131c2630532146c6d442998a0a36da138c2c904e2146c6d342718a0a36d2136c2c504da146c6d2426d8a0a36ca135c2c304d6146c6d1426b8a0a36c2127c24f055602b465d82a2849f13e46724235846a0aa41508299197108d627c8ce2837709c40dd823504da093c135850688c325a456b442183de) (q (ReplayFast.packedGroup 6 0x2b22116c6b315a1030e3f28561033d028e05180c30645032606780c90645031e2db822d018e0c72176cac7033a183c176425584aa154a1a4c75304b2218a0c0c4f5069101460c080508ec3029c12f46eb8dd62b323afc5e10bca067a3aec1cb038e2b8a1e5c9830796290a3accad306fa091c01c4757804e010c0dc475599d6140c68d8d1d039a33f427f474d84f21d321a3cad7115a0d1a3a9c7ef15ad1d463f68ad68e9f22c456b474d86fa0dca330cef9091d168e0da84988b07160c6ad8d4e82d715640b5855a8b43198456742c5858a168a150c2c50b4109b613682a0849f093c68f46cb815a34822d1c6cb0b451d2e3658edc85530e947418e9885470a8c32182a91c291b361518e108cf30a8c70743a5874a1b32161ce9d058513f627e8ace8cc728943314215959a1e4410a8ac68c8303fc4cc84910c4219042af40a5803a02920eac28905fe19e206cc78101b102a627a81d480a302a4028461d901a18722e5c5cb15a116e645685b887e7263456c899307e51cee27a828684bf003412f46d7809e1cea13bc3cd04ed178e45485e28b4b21f417a88870dad00264b280088b131b9c2d285890b75140e2bd85028afb15f4563410b9592022c08547499042207c0cf474794e614e23a2c3d30aa51d0e74d82c28e830f444c684cc886b11ac21a83fe8e7f17340ce45c1878a0f1c0ce43758b7e17041e2819c83db0e7c1ba40b3816607b4563410d9592042c57f810c8a97152c2d0473d9c06382a39dc0a902f21a1239cc2a7083e115c0e68cfc8e631cc456a47379592042c580841a8e6b3a1c399c6cd1d2e0e920fdc1fb159d1cc673f83371d01048600e801b1922323c0988121158e1a7c564472f9cee18ee31d82c28e5b0da4569472b9c562d0c71645738ae60aaa394ced90d311c9e40f80e48e4b201423889f48d5b10ec0aa8666850b1ab45634135850a2024569412f8c3e04bc09a83d48e47032c0d047219aae35b236dcac718ca1b6a276c4ed15951c7e125881f0abd0816107820515c5029617c80a48aab109c062842e860f2294454819e84ef0c1c11d82770aa91c7608b8119027e0be238dc23b05710ace6b186af1ac90ac656982b316660ac237ac33d0de9029e05380a903391c663658eda8e2f1e0c503854c8e2b11fc21747138bd617a40cf471195aa09140844107820a2c34083470f811e151a116c5b70641042656a8325160a0c7a025c04b02110216042822c8dff1bfc565470d8dd22b32385c09508551c263f4855e8d4b012435247079596012410d81708e0b293c52147018fd21c02381cacb037a2bfc0df424984920c72380c7eb084d1bfe02486fd843a098237cc5e715911bde4bf86f594e6290a370c97f0dc11bce148855703de05c206ccac70f0a00dc06c46f18efe1e140d146ed8816167c0f783448dc7052421d840084cf144413346e194e6070452146459c2e38d471b83691c0615a22f1c5e30c25075656c84fd15ae229c29b41d39a22344c0e981d50341126632284988683091c1a046df822e046457146dd819e0682206cad909c21032347cee30b4e15d40f481bb1dd63bec20b8577080e2a7434746db81ea0a7c08d8c788db32b2c0a981c503791b5e0da81aa8d2b24ec4a38ae48c8309245694621849a1a542af459f95a2177454f8290845f0b6c67f8acb19d607341178d071a3506ee0dd86208a9719042cf42ab8a96190415542c983760b221d2c641074915ee16d857a89ef190c27b426b85b6190c01f826b1c410a8632182a089f30b6c01f84f91b050a8e32182a28b0f190c2c3424f85b6093a36ac2db045d0a5e01f82db052d02b616d80ac85330b6c321803f053115ae01f82db0c8615aa15ec03f05b6190c15e8e468a0300fc16d85008d9f00fc16d84f91af9107e16d803f083d0a9e16d803f054d0a7e16d803f053d03d616d803f01e9138e16d803f09c635622c0c00b0b0115d60dd857483cf06ec0f34579837615e2247c1bb091d105e0dd84168b47152c2d145a18a961682161c64105850b163208ea105891b362a58ecc8d97152c76746c98baa17640cf447b928e1532126c24d15a9088627d847b0746088428782308d8b17542ec824a8d87056c2a746c182ba07f235bc5191a6e3502358c9f713f62b92357c7630ebe06aa356c0dd15ee036a354cac90156042a353c0c703411a960dc8b2702e11a8e13e828303391a8656a838107d51a7e648864d191d1a764ad89208d3705740df42e585ca387c7008e0a8d3306ec77686750b5e15e420b869783d215dc203868e8d2b2004403819e8d27144c56c8a9b15a1189e4fe89f48aff11844ad822a80170b6c2bf800b039a33f2005c24f0015152e76383d11d910b6e659814b196906ee78e86270cf900fe34981bb007e2b1c2a582da8d272b4c16d80410375190e3218ad48c833a9475186410d230e44563468f9eb609fa346c52d19d51a2e23e84268917122c23f89f48237324408d8c8e8d13013c4b18ac880a3014434246879532260c5214685806200b209dcac7071a04ec06d468396be156224dcac90356157424d402f805e0114016468188fe117233eca1f159519ee3f689c28cef19dc565815d10d621b402b848b04c119e611f85548cef287c2b188628aab09642a9439195aa25241c88ad2811313d426b407d811201f2004ca71001105a62a381830aaa) (ReplayFast.packedGroup 6 0x1d4c12d414f80ea053a036c037022a0724024806c89ef215c27b488186021ea2354cac90dbe1aa2025cac9022a012a328cc91191e1944098455386020e0430d425384a6154a43fc2f904c900b6141802c90f7075c0ec86a28ce700ec339487982f205dc0ce46cf8d9e13da016c179005911462288ef290d307d403381fc90cb35b428d484f8602213a3bfcd4f0efd13e67348e7284db13e4136485f89c20ba4266485d92b618a2261c7ed09851ca66b18d65095e1ca242dc5c10999115e22b850690af34dc367485586021d3223aca99101e257c23a4403882e0b2420143e1882e101a1edc3db07c2069e0d38af7034908be11787e28eab1d543f147ef9c6e1fba41ec9fd0d761af43d3883c90a726d44d4880a83771c640dd4851870a0ae214ccacb19fe073414c484f86fa0dc2421ce8710851e3e5458a010f1e11ea412c5971cee2092332c1e90cc9049e6488127191d14a64c18626880f079c16481e90a520a94203827e909b0ffc58d83f88a2f1e5433044dd8ea615da1c4c46d09ba0e24109851690970f1c2e0865d0bbd212601e846f070a1a8c15c466196fe155a328c0050ca108266b18d6504121982259c1770965041610e8104841b358c6b282b3041a082428f46998e861c6434c48478e963baa422c3fb169e0fd20d5ce2b1c5a1e0c0d5484385861c6240ccceb159633fc0e688188c8b1fbc39586449083387c40d483f9536198c4c188050c4d20f6251880a826704cc09748259d16152c3a187190d1d208e6c2827080b3016439148219a361f8a40ec1350f59206e71a87ee903313fc22b48119cba39ca405cb7f13e91f4e40287d288a3114477a480988ae350a403c4570a291ffe04981f88ccb199416487fd8a52101a3fdce0d1c3d1fe671a87ef1cb90ff61fe8a428fef360413647f5882e1a5a3f8c7f115a51fce4be86268fe30adc57e82b488a711c44fa445188a2114c0d045258a8a14923e9c97d14322dfc313477b8ef6159a3e4c6d7062112ce0eb87c8868712cc1a147c78ce226ea2b6c5690ad91eb656983850359041e0838ac889871244261440d95b20c04206479f9ac61f2c6b2475b8d562b4239ccad115360a422d6c3ff07f613ac2d647298eb62b92365c6ab15a114fe67e8acb0a0214fa18bc5a70e320c5a346c48f0d2d19863e581a08c872b4454d879e8807079c29484028a7f115c3468304893725ac29f411f823e126a18bceeb1dae3bec77386610d2d00d63e68035062d15ae2b5856c8aef21a45ae886c835721f40d5439187222b42201c1e9080e19921d2c577080d0c163e387ad0e710b6e3e9872885570c143e387ad074900fe18287ad0f8e1b2c1558643007e0b6c2018e948d1f1f4c34746998fa61a620ddc7d3037515b6182856c84d71f1c3d686cb04d513e63d687c709f1164e182859288330c1420c42978f5a0a5a2b5c7ad0f8e15aa280c7ad0a011b3e3d687c70d9d107e3d687c7083d0a9e3d682a681eb1eb407a44578f8e115a271c7c70f5a138a2c0c7c70b01002e3e3800b1a6a352a0f4c7d303d1101e3e984068fdf0c1472547eb8f8e34ca3f1c7c71a611f861828e4c8abb022c0fb444f889e149a26ac9670aba18ba261c9670ac2218a1a1c4c306860f02266cad909aa2cb426647dd86d62c4c1b9439188fe1acc5654035872206b2016c035005916b60a5853a857b2b242e889670b5a126a14cc7c7060a1eb414c856d0faa0af234bc7d30af21a5a3ecc7c70f5a14040e684568a37146c13641a9849a0c6a0a7c0cf01360682021c0270086108a023c073008e1c8a04ac099012a06a20a2c14f028a153a3ebcad308de0ab23eac72b1c2d1f4e7a184fd1e890c167208ad5060a390a28ccd5d0a311f46566886f10ea0c642ca816d0f991f3e0f785568f9b0c5c5ad830e8c7302cc2e8863904551f2e1068ace8d731ae40be8aca82db14ec0b685668f93051c0ab47c79a4e1bac69446b79a9e356c35b47c395b2138418084cc8f7f08fc30747bd8e323baa3ddc8131032067a28ec51d09ed1ee612384e107fd1ede12383f48f6b358c1048d648f672b1c041838f05091ec61cf80ab06e11ebe0cf83070abd1b6e2488658853f1eb414f86da8f5b31340598c4e8eff350c6ab877e8dd71bac56847ab8cf2388a206c4e1077e103459684d48f530e04055836e8f4f2034408819e8dcb1b94373819e853f0a7c07a869f18f51e960d0824506991e8e563811501bd1e7e568878105211e6e71582f51c591e661368d6d1b01025e04b81a08a7314e429e4797829210ec1fa4793828e0fda037c31d00de0c920adc15b02850e9636583a505b6190c01f84031d3109b6365826c89ef1b2c27b42718d9609c22c2c6cb0b09098e365826285331b2c14c456b8d9615aa15ec6cb05791e4627083b907fd14e65c185388ddf021422186ef159919b61c78ad4816f263450c89f4805b02dc027802c89bf0c9419082410cd9136e26d84df0eb9037e563803701bd10ce0ae84328f1b2b6454f878b914e14f23c3c6af15991e162a18acc8f0738ac4438e2c8eff35bc69b85148ef302541ff47758cc628640c0473781161cda385c1550e151dae24481808ed32b643a7853c8ecf13ac27085408d97363c10a8d8c815b1b2c05687651a0d02b60568d1e8ecb34446898cff165633f232bc5110c5b0c0431646518ca2195c0d545b78ba2)))) (q (q (ReplayFast.packedGroup 6 0x231e1be8324849f093c68880ad0daa33ac5948d12842310ec10846a78d4e2b1a136c41f04d900d601a8ac68ea30e7c23087510741107e20f88e29167107c48a487f81f221fa261c0ef0985214607780e48e6f231c56546c391ae2b2a31bc737159115064c0891689970a0442843cf879e075c361441595b21054265430995b215045cc853480f70c2403d421984260862147c28f0c6d1e3e525878e8b0b22cc2c2413d827a39fa48ec91d11d508d611a87548b9f2b4c1be85ce8e8f1d1c56c48b58a220a04443445f81e603fc56c8a7308bd1ede00c801503a51afe0f781f484d3064c13445ff916a185a114c4eb04522b545a687b6884f283c2ff40a18d7e2b4204fc09f0142109a0ddced3037500ce10a878100651be610e86f90be10ff612183fc9107220c569494b9caa15ba4a4c12f15a9242e0da8532812f06fc0148096916f22dc56c41df9216255c0ef464395a21ba4321468d9df23cbc346443188622c8c2164211958e10e417c857d0426084232bc2930cad25161df8614928708fc176494195a222bc45680e4927f0dfc1bb875c80c701ac03181f680eb01d403481f6927b0dfc1bb861e868b0914426416b90660c64417816a827b3a04398813c8267021404183d50b5904be11d831c809b01341a2412d825e04cc09683d48afb037c2be83d48d4f2b541c080810a4a0a1419080730d4d24ee06480a30859149656a838101020c72071cad30632201429280e2927308dc12a454996b61522261ca1909850fe611f83f883ff01d403481fe805306fc014826083732c940dc47b187021ec249bc9fd007a2b4a499c06f00b20c923a2c745033901ee040807a925b22e4568492b8b8e24a612b876a924f39e42ce854b0b4e15d40f483a5082e3bec77587190e86247e27c8e8c8ab313ac52784cc81370c3c2ac808501360c7248ec8210a5a1d5248dc6b515a124662de81a0922324344888ae4922f1f14384403f807e3952468c8d10341245647187f68e1f1c3c20d491392b60eba484ce890e651c1637487048e6f087439b4907810a0c72482c23f07ed024656581a10b8a024438149038d662b42480cacb0b8a06840a9870291fb057410e81fe91f717140df438780ae218a137c5eb0bd20cf40cf838704dd23e656381c50b8a0be447bc08305090a2e1d988ec80a30a2c02848f588ca1e4a479c0810509125e037849691a7293c46948ed8486290a469c8a70ded1f2e565817b090a235a1c9c8d315b102963e580a484330e4c10c48eb8af62b2c67f8d07118523a64ad88170fda218a18fc07500d60c7a473c46112be0dba193c247064d238e14f857b1a0e20843bf438b9df6105c1c544438dce110a470cacb037e15542e248df9a9e1b3a082cac9011a041246ec2450b891a5e5648c7b02361402348ce0111090e2e2bc8697074a22e414e409b87161a42049c09b012607da46dcad91532229c25348d9900a286446a44759262229c23a48d78392013423348d58fda259c431421b88de086c569421988da086210dc80508e2119405b412395920f5430f80490436048c1324639851a18e2409c8130e2516be77185ae91a713d41ab48d187aa095c2184077812601dc42247798ef20fda467c15d159d0bce17981f48463088c11848cd94f6126a465c257085123262e281c280a301440ce436b8c1e0daa38ac15d0e29073e0e78ae2873b13ec10f839c918f08741a5466f9dc60f8c33740998126026438148c5959e087445e48c3839a2082460c5b30a8d22fe02b8055087d22f656784f502ba07d2219c4f508651b0656784f50d811c866a087210fed08d62818821046a1f8a43fc33d0e1101e6564807910fd1cde56481130e6d22ee0a9843b0ccd22e62898a9b15b122de29b8b9f0a69042e564811302150f0e1c286a3078522c66b68270915705d40d048a393320392446c679111922864fe88051015151656385450c8e1562334c017002a0064334489f9c72164a294c8050a5122761b48e02910b385c1b4856c86f70dec1cc836e84ff0bc444241e983d209fa421ce5d1dd639cc421489b8dd61ba4265444992ce1122428c46910a122666a7826c90a300f442844558bce115244bce87058507b605581ec912b1b3471144779d120b0a03dc1d900f50aee6488477191d0a7614e82ba8b3f2b4437487810b3d039e0738ae29127177c18948918312108a447c0f509fd2236711888b9c721faa444ce690add221e180888586fa1f723e4c0ab0f920daa09ccc910272323a3c1c81b0fde1e0c2b482b30a39220e70087e090bf15cc16d47f59cf23a2a3f0c50506d2206a203cef9080d1d86567802d033a1abe0ec86ae8abb1f2c2ae8ace8423084430f46af959e087417d44b58d5e12d22d7c74b1dd60f8c77d85af0fe9089e188822689bf2b541c784de8e3f003c00887608b0b03cc07c871e85471614151426384c60a8a2c3c5850b0d0a96131858683d307a4152429d83d20a722c9c7e10b25215e3f08e628fd71f84730424f849e1faa056c0ad0fd509c66c382708fc734743f147d18fa22b1a1e5ca9b0795207642f8ad88f9f201440e46398bba18e2320c0f90c81029600d80a48c4303e407f86208f9b0edc0bd84650d0117be1e885ee89670f1c25943898a120e22330c66115a11a263e68ac6845702cc3e74023804611840128689045507561dd81d484b7) (q (ReplayFast.packedGroup 6 0x1f9c31283468fdf01ec56747b1894212fc56b8ad50a4a091c569880502be149412681af0f0e0392312c6250c46218a28fc14702ee1e4c46e81a686ff14241bf836e836f0484093851f036d10f60a381a687ff28644e1843d07fd1ebe5398ad68f3b005c0a48845029e1ffa3bac6bd15a119f63ba867c83732b2c244815d065e087402a81b88eff33fc127800b045e351c2c18c65053e20646a1851910460a8c2c885931c72388c366877f0fed1e1e07f81c110fd1b3e28e86cf0f0a271a3aace550ae2255a360cac70c1e23ca0b1c16310c51916322881a8d6b2b2c3ae817b0e051a161808ad48ad3206c3f787d50ad107b61c281ec8cdb02143368948865f2b2c02a84890df9096612c876a86530cbc194875c88bb0a04288845c8d0718441e082b082ab055421d842a89271a0c249412b82561e1a325c46f15aa091c3c9837d0b9e0bc424b4635837209822c7ca210f422a5c466438b8e320e2a179c4fd05e5162e3598ad08a5b2b2c67e852d13b9150635b8822896313f4258853c8a7f20342a0429b8c96256414d42d980ae0b641d042258bb6089228ac53f0a2913fe3608aca897b1fa43d74181921604f2062cacb0e76060406280668873244473f443192fe1c121c6c257087210c21b6c58b0b1e1f547114101820231e407a875513ae20643598ad0820304041b68ad10d6a04021b6c17d15950c4e14f84fe83470c043d84101959a27ac14f8c6501ea31ec3758acf15a217443c081010cc207bc3ce8acb00aa0a42080c9eb053e3194568878101ea31ec2e8838d0626068c08043138c6a2b4a148c15d1399068e5678ad103ae27ac14f8c6501ea31ec3758ad7046a068c565815d01ca072e000876083471acc568410190ce27ac14f8c65159e2b443c080f518f617440eb8c630dd602ac08089eb053e3194568878101ea31ec2e8838d0c69040656983850626144c25e85090a1a278c148837103de2b2c11783990202068c21181cb04090c4e1c280ab06260db408086848c6b2b443758661100a18d2433c9eb053e31945678ad10f0203d463d85d1071a1bac09a89ef10f62b4c33086358f3a18d4319822f0caa219c0d1886f056527be0eb81d90cb927ae3aa8ad113ae1acc40c49e38dd6144c2ab49e18a1214345714227805a089a1f2c8050c5d041e02a839f020d0f761ee83e5034d0e3656784f50cc60ee41c686b315a10e36565822f02ba08740d1879f14322382191cad501060cac1c683228e430c0422346fd9596057437e41a39a9e34dc6bc872081a701bc18e85c501a6068a4eecd071041276e351838506d527666bc882293af1dfc6bc87f68f6319743d842af81020aba4e9ca4f0151274600e801f003213841a2498195921104086484195a60e4423787930d451f6e19583b48f831f6c3e087ae8d2b385c1b488408d1303bc56687810dca1634338853a823f040c08e811e8933126434445458d2a15123f9ca19102e202a35fc80f0fe509ce139829b011e1afa360c151038a1d5a15ac24d0569019e567815d00521b0445e8067130107d6567815d117a07d427e853c8e8f1d1c56c46898f021a224e6c9cd1595058e0b1886c939b122413048c19152230220acad909ea105226ccacd0dd21362129c9cd0e9108de11b8252939b1b9411a49cb9cfe0cb4740478988e224dc0d6454d953e27ec3c48935149215324e4cd371131026e565875700ea1712020c0410135126e53d87a1142e126a4bcc97915b124464888e8087eb05241fa49c78f6a1942310c9950fce1882344c5950d112716231868083a3074457149c184860c224dfc8af0c2526f64cd824b0382184a4ddc51b159a0fbc125451b89d61384184439195a60e3c01e85c2861f2b542738333063500d61878034809b2b2c0e4804c84db0cf43a342358b1a178a0e9c46307221172002c3051a6e145414f82350efe2b3428d826d0f3e0acc00281d293732b3c4dac15d04a11c763a18733088b0b142d744418e3a110422286de935f1aac56849ad82aa10ba4d5c06f05e91e0e70f881b0f0638b24d2cd571a9d264e3cf899287173bac2d4838a93430cac3ae499f99fe093c4758d470d6d06165658185009e1cda3c5cad9085e2b5c27e878a933b08f44ba801d0d35258e285821882cf2b242f3896302cd265e18085be93270acc56780030f6a06823abcacb037e2c0c0b8406580ca01c40fb40e99596121c0ae875681cf03a40734991833e1f943d7498b8dd61ba411243fb828e0ef41fd4979930625e24c4cac702261eca299c533000604f24c0c09702a606824bdc245087216b232dc9a10cb511ee56680b90686296c503847a92f3293c184497787021a6a03fc07f010e0aba4bac23d01811b5e14a86d692e7256c436465590ea19524b8c6b90cc62df4361496f959605e410e804f0a5d25b656c84e107720e4a4b5c30115a925a604781f892c313d41dc86ac83f701940fd487d81e603bc072474794e61d1c5c1853c8f07206c3c1887d1c552576399895791123a221a2c3b9018306841ea8344817702ec060831c92a31ba43c085f0929f2664428824a87e328841f841c3843a01540e1494d88ca08f234dcac705f223dc0d0402380ae008c43143f192de0fc22a8cacb08fe1a6a2a4cad30a92154248bc15d00510c3e187868900822b4a48ac149038a069a471cad90382129a46bc17b0d01) (ReplayFast.packedGroup 6 0x2b5412384e10a491a465648c790d3e1402344c1cd104119e64a989231241192e0e688068c4b2b3c2ed88c48c47125c35b45eb8626201a2f2c95b115223fa2c9c7b90ef21b722bfc15d0e761e2a24ec135093a205c3ee457b828e0f3a2a0c0f510421f8c3b2888e844f160411342438926125c2c186b7048514fe4638ad4852f066414b45399c761faa28fce3b10ad141e71d85928a0738e442b436d8d9a0db2269c6cd1c49131633c836c84e335bc13844c39ade1fda127c24f1a89126e1278d468017093c00540ad815a351224bc0ad1a8d124e056800a860b0c14283444f860a350a14fc29f0a05113614f857a81eb03d4281414196820502213c7c1033d03160628ace80cf019c565441f883e2722209c0110d8110463258ad2844b089456c426d84da2b62049cacf012626b2204c3b71389008e029802287ff1eec4c843f7883e226214dc29b159107b613c81ec87db03e43444107820e2b221e2c9fd0f110e9e52d8716828705dc0a1439b8d562b421cac44f15910dfe079878686ef14e456c42d98cc60b621b7c493158d0d1e56b895f118109a654a849a81e303c4261426381e62142095c11d0255060e4af8307124105be6bc829f0af602b45648c7b02ca046c48e816f04c6208c0c18269060a16d4675433f90061a7219ec29f19fe093c475816f1af2267c121426999fe2b2c5648c7b02361f62130cad10d560984111ccff049e08bc0b78d7904c6208c11142618d662b42113c583044d090e4118262844f150413141f387a2260c0f942239a8e1ada0ccc0f50af5060e6a38d430a3105be0058d470b0505965648c7b02360a5a0b0c3b7071905660ea860e828705640a141058d222b4a075ce171c3e1912074ced30b32152c39781ba81cf04b45658acf043e0574074806507a9036e565869b11f208743d180491121003e563839501b50036564839f001d001e1dc87730f5e003456385d50bb20cf43bb8ad70d76070452184eb033e1dbc08287ed0bba2dac2e880b3067e286435986ab0012124432081651596090c05b817d109a11c40cc81610a1a14240c1846112aa104c56a830115ae1fb43208acd1486124405b819908e213ac426816500122864073842710520ff436d800700ae24f45658ac9064a01bc06785c5159e08740b840e78f261de456a8301109a2b2c5648ad3109e0df43518325063a01bc07580cf00b61e942e2810d00761c1c07387d682c32b5c3f68641148613ac24880b708e20fdc0a5879315aa0c045668199109a2b2c50c8ac907fe05840b78301092202dc565816514322b2421384d3105211844aa86db06fe0dbc1fe805706ee001c204861f044609820b7cad306fa089c18e8461010a057c0b7856483072b5c3f6886d09a6060c134433f95aa14443b987af001a2b1c2ea85d9067a1ddc56b86bb0382290c27583010d662b2c3e68141159d09be20885cc83470f045728a1310d9059640a8708828318140444105801a2b1c2e886b3159e06e4564407984f2213a028cad70fda200456a857f02bd003635d80790a222b5c08280790a222b5c028800d08c2259c564888115a904163a788a7115a07043af8ad50282286456488b50f521d44569400d8d762b5c3f687af0a8e05942488ad70fda1ebc2a38079077e286435d8511001a2a6c08283ed034609bc146861484df059431288631592050436b819f0002190447a819c83471acc565416981e620543c3405180f21aec1df8ad7001a1ebc54f85e70bd217ac4ad8713102609bc564833d0002093402886e9159901461a386f5136e068c2328a19049a2b5c3f684eb136e1e4c1ff805102d1068e47a8acb0dae06720b4c67f02bf058c0b4410592fe2b5c3d7815f0d7607043828acc80f301e43598aca80f31aac54d8ad700f204d4402839115a901e635d80b710fa07043b981a30d7201e454d821b122a1ebc56b83ed14321fb4006833f07721ebc54d807914322b5c35d887d0382086c48a83ed0fda041456480b3159e08741cd8a9b0436245408a81130f4a2b521cdc10900ae01241d0846102161e9456a433f95a600f456a8247071e1f5c4208ad5071e091c25d84c5078e0f1403789db05ea25ca132cad315aa091c180849684872a6c4c68ad70f5e1aec43e81c10e0a2b320d1c9b10ded042613284610e1d01e60828ac9001a090c03c8ad5034612cc5674079889a2b5c35d815f03821ae435987730486041400687af016617743898ad515ae1fa42c2824d131a2a6c52184eb00f22b2402a884a80f321340848ac900aa01e419f83a70736084203cc489019e2b2403c821d159d04261808108889b26343d78a9b15ae1aec0af81c10e0a2b321f6ca9b131a1c341a3c76715a9090e3598aca820b17942f086bb033e090c0828ad304f20e1401e85c315a9090e56b87e9102a259c1f68a190c4904162f285e10d76067c226800115ae07042f38a9b0936263400687af01661e9c359853f15aa1aac213878715960c041c0824d09c20424037832d121a0cd456686e91486090c00381050aa60a3c25d89e1033a11ac28f410595ae23644b3862307d900360068ad4801f2b2402a8104801b0d1c54d898d0102003400782e90f6206bc56b87af016604d431688a7101e1d2456986fb071e290c1a08acc868f003400782e90f6206bc56b87af01661fbc56485e70aa60e044738a1901ca))) (q (ReplayFast.packedGroup 6 0x3a6567815d0ec200b400840139caa106479780e91caa222a008c01300221a8c13f462b9036147a222c5dd153e11122bdc60f0aa512b6498880f0305106e56c84e110b50eae0378974837706543eb407380e60faa02cc1bb0da233fc005867b0332341c344849b0b06380c31185871a9e2b3c02c8ad715b22a6c4bc8ed31e5e39a40f7805707c605741d584111e0607343108e171a6e35046ab86ab02fa35e4675852f02e2208c44781c9098a1eac40386d7027a382c38b8e1f0f06165c28f8e771d160a84347871905863a1c329441188b20d2a1d5cad91536129c4c6845f115e03920ddcad700b2380c734867b0da2015c0dd8ad9153625e40e68e9319fe002c0cc8d070d12126c2c186230b0e353c5678f2f03de0eac0ae86210c6a385c69b847f1a823c0c6ab8d79104613143d586ab02fa33ac211852f111e072440386d7027a382c38b8e1f0f061a621d5cad91536129c4c6845f115e03920ddc05915b22b5c54d8979159e236c1d58e171caa1b4467f800b0cf6066468386890936160c70186230b0e353c7698f2f1cd207bc02b81cd02fa108c297834b1a6e072409e8f030d5635e46758823111e13143d5880704ca106470585970df61e0c73b8e5d1d1639cc1508e87058606ea1d5c6d103de015c310419b917623420c7c27d0bd9016656a805703de1b4402c850d0a122d24569837d02fa108c32640e195a60df412384d7094a032e3ac87230fe100e65a48acf09662b4c56a803906fa21ec35180e10839030e5648acf0116019420d403995a60df45a484a5083a135c123846f00a2173c3f88039097212b42e080cb00b61e740d0405996fe2b54567830109ea111c02b86d103de2b5c33f8411159e0164569815d0c6a05f435d814d0cc6188452789830382290c0cd8a6901862b3c0ae888704fa15ec3b040c395921e54318862b07de1244061880b0aee0eac0c786b08a7f023c31244f39a9e355c2a1827080830c04569837d048e13841c880410b8508c627983a30461016656a83b900b1135e12384e100dd01663688acf082207bc02b817d0a5e2a8c3428ad3048e138423784d710f60df429f82b7084601bc02c44d7899a274c26b4411877210423b2cad5071e020420e4411959e2b542708ad308220c0443d808885cb2254172474f9c1615ca386c02f03411a6628f80e88cff144456982810f99074673f8e8103020cd419681d08c9b2b5412384e1094a01bc32643f190120fc22b4c5050ad119ee63d863318f1196e52786e08c93206c69b826a8c43057424486348b6b196c2a4458b82ba0d2c41f86348ae7134c37d45439a6e201a29cc30703590f1e1e38792894b2b5412384e1064910960be8422883b2b5412384e10639083620e84250c69001663d85411a6e35046ab8acd15920014432812704191266564808b0226106a23ec8010b71118e234837d0e35111645381ac81eb066407a8d0719d616d467f440f8a221032172c88b05ca14e21f8cd570dad0e2e73b85991d16152c3a1838a86ff091c15c433f8ade0b6a0b0c47d02c10b6e7468e8705520b0c22242679da61d542b887331d1a3b5c34c42659af22b2c0e6822f1012269436b424188ca2452066ca1911d102fe00e801f1142202c5698471126e09041c782ad05ea033405f886d08561fb456b41fb80e207ea0e9c8790b162b2a0c2c4e10999003e0428609001d00fe2b687550e661d2c72a856f007e1edc09e885e807f39542b687550ade1ccc3a582db0ae600fc2a1853282d304b414240ff85261f32079cad10792144456a830109c203cc56781410f9903ce3598aca80431d3c0108ad3077e0a04231851102f61a02028cad315aa13841be826480471264563402195aa0c04400805100420efc3a787e70a2203cc07f8a190aee008c0b481c115ad05a656a84e1000218844268169081e135a0b4c5db159d008e439887114322b5440089950fce144414a80230bbe2b440c2855f104e20ac0b4418581e603fc0e08ad682d32a6c1f88007158e265456686e90f1e0dbc32483fc80a32b5c4568acf1432074c5698621132a008456a84e1060205a456483bf0a22000456b8a7300a20efc0c289cf109906165398a190a2219ec044867f030901460a08050830b06142ed41d38a220efc0c381d282d3008456a84e11592000429883bf11ea09340b48ad6835b24c419f402186fe1c3412687c515a62b54140830106fa099c23481ad00421d943e28ad3094a0f4c02e82488ecb1d3c3e28ad308d2144414088d686ff20541bf8ad68e1b1d943868ad08ecb2b5c54c88d31599057e0af8ad683a70a040e9474f95a21acc565442d88522d442164255833a0bc412a45b98f8a16e20c3c18712362b2a22ec46908b91cb63cd872c8e5f2b4c14083908e2f227c37b85068a2f17443be851686572b543ae893f06560c82296c29f0a5a33aa387c5050fc214e472e87088c771c6409e863a8e133b8c49347059c16152c269868f0e321d0c7458e770df7222c29c86f78faa387a025cac9073e012a37ac663143e2b2c10e815d009218d214fc29f10421f8c3b283128dbb1acc56846db8d460a0c188869c8c6b18d456546d79a6e130c6a788068c7f121c31f46cd8d460a0c188869c8193032405184288c9b0ca42e240e180b622f206bcac901ae03842e8864d0729057e4ad815e8d831a8c14183110d3b) (q (ReplayFast.packedGroup 6 0x3c0c1b688950622106441243d39c1a387c322415182a2071448a83d3037911a60ce824d0a49118e3318ad5091602fc23885fa88bb16f41ea412b9aca04ac6b14103820604740d54453802a005c39643d38cc6114a1c7c0bd0bf90cce29b83b709fa1552188c88b113a1d3a11dc02115ae07b656c86e90e4500fe19484de80430084173803e82cb2b543ae84db0b8a020c1998320807f00fc3e98021158e127456a40c3925e0e9a010c03f08ba1bac5638057159e07640eb838f0ac200841c7831108ba2b3c0eb81d9007e28645638057007a07b436081650c1e030c23483d315aa08ec231818f09ba1eb2061c45d159e2b1c0eb803f0d821f4c1c88ad480432b4c3e980c307a62b5456b8021103913763e7887709b90e3e188845d159e075c0ec803f158e2b243b980ab15a61f4c32b8ad486231174567803f06222b4c56a8aa314321afc0ec86eb158e015c18080c315ae234c20d431195aa205c22e8acf03ae076401f8a1912fa2b1c02b803d08de0e3c18886c102ca177c2ed823b0e360f143d687f310ee13743a24311958e2b541c7803f102e11bc01e845d159e075c56486c1005a2b5c2ed885d04761c6c43b87ac861b125c35b89d885b71ed43c286510a0107b60eb887b1125059618683110d46177a01fc45d158e015c3638b7f02fa2b541808381007e2b4c5678b2d088e20144fe84c70956260c245873b08ce0f9c0e4806f07a900fe22e803f15ae2b1c0b28ad50602015c5678b2d03b2075c43d89db1126000405980e5088e1bac255866d137d00fe22e86ab0202319422686c7045e125c0e68ceb19fe0c4c40485190926160c4ec82a306da05f45bf81651d262b1c02b8ac918f6046c0558ad71cd207b41b48ad51caa154c20c8e17112a222c73b859d007e2b1c0558ad50c5a21ec567403f9c02382c70f881b1cba247c3a182c5159e353c37e821d0e6e35e469b883f0a5e3c0c27b8f31007d07b65648ad315aa221c43d8ace82cb05942b08ad508ba2b3c55185e70dd607b42e58b2d15a6203c35d8ad703060c1c180892f12460b6c30287cc85b7111c52789830d0e18341d9416583da380472a845d18ca11342498ac702ca1a2424b8583159e353c31189d90b0e131420c8d79159208740ae8ac7023631ec7008ad31546073463280570d8e1aac0be8cff03721cdc29781710c6a33ac08084f71e0620fc0e48e0b0e9e220c4428f311cba15c473c813d0b3a222416d41ed88ba07b456385610dd6015c35d8acf10f6177c2ed8001033e2b5c18585e283db2b1c56a838f08ba015c56481ed07a22b3c0ec81d702ba0874363817d02e200b43b080ab10f61ddc47c41ed95922b1c02b8acf02ba08741ba8acf03da2b5a3bbc23b04a91dce1c286c10f911dc663c84f68d9f31941898ac7100e1b3a24ecad3007a0e3c123839116761f5a212c6b3084907b656a8ac900f608740ae84f506021b4c0f6802d029a171c4ad849d0d6605f4211876d817e1712369c47f07920a52368c85910c227d206ac1fb01a903de3688d5680432a6c01080f70cb5117656784f515aa0bee1dc8996852b05ec22e40c3852a177a050c2fb00ae1db42e88acf02ba13d4564821d0baa176405089fd09462b541808447100a2a6c359848b0c690286567815d09ea1db42e8805701662b2410e80c315aa0ee40ae84e1045a02842978171039203021bac0570cc61b4c31a42fb95a62b54567876d0bba1744564815d09ea08741808887050621ec17d83748edf21a4464476d8eda1ba456784f515aa0c04223436b8d9a0daa3b6c781002619823b3cacf15aa0c0427a87670dd2111a3b3c30109ea1d9c00384468ecf004c3c0866087a70f4c14985de88af115c36b46fb95b2129c45786fa80431f4c01080e48e472a6c4bc41878dd61ba43e141299076061a011c12900451bee56c8a9b131a117c07243f19a9e0fc2368c1cd10111a660cc8623039a126233fc8b90aad19ee37586608ca7038456a464d8dd22a7c4694499901213ca173c28d0a222512009c76d0025061e56a883906fa091c483855a829b2b24055849880b32b24298800d0339004e0f7805700261b440c3834b159d004e56b805905ce2b642228e931e5e004c45c83691cd219ec3688cff0332341c34481ef00ae3c0c4bc8ed3029a1aac2c58d79044633ac5678623104605f4447862107c6108c2978e170392164409e8265112a227c2cb854b0d1e1c643a18e8b1cee222c72a42e780261444173432b95aa0df432642e78da2016440281ef0f02015c567815d0c6a198c17388a1107a163442989a30a750b9e00986d100ae07bc567850d0a122d240be84230a5e082e0e48acf09ea057456a820b09c20d1421b80630655082e0e48acf09ea057456a84e1068a018c03a820b06550ae656a84e108de091c1be84a509ae09e43bc82e70b2600ec15c40cf819e2132009c6d103de015c0be801306962b3a2c5c6bb11c5004e2c58d790da233fc33d81991a0e1a2424d81cd0d5633ac44788090a32208c56b80590ede05343b886bb0a723a4c1118f0302fa0da473481ef00ae25e44718acf1a9e18842978d570846385c36b81c90b22225409e80128b172b542c58301159e13d4223458b80b205f436881ef00ae0de621181c706022b3c0ae84f50b1618d44e8848709c217140318075064224fc49e820b84160de2318c28d03e1) (ReplayFast.packedGroup 6 0x65e02b871a813f0094567804787a2260c56a8ad703da0c041c084b31352268c270841d08de1d94252824712da021437188490dd6011c04f41658f02261c4c2875f100a1af425186e50b1a155c4ef86330f4211ec32c40b3804a1e544c18d370b0235e46a78e1716fe3cc45cd8e931caa07347818c7b033202b42c18165004a2b3c56b81ed15921abc059416595a638044028369054a1acc2c88cff0832341c41086b71a82208c339816518ca1aac675888f08ae201c70586951cba39e448f859d0e3a1d54082851d1ac6359409587630632269c2a44165804a1e544c18d37039a31ec0cc8ad30d6633fc68388211a8239542c080ad0b0635e470082a51c2e0da42c884191592046c7988e931e061a5c22b8e0b0d2a397473c891f0b3a1c743aa81ab0d5633aa059c02d07a2260c56a8ad703da0c041c084b31352268c270841d08de091c4b686db04aa021437186eb05f2027e24a853a813b0f3412c403f83f623da012c025013a12241478ad70f2a07b456a830107022b3c27a828915ae1e540f6809f004a02743598ad504ee09e401e8acf0912065c1478acf15aa09dc2ed827902ba13d4564896709120c041c089fd100a189c368817d12e21d740f7821f007e02bc059860b0c1e24ac21f876b0e7605144b482d305820b540a781a10706119c0fd83b502c9065e0ef80af0c16183c43c876b079e0b0416a819705610a2656989fd100a189c254817d12e20a24057860b0f1624ac3b581d7028a019c0d082d305820b3416a821f03f60c5423385090fb60592144c15d09122b5418083810aa6142428682d702ba13d4244828f15aa0c041c08289059e0b342ed84670ed6171c040807d0192171216bc371072e0b5c169829108ce10b410b813f02c90c8e27a8489051e0c0425989610dee0ee43c588d1098201f20cbc19708cd077e56a85530a1a1ae401fcad506020e042a980790a120e5c16b846702ca136c01f41a588de0dfa04fc025051e2b5c0f6876e813b2b5c0f68ad50d261e9c567402595ae07b401286ab0a12143413e8acf15ae1e540f680250a1a14242898ad506020e044fe8805114212a424586bb02fa1af404e8ac9013e128425d85b903821cec072875f0b661bbc1f3831c813f073456b879503da00946bc85130d5620144fe84a9045e33ac67f8ad507020c04284850d159e2284245817d013a31e444783f115921b5424b86b71046353c72a83691c2e088c2c88419143a18340ae8e931e063cc404f8ad703da009428986ab100a27f40be848b159e057427a850d0a1200f40d2409f9c0219cc70586951cba39e448f859d0e3a1d54082888f09ea0ee469b8555100e1b3c28e83a703bd02760ae84f515aa087403d86fd0e06013c3ae85c7013e24e433e88e102ca027419141df8e52077c4c941a595aa0c04237832b07b2069213ecad315aa0c041c8846f0eca0cac13e86a310f210f2012cad703da00943128ace8f3b198c470462595a62b54259879d0721040e081881a804b2b5c3ca81ed15aa0c041c088051142198c50f8acf09ea009456486250166182c44d87a90b7203944df830b0966183a3d4c4f50e422b52312cad71592259c0f6815d09ea08ec4028ad506020e0431285b902fa1aec35e80e50ebe07041f785b30dde10fc14280c903de03ea312c4f50e422b5207dc06511f500960ae84f5043a22043ee8635013e009407d86248f4f0c0454d8aa30aa602c4305825904491e8e230895b1101158e5698e010ac51e7656a830104fa1d944ed479595ae1e5428881ec8c5f195431747958f2a2b5c1df81ec8f2b2b5c3ca81ec8f372a4c3d085568f2b2b5456784f50f9a18144cb478b851e1bfa3b3c1ef0eb908ee050823a8b6b0c6430485b480431d9c01047899c161e1a30ec6bd0c391e1e34a8e5c8c3b0c1c30e819e8edf0154567821d0ede1abe567815d0d5d1dbe4958acf0dfe057427a848902ee075c3b743878e0605c433183868dff171c12c819c81331bfc04c81a08f0b2b3c148806700a6176a3bece6907151de655181ad0d760c1a3bbc9e713e6218c22ec7e501c9100640286011381038656c80e104fa2b54237824706fa2b6418084e107721f0c20e84d700be1a8c43c814708ba10023b9cad30bba06b445288a901c9094e2e8825303051d7656784f502ba176c45e80c500ce171c02d80c880732b3c27a8ad3007211bc1dc852f0b7d15b63598ac902fa0cbc56741ab99fe0a6427b8d631aca04ac2b6876303551d16244817d0d851cde02986208e5b1af44f2818284a7207c12940e1860211bc270824707721b8c07047238ba22b5c35e84ac8e37196443587530cf91bde56c81d50bb625b20c2cad9060206121d3c947074d197e09081270689001632f80048d8f25ec0d046c182f60f7c3ae85508d7f002c2c18d37049d19ce7008ad31c2e0da4446466d84120bdc10245639c161a521a5c0570ac60d2a061ca8f0185049646f83d280472b1c2e8812500450e0e1c1850906e5140e28186f70a3d005600e801b002a2b1c05589768cbf324432f8c8e87170db4188841907150cfe1888e77067d195e0e68ceb0d9e353a328c46f131225d22fdc04908450c4670b8895062116f610e85b712a114de3398ad28a5f21ec02843e9826a20141c843d987b20fa226fc9df13d2218a022c045033908ae0df86f1045513761f18ed31c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0f7821d042e087c37c85c90d7a277c07283070bc616cc2c48085087e149c26a823b036a14241b380330b6204ec0d0813f0146120a005c02715ae07b45678025102e2a8c3b986b300620f4456a80a502ba13d44ad8381008e2b3c01883d115aa1e544c18d37004a2a8c3598cff15ae205c013877318ca2b4c05285e703da1aac6758313039a353c40385cb1caa35e42268d071042125c35b88230ce60da470b8e010016160c15285910832099470586951cba39e42ce89870186057427a830110e621d443782b30a3a04142b88093035e03bc45485e3030616240428319036a12cc270830b0d420614063819d0c1e21e403a83630e19024e6bc8c65089a073467f8d071042125c4c186b710463cc4781883d143a10e4734833e808f1c6c11d856106ea14241b384a30aee178c3a980850906039c1424031804e2b4c4fe8ad7004a205c5518773014a2b3c0ae81ed09ea1acc56a83010702027c24581af0dce178c0be80850192011c30585c7050a00c411c82150df203ea023c795004a2a8c40b860d004e2b4c56b89fd0d7602942f388a10e5a248c50e80c303da2b3c04f86e70b962b9452b85e3010a22a42c4817d09161dcc4ad8ad5070219f42bf875313aa011c41387c70631011e29586770476087c284836702d1009e01280a515ae009c0238985012a1b9c072404795ae07b41dc80470dce1ba43758ad703da2b3c052802702ba13d40128ad506020d5c275809310d200940238ad70f2a07b456a8301159e262c1b180a50bce057427a881712b602f402b83750eda109205ec6b90179025611a80e481272b5c35d87810bce205c4ad8aa303de087408f86bd04a6109c3048607057a0e5433884b512d1011e0128aa3102e2b5c0f68acf004e1aec052878102ba13d43598ad506020e040be82350df21af41ff83b91366135c24588e0804f2b3c0128ad5004e260c1e8804706ce0612023cacf008e009e56b81ed07722b541c08ad703da0c0426b8ad703da2b3c56a8301004e1bac374896c804f024c01e8025014a179c5678795102e2b5c4ad8ad5070207b4013836506ce08ec38d80bf0d7202f2013c795004a2a8c355803d014a179c567815d15ae07b427a86b3102e256c56a838101ae07bc37c817d0b921254231857f0aaa02542e280270341035e56b879503da2b3c049802515461acc05286ab15aa0e040ae80f9007a179c55180e3013e07bc2f185b30b92021406b40f9902e00f427a895b01f2121c0be8463042609f207cc6b911c102fe2f3895b03de059c21f86bb0d7a16942d9809f056a0ffa05ec95b102e1c6c55186ab007a057427a86b315aa038c4708663091602fc43184710b8a1d4c15881a70e160bd2013c0270379024e01e8025014a179c567815d15ae1e540f684f515461acc40b895b15aa0e04055821d00f600b400a85c7022226140b28093007a158431980bc8127024c331848701ca218c2f18753010a0bac241828504261102049c6350aaa012407e80930d3502f625185c905d6178a052cacf15ae07b40128aa315aa2b2403d80bd0ee600b42e380a5130a03e437380e481f31aec2ee878115ae198435e89df00260c1c08d40a595aa2b5c0f68acf159201ec0128817154602f43b9802d0b8e1aec10e815d09ea1acc1808381014a1bac373898b10d20d8c0ef83c5049a1af41ff40a595ae07b40128acf02ba2b2410e8817154602f43b98ad500f600b42e385dd0d761e0427a86b312b6198435e8013060e248430480b90236198c07c8083014905be2ee8ad70d7a1de2052c0750149046e2ee881715ae256c180891310c603943a98617031e14fa05ecc7b03320734012879515461acc67f8d071042125c56a8ad703da2b3c564807b043a046c6bc815d09ea205c70b83011caa3c0c63280150d2e05bc40485191046065c5698e010ce627f41b484c50832353c1f88e0b0d2a397473c891f0b3a077c1e889831e6234dc3658ceb03560e240c2896d0c321d54286835505860b142d780bd1ac6083c0ed86a883bf122c0be863511c2013c2e3419795ae1e540f68acf004a2a8c3598ad515920054055881712b60e0401680470221059637380e482232b5403d85c7043a057427a86ab01f2198c35c848b017e11c447c81a7070e036c3a9870a81f301ec2e3821d02ba13d435c88e081c7228404f837501f2205c4ad8aa30e3620c449088a901c902f673482aa813f1aec30e4025959e2b5c0f6809f004a260c1e88ad506020e0425984e1030a183c1b086ab047e24e405d831d00de171405e86b90bf9027e012898315ae07b456a8301013e0a3c37b8ace81670b4c1668370813f2dfc3ca802513063cc44c28b9b1d2639540e68f031c2e2b3c6a78d791a6e02cc36e8cff0d7e093c04f8ad31c0220141b486ab054a1644675822f08321adc6a088230ce6038c567821d1caa027c56b879503da35e401283d113062b5469b80b316fe1b7467f824f15a61aac11786b7104619cc35f8e01054a385c1b48591083233ac402896702ba13d46a78f311d260c040e68f03071206144b686190a1a05940808c651c160c4c34a88071cba39e448f859d0e3a1d54082851d1ac63594095820f040a1d8c0ed86df07320c640cb811081c731e44478457100e382c34a8e5d1cf2247c2ce871d0eaa041428e86cf1ac6359409587810d7a1d8c07186e50b69) (q (ReplayFast.packedGroup 6 0x17ec06040458dd225b201fcac9021e043402b875080430ee456b80270fda28644028b7f15aa00fc13480f10aee21c44398acf09ea1aec022851100421ba4003898d038202dc2e58a0107f9008656b800b15aa2dfc01383b9007e03c43f68a19100a15dc4388873159e1aac27a8e5518ca008470089d1089a112467f8d071186125c6758313039a202428c8d79104619cc35d80450a223c0c25983691c2e124c2c185870b22106427083811d263b4c79884cf04ca076469b8e0b0d2a397473c891f0b3a0a8413381050cae31e405580a0808b09a42708301030e13341f9800714e607042e588ec807f002c1dc8ad509c20e0456480ab13a22b3c259807b0141009e5bf800b15aa2b5c4e88027007e01143598967159e05f405e84c10b7a0fbc1bc806701ca1f9416c40bd804e35e456a8301001613845bf83b9007e01143558ceb0daa1acc11784970d6e208c72a83691c2e088c2c88419159e12cc56b89670ba21e042888f0307c63b8c40283811d263b4c79883930202278c1888013124e1c6c72e88770d2a382c700803d0db60692022c0271af21444781850d00160e240e683b91dc62dfc56a84e106023b4c56b8ac918f6066456784b309ea057410e807b1a9e39a40be86ab0d6633ac111822f19fe022424b86b7111e082c41183f10846011402484c110d20302022ce5506d2385c2c8841907c63a4c7988045071604ac29940938f12249a022cd7907c639547498f3104ca0c444938e5d0d2a38342a1851c807f009c6bc85111e062b540058ee316fe395456b8c65089a2b3c25980a5017631e435586bb0d661af411784970d6e208c05e86e9038200fc307800101ca16cc18585ba807f2b5c35e86bb00162b5472a830109c22dfc77183b913a2009c2888f03159e143405280bb18f21aac3598d7918ca113411784970d6e208c0e68ceb19fe0c4c05e81c109821ba41f8831106d2385c3bf817d1a9e13d40ae861909660e241f183811d263b4c0228663007e02fc00b8131012634dc70686951cba39e448f859d0e860a8438c85a71dd63bec20b81e703d21ff4164866f1dae1ccc3aa81050ad61a74123866d1091011627a84b313a20e241dc84e107021cec033843b01ce030c0f7828508261724041875f0b8a0304000804508cd030e073857c817f259c4028655018225d40da872507ca162445140bd98ca33ac67f83131af20da470b877f07c63a4c7698f3104ca34dc1888657124e38343c340bb801612cc4e883b909c20e04055807b0141029625989d1077213841c08ac9015601ec050c8f9043a05f435984230112012434d4089829225bc21d83f90339009e1dc8ad509c20c0401387cd02822b3a013c0270f02002c1dc8ad5030e20145bf84e1060239547698ad71e06098c56780a1099a02243c786ab19d6040405285d10a2e259c1f7879b0e361aec125887110e6070414540a58daa2b3c1dc8d7909660f8c7718369100a385c7498ac918f61e8c07485411cd21c6c7008243061a21dc43a8e0b0b2219cc3d5806d0e2e1a5473b81810b2e3974745854b1ce61d0c2d38e870e321ccc7758ed71df619bc1f0409f847e176a013c3b915aa13841808acf004e05043e6402798ca113456a830100162b3c69b80ad1af20ee4270808902ba12cc6a7818713a207341f18ee306d2385c5bf83811caa3a4c7698ad71e06009c5648c790d5603d43448ceb02021adc12189d90b220c4420c817d0d6633fc3678e0d01d6397473c891f0b3a1d0c15087190b4e3bac77d841703ce07a43fe82c90cde3b5c3998755020a00f423784d70d9a0dac3dc82330b8a18b4202822a804f0ee42708301011207640ae84f513a220141c080ab06f622043d183a3043a23e4108884d085608fc3a988790d660e1a012c3c70d4500864028ad509c20c04237869d048e0f1c1e1884910ee18a2005c02115ae07b40128acf0016009c1478ad506021bda013c7750d76009a012c021051e2b5c0f68ad506020e043498a9b1546186c057841b159d008656a83e90f2a002c35587d315ae28640f6802511aa0084284850d04f900963ca800b0fa62b5c0f68ac90d562b54012850d0a1209f204ac2971041024e6758d370d9d011e0d784b306160672019c0af051e2b541808381096613842e0860f0cba08dc11f80bb00de0c742e2838e8063049472e40278dd2196a012cad700161fb450c81ed00421e8c431400f8f320b6c36b400b95ae07b456a80250016003c147876f15922a8c35d87230939003e0188985001e1b9c072400f8062261c4c2898307a2009455186b3102e009c2f3800b09120a3c56b81ed15aa0c0456784f5013a1d143b589290bb6089416a83670c4207bc0be85c90d7a039436c81830bc606840fd800e806300940058ad715aa00c4373809f093900c6012879515461acc01385e715ae257c0058489051e07b456a8301070200c4567809d008e002c1478ad703da2b541c08025004e2b3c04e85db15461acc2f3874509ea1224180803d0d721d740f786f90b9200ca023cad313fa027c36885b302fa1d9c21f403385de0bb42e3892b028a068404180d480632b5c005828f03da1dba013cad703da002c1478ac90edd002e56b81ed15aa0c0456780311306002c375896c801700c44c3898507a22b5c01288171546009c3b98ad3014a179c0f68acf09ea256c56a83010702) (ReplayFast.packedGroup 6 0x250429e84b10902186433382d305aa0b0421b812d0fb617ca015c489071a1cac2268493092e160c15281cd1e061acc67f81b900560c4c63c8131101222cc27185191c1622c426984c5113e06e463c8cff039a39a424483e3071a00ac09e81310b2e22cc382402b891205d4356848d03c60b54310402795aa0e0472a800f00422b641cd828f039a31942268a9b018e125c6758d79159e002c734815d07c61ba47978e931da62b5c1308279007a11bc0688247034a34dc63c80d705ba0b7c1708d410d6e08f40d08131104604f4041830f054e0c1436b836d0832165c2a586dd19fe237c70685731cee3a2c3a187190d1e3c0c1ce89630d81003e56b800d12ce2b3c0ae802115b22a6c00781c900562b4c01385bd0d660fbc0be802902e2117416c402798ca00ac0078037001639540068acf00423a4c0e481cd15ae259c0ae83e31dc62b6454d86e91da6009c0bd846508fe1bc43598029037a17c402b85e10eed00ae007803703922b541f48381159e0574006802115b22a6c56b8247019216f435983ef02fa00a40b8866300ae00ac32c87d7106a253c24540c980422b64064800b1a6e319422680ad1caa003c2298e1704c2164420c8017003204c40e68acf02ba0f8c54d8f2f1d263b4c6bc839b018e1b7467586b719fe0c4c41182650622036c0e4821d00921ae40b840db98f2237c1e98e5d0e1227b478140c99caa003c2298e1704c2164420c8ad5001611bc00c8017039a2b3c1f18ee300422b6454d86e91e5e3b4c56b83090452036c56c86e900162b5c28d824702f6258c1db84cb01ea10d41d482f70191036e69b8c65089a02b43598cff1a0e208435b8a9b1af20e6c4118ceb1af2319469b81310702385c7498f030d6633fc18982650622249c72e83d311be31e405580da801f2b541f48ad7001a2b3c0108ad915361ba40078ad301f216f41f7817d129e0c24523878f07de17443c089670dd2145c3cd80e507821f9433b40f998ca1134249800f15a60da47008e55039a385c00583e31dc6008456c8a9b1e5e3a4c7698d790736031c67584970b060a942c884190dba33fc18988090a32208c33980d51c161a5472e8e790e12247c2ce8f030e860a840bd8241062e04f43998e871cd239ca06ac6dd07360992013cad915362b4c1b48e171c0235e422684930736031c24b8583054a164420c8ceb1e5e3c0c3598cff0626202428c88230ce6249c72e869504ca382a007cad507d22b3c0ae800d00422b6454d803d08de003c2de8026801f008403a8ad50016091c2378d3700422b3c00686ab19d61b540568c65053e1adc6bc88231a822b5c56c86e9153605740688c7904c239540e683e31dc63cbc7498ed31e0603541e8823d0dba04f467f89a5001e39a41c540d59e062b5469b8ceb0daa02b414f86b71af2208c6a08e5507c63b8c7498ed30a361acc3cb8cff134a04f4007877c804f2b6456b83ef0ba21e0456a800b048e0e044b38a9b0dd21dd428b879b0aae092c07280130612009c3f28a4b148e035c43582830d0501d60058ad915362b5c14087cd13da143c1db8ad512c6091c237838115b21ba428d80f501aa13bc096835b0f65009e56a824715b21ba428d802701ea11bc27e83d5026601d418d40f595b21ba4184846f0361009e3b480d4801b008456c8a9b0dd22b5c006898d094e117c45780e4801b2b3c564821d01560574013804b001a18dc2448107051e0f542fb842f071a07944554027804e2b245678049039208740be86b3084503be009865881d30bf426840e395aa11bc016824701ae16b2013cad5004e2b3c010800b12c62b641db894d08ca11fc564822102ba08740558a9b0dd22b5c4f6851b0f4a042c04583990b4213c411686b4804f073400583e31dc631ec0108ad91e5e3a4c7698e55004e2b5c0108ad90dd22a6c56a8ac9048e00b406b8d7918f606640e6800b00422b647978ad50d6633fc68388210c46208c23782611caa3a4c11e813d1cd213741f8888f0d5633aa013cad306d238047818e1703322a6c6bc86b30d5633fc1118ceb045e16444478623083212641f8802681af2b541e885f70a360c0c29240d195aa00541ea824708de00b41fd82f101a200b456a801507aa11bc12383fb05e20e040558651047a13a4273869b01ae0204209893b022e046431f40d78d46095206acad5048e146c237806f069903461e885f70a361492067c3810af9032621b83de818f1acc11740c39df6030a043c50d16920ee4569846f007a0e241c28ac90156138412385c3004a1ee4156835101022604193808701a2048a061c4171dae079c337866481432b2403d800b09c212cc4e880a0817b12240cd409388ca0a4c46b402180422b4c0058ad506021a74012cad3048e13841c8846f004900860108ad5159e024c00584b3051e0e24270830107020ee424481d502b2176c2bd819d0a1a01f412f86b30e8a03041ea897502ea081c100843308d60784571820d072e0b2c1b8409380422b54355828f09c20c041dc848903aa2b3c27a84b30bb61cec4cb878b02b20c8c29281c902fa0f72034c0cf0e21011656480ab15aa044c041810d00d21a82013c673012500860138ad506022b5c0108781017a174446c8acf0026198433d8044817b002c1dc802714322b542708ac90156274456784b3043a01ec0be86b301120be401f808b0b8a))) (q (ReplayFast.packedGroup 6 0x173402b8348809f2b5456c830100160e240068aa309c2006c2f38acf02ba06144b6873b0192143437581d9025a033c2e480fd03cd01160228ad5001a11fc0278072808b2b540068073008a013c243866318f2003440b8ad500362a8c78186ab19d61b54632829f092e002c56c8e1715ae257c1f18ee31caa3b4c1c4830104fa1adc1b4865503022b3c4b68d79019234dc4ec81010efe33fc32b83110b32383434a8e5d0fea0a842d3814503d204fc20b8efb0f7a225c7348e7280e72b6418080af06ce02c420d8ace80c3020c0398284809f2b541c08ad907122b3c27a873b07aa032404180e70509011656c8ad501762b3a00dc00d15ae2b2400d83d107722d341de83bb15b2029c54d88a706ee2b3c27e815d008a122431b842904ae17140e1817900b1011600d83b915b22b3c0ae8ac90d660294022801b07a20034359881715ae0ee456c8a9b159e0574564821d0dd21aac56a801500c2121c24586b908e224540d08ad5048a0ee456c88a70bde035c02785df02e20d8c1ac8219010d018656a8ac900360ee456c8a9b001a2b5c453895b102e00541e886b307022b3c0ae821d06ee13f43748535077a0eec0538b4d085218d43a98057009e21ac2fb8081011a0bcc03082850682028c0fb83eb02322b4c0d080ed10ea06d412d847304ba0cec19c40a5843a072402486b902e1021e1948710803715b40438ac900360344052809081a32b2404880871592011403640a5801a2b2454f8ad7114e002c0558ad507021ba4022894d08ca11fc4ce869b09d6233c0994091809207240be8acf043a1acc2114045801a205c56b895b0dd2229c54f8ac915aa002c2ee8781088a248456983910c120d4c1ac80e3008a0f52036c00d15ae2a7c0558ad507021ba4005806d164202940058ad5001a2a7c56b895b114e0e0440b80ab002a0f54374806d0cc611e4243817d01222b5c374806d1642198c54f895b102e00544ce80c10e4a05d40e288a30d6606bc567821d011204940ad875303ba0552052c0d115a5024627584e909ce146c2fa86df1332266c27e8a7114d20a143898483010a24843a9892f10da0f041a1877a80db2a7c45380150122229c54f817702f200541ea806d002a0f544ce884d031a06444a1409187aa01b4060801f0d662402036c5f5159e13f4143401b801a2b5c4ad8ad5010e0e0400d8ac9153e205c055811501b21aac03680e90092072401b800b09c21ba40528663090e2c8443680910fca037c06e808101fa1bcc2f480e4814b003456a80870702006c56480ab022a036402481c90dd2054c56a800b014a2b3a0a9c17d0dd903f643c818d0312241200dc00d15ae021c56486ab0016006c243809100162b540528ace812311141c4827c8037229c4ad80ab15aa27441c080fd102e274427081b50036054c0ba8149087612341fc842f0ea613f425b854702be023c50f871f012103f634d838901fa111413e409190f20242070c5dd0d7a1de2043cad90d562b54005808715aa0034005816f159e029456c408795a6021c07041db9086076a0c7ce69031d06f60b481bc841b065c2b782a108ee077a0f3c1ef0051066e0cd8675082e04fc0f381e8841707344ee41d1827e07a204fcad515b213844b6809f00dd073e0e88003039d081e09f829c812b073404a42058bba14e2100cad501060cdc1f541db8b56076a0fdcefb03d2105c09f41e783ce0f8c0d341f19c2e164444e84c4839f39fc740813d066a0cb40e7418f832e39cc2a5818f0b4e1d0c0b487bd037b07a477d81bc83cb18f40f0c54b0e86077e2d387bd03b705a477d829d037b105c0b241b19d0e0aa20d5c74b0b5106a63a58eec834f1c642d4419b8e323bb20ccce791d19065e73b859a831f39dc74641878926160a0b4cf2f0ae9059e797857882cb3cbc1d241459e6215d20a0cf310af104fe79883a482770eac56a413989121e12099c8b7066504963ab8386824714bc569411f8e8a2b2a08dc5d30959045e25e819e82272dfc2c5411187920502087c79b15a104363558ad082171c8456c410789ae2b5207ec50d046103ee1488aca81f3175c2ff40f58c422b2a06dca4f0451003e00784e281ab1aec56840c98d662b42063c2ff031d02ce2078ad88057145c568402185ca0c42007c29f089d003656b802115b21ba454d800d131a129c22f88af01c90036007800d09122b3c013c6b90d661b0a006cad5070200340108ad915ae009c1f786b315362b3c2de800f091205743748775049626ec0be86bb01ca0a3c24e86210382203429e84fd00562d341de842902b20b2c1688520805712240ae838d017a1c0404d80630352157a013cc65089a124c0108ad915360e6c06384970b0607346758d79159e002c0078e691e5e3a4c7698ad51caa009c70082a500560f4436e8cff0626202406a85191c16208c2698573098a39dc20c859d0a9602cc4f68f0281670f8c76980b30c761a3a059c1b918f233ac67f8313093a07346bc83e31da605d4356823d1a6e099410384fb08d611b4705813911be1c3a015c02115b22b5c3748a9b15aa002c28d8c650736031c6bc80271c02003c1c08e5519d612245678f2f1d263b4c0158ad507020a3c244815d169a0ef42fb815905e21a9c0598175085207940ee82ae80570e34104802b02f61194146839d12c609040f887a50d6605ec244815d15b2) (q (ReplayFast.packedGroup 6 0x34001801b00162b54180817909662b54270838100de08fc2ed860f00fa21e2005c00b15aa2b5c00680030036138400a8301002e2b3c064817d004a00640068ad70006006c56786ab019200541478ad50bce257c551849d101e0c0425984e109fe07bc35d86bd060e009c56b898f08b61b940238612804f054445f85b301ca045c0008468804b047c0d04019959e005456a800b0006003456b801b09c2009400c8301002d0066567801900290096564821d00aa053200dcad90dd2236a00ccac9043a02ac02581a102fa1acc27f401795aa0914034401580062b5c3f6800d102e256c50c886d15462b5400a85e70b1e006445386e914e6086c4c6817d08aa236c521818b159e292c5238017016e172c0c98ae480332b6400a8acf09ea2b54270800315ae03c4006858f0bce1fb440b895b143221b455180b3030a133c35d83630dd6060c1c885cb031624bc41781a30fe629ac1a3845a802b000c56b87ed001a033402b8aa315aa002c5648015114e1ba4539821b0156236c11e89d105f2042410e8ace802b2b2456c8ad5159e01ec005800d070202ac012816f0141000e56b801b001a179c00183b915b20edc55183d10dd200642e5801480332b545698391048e0a0c06b4015902e2b64453837714e219e42004003802a00340018ad5093a119400d8ad7003211d41c0863112062b3c1ae8367023e01840174019802a000c1738ad8802b002c56a86ab0006127400d8ad7002a2b3c244800d08ea2a8c0138019071a08247348ceb0daa319414f84971e060f8c77181cd1caa3b4c6bc80c9067a33fc0dc831318f2202428c8823005e1cc409088b306da10642cb8d3711be38342b9863d0542169c0b481e902ca105c77d87bd112e39cc72e864504d6353a017c489071a05740d085c5017a05d40f186b9037d006614781d509120c044b084f50966176c468878b02b201f200ac003159e2b6427a896115aa1224064811f11a20e041478301013d000e006801b0bce00bc54f86e9000611fc0bd8465002a00dc0e486f1159e03242f88916802b1aac67586d515ae000c23f800d003600bc453800b08ca05ec56a8a9f0e5e11d4632829f092e0da44a686e91c2e0f8c77181cd1caa3b4c09e8acf02ba35e40648e690efe33fc2cb831310121464411801700ea3804339863d0542169c6a783f11c161a5472e8e73112e1ef477d816703d20594247866f1dae06c42b781050032319409080150ee100660d0897509d604ca00bc4e10602144408886808007003456b801b15aa00bc45383810dd22a7c355800b102e11540018781088a05f43048ad30722091c237803d06b225ec06987751375000e0be8e550d5633ac632829f0daa006c006802f153e01143118d79104607340648cff06260fc4188800b08a6385c3bf8d4f0032005c09881c900062b5c2f388a700722b3c0ae88171e06257c56a83810dd20f8c7718ed30cd2085404885f10de634dc63c80290086015c27b86631226383443180e501d61f7c2d98e5d05661bbc2b582850ae20d9c0cc8e690419011656b801b001a179c0178a9f114e2b3c40b845515aa0e0437486ab0b9601141b3836506be08641c8892f1246013c27584e70a3617d4054899914e229a41d983c1142215dc072875311e21bbc35c848109060fac24383d513420f6a027cad50d56002c006802f008a0d941c8836906be0d9c72a8ceb18ca0a7c36a80390c4635e441181cd019233fc18983f10622090c0f8841900da31e46a78f0307020f8c7718ed3009e1cc4090879f00de13dc1238e691c1a1924082863d00e5013e56a800b001a006c0178a9f15ae229c02283650722032456786b9009d01ce72e85710419011672a86ab19d6319414f86d515ae002c0068ad5003600bc01c8a9f159e05743118d79104607340648cff06260fc4188824303e210640368c791a9e205c781895f07021ba41f18ee31da601cc27584e9015234dc02286cf085e120c70686630ea603ac0b18e5d03021fd42cc82a10b4e05a40f48165082e3bec3de88971cd239ca039ce550d5633ac632829f0daa2b5c005800d15aa006c0178039153e229c56786231af2208c0e680c919fe0c4c1f88311048607c420c806d18f2353c78183e31dc63b4c039835906060bfc1ae83911cd2074c1b48197009e1cc4090879f0c7a13dc1508e0d0c92076a039cad7003600340178a9f114e2b3c56a8381001605f40308975010211bc039404f95ae013c040406180c22b52040c15d01820f540ba84ed03c610ba039cad3009f198c05f4039801a2b5c01788a7153e006c40b845512be2b541c086e90bce1aac00584e10602013c56784b3019200e43078001047e0c7404289bf01c900e656a8acf02ba0724180817d0cd208542f886f30d7a00e40df804300ae198c14283d7010a26f4245404f95aa0c041c484e107022b3c27a84b30192013c1ea80450f7e01ba027c02f0036003454f8ad7114e2b3c37485e715aa002c2e584f506021aac1c484e1102e11541c0873b109a120c3318487049a1d4c2bb827d0b0a21c4439892f01ca02fc1d985b304021792022c3d501ce23da017c02f00162b5456c800d0d0a2b3c4b681d902de0092017cad5001a01cc0228ad7001a1aac00d8aa315aa2b3c40b81c915b2257c2f38301009e198c590818512da0d8c375817d0cd200bc10a85db0de6) (ReplayFast.packedGroup 6 0x190c2068ace80ff2b4406a8aa30235019656886b3159e2b5c03f8ad5159a003c3758ac70116142c2878ad915962b4454d817b08ca1f2c3c083b7065e057456486bd08420fbc4dd89ed01ca044c208855112ea22b40b081c70962026c345871500ca0b4415f861f127a0ed2045cacb051a1f3203fcad7159a07b45684017908e16ac03f8145082e005c45c81d0810f33fc0348aca80ff0f8c77d4071839a17aa023ce690e9e01ec72e8086801f2b4c563800f15a2011c0358ad6808f011c56b406b888a2b62033c1b9159d011e56886b3008e3a4c70b8ad306d23804631844d159633fc1058497030e00e42c38591159a003c0338ad103da2b643748a9b0df60f8c7718ed31e061aac6758e55039a0c4c20c84990ce6063c72e82650ac5011e56886b3159e06e47348e0118c611345658cff0416125c0c380390b0e2b340308c79158e2b2434f8699098a003c56c8ad100ce2a6c3748e5508322b3c3c085d10be205f427f81cd03da3b4c08f83e3027a011c3558cea808f3a4c6a78ad915363c0c700841f1c161d3c31e8743008e39cc72e88831af213da013c597004d019e03386b315a1019e0078ad915a22a6c5688067159a2b5c56385d9001e2b642ea806b00e22504136407195962b3c10e8ac702f62b5c56c83b708fe057427286c504a213f44a0837680cf2b2c0bd8acd15a22b5c035800f15b21ba45638781076e11fc54d80670cfe1af44f686bb03de044c0e08acf09ca12c44da4067801e2b44565806702860edc0358acd01262b3c05a81af15b22b2c54d847f076e05ec2328ad70dd20874272826315aa092c181851b00fe25d2035c06b0d662b42035cad1001e2b6454d8ad300d62b1c5648acd15a2003c5678ad90dd21e042e88acb0be205ec56b83ef08fe0edc0ae834b00522364131824b04a213f41bb88ad01c901ae56886b300d606e4567406b95a21acc5658485159a2b4456b8ac715921744567828d001e2b6437483b7153618543e5895113da1af435d8113038212c44dc400598f6353c63183131a6e201c5678ac7000a0fda033c00f15ae2b440f68acc809f098c089404b98f62b243db804a80872b2c2448029012e0f54465403f9cd2010a007cad116fe003a019c0230065006e56b86e90baa22bc1f786171592023c462400f801e1acc568400f81e6318c2268acb19fe082c24b8187039a2b3456880a5158e2b4c04883691c2e380456784f5015e12cc027811d036a04ac05584a1097e35e4152859115aa27440338ac918f6197c355850119d6202400788b30a3222c470585630f561c5c281806b011623f400d831f00e2286411f8531007d006e5658ac7015e0ee40ae84f50c323b8c4e880671592142428683e31da63c0c56b84451d2639547348e5d00fa39cc3a1801b1cfe3a044e58181039e0cd44f0817d0e0d02ae56783b909ea265c56a406b959608744e883450b8a01240be842280cf2b2c56b86e90f021744210817d07de259c330806701ca004c33183b0809f2b4c5668091014a2b44565880515ae1ba4563878101562b4c04883691c2e318c2268acb19fe082c24b81871c022b3c56680a515a202c46bc82a50b22073456380b315921aac67583131012146441187ab113e31ec771850d094212ec56b8ad5060202bc25984f51e0611147498e550ce639a4035804f047a022439281af1145013e1f18ed30a66197c31e88b3009d01ae10e815d0cc61bd421783d5011607fc47e806b040624f419040b38976201456b86e9158e1e04011842102fa005401940b189ea0bec56a40af95ae1ba423e89830d7a1aec07286c90382185c4a8808f03e902ae00380a314321984054c16b01dd02960528b4915aa25b456740a781aa0812052c3b90f862b52051c805016d02460488ad0810f18f47398743058a021a04fc5c70829024656b80910d662b2a048cacd01222b5456386b3013e2b3c05081b91591028635c86b3158e17441f7895101ca00044e88138813f1ae435e86bb0d661ba452786e1159e12240dc8ac90ba225441dc80c481232b3c56a830112d9020e4fe897d101e020a043c735108e16ac0a281e9027e105c1f18efa8107286440540818ae2257203ec4f9033101ee7348196804b166439a854b0049013e3a18563009d01a6030864a803b3b4c00f801d027a01a2022c6bd0225010e021810300890166016805880eb02b40c3403b85c600ea039cee31da6397c73981990e861ef477d84030cde3b5c4a589088087140c021864e80db069c3de80c280ab318c02a8ac6807700ec0d240478b321cd42a5804680d311440f2406198c61a445634055959231e434f8514809f204400d40479dae011a025c12711bd011e0d481ab037901160cb8e550086078472e863d1036114c0c040378f7a00da021ce69032e39cc0cc81e0807b1134296403989361ada01bcefb1dae3b9c0d3868c8067259c317400d912a0032017cad9114e2a644c68746804f39cc3fa88970542077a012c1a71dae05140d481fa80371ef477d84170b321cd42a58ed703563b9c20340199e06105a00bc141040d00563318a1f0189003644f871706d21cf2005ced30335000e0058ad7001a000c1dc801a8017000c0068ad7002a002c173801a8017005c0058ad5001a00642f38ad70d56005424e800300360c0456783810066018435e8aa30d7612b200bcacf15ae)))) (q (q (ReplayFast.packedGroup 6 0x11bc11e400d9c2e0032005c03f004a2b1c5698ad1001e00cc45c801715ae144435980290ac6007c0958d7918c634dc3558ceb1a9e01c428e81051cbe0da470b8e01089a01d41528591159633fc105830d0f56227c7058e1f0a3e038474987d31da63c0c260807b00fa152c3a1800b1dae020472a402595a22b5c00b800f0dd600da00bcad10d662b4c01f83691c2e2b4400780331af23804631844d004a34dc03a82a50b222b2c67f820b061a1eac44f8ac715ae14440708e931e0613047718e550ce61aac03d8ceb0202158c72e807d0e860b1400b8081020a012a014c00f135e0402012cad10d663954569803f06d2385c56880331af23804631844d159633fc1058497030e0a942c88ac7004a073456c8acd11721aac67583131012146441187ab113e2b5c78184451d2619cc0338e5d04ca158a012c03f15a2003c0198c6315962b345678ad915ae2b4c563801f0dd61e0445c8091023a057423f8459005206041f184451d263b8c0958e55004900ce56886b3001e2b3c0198b2d1596015c5688acd008e00e435d803f14322b4c4028ad70fda00cc5638781001e1bac003878f1536263433d887d0146180400981c1074219644b28955105e20cc1fe817f06dd015e0858ad48073011c567800f00662b1c5668ad100720efc0c28ad48073001c3c086eb0e7200e2023cad10d66003c5678033165a015c569803f06d2385c0078acf006635e47008c63089a34dc03a82a50b22007c5658cff04160c343d5889f15ae2b1c5668ad1088a3a4c01c8f030d5633ac0808e0b0ac6140c1f180471da6395472e804b020a01b202bc10b15a9012e69b8d79003e04ac631851d00e2353a023c47d149e0fb407240399596075c0ec80fe80672b4400786eb15ae00cc01bc04715b100ce56886b31caa3b8c0198ad107c61aac01c403395a21acc569803f18c62b2c5678ac715ae2b4456c801f159a003c23f815d0dd61e0454d809102f60474014818107c63b8c2228e9302563954012c1ed1da62b4c1b48e17089a2b2c67f820b092e061c7008d79054a164469b86b710461eac44f867300f6152c6a081cd15b22a6c3ad8ceb134a353c18980710dae14742b181051cba15c403e8081112e00da00fcad10d662b545698ad1007e2b3456b8057100a007c50c803318f62b240258ad90fa613847698ac7001e2b3c5658f03039a0da470b8c63089a33fc1058497030e38046bc82a50b2234dc35b89d90f56227c0eb81d9165a0f8c1dc810b011222e435e8533036e1aac0538ceb02023a4c46f8e0b0ac604142818e5f00fa1d0c0128e691ce5015e567804b15b20c04288800f165a0eb2025cacb0096015c025800f09822b3c56586050f99015e00f8ad1000e2b5c5638acd0f0200fc0078ad3100a286454d867b015202da025cad1001e1bac56b801f008f2a6c37d401f803e1acc568401f95aa2b1c5698acd007e2b4456b800f159e015c5658b2d00e6042c35e809b1d2622e40528f030f0201941b48e171af23804631844d1a6e01d4152859119fe082c05686b713b21eac44f8ee31caa1aac3398ceb020201ec2b18e5d00fa1d0c162801701020414025801f0a66011a039cac7007e2b44569805706020294781800f159a1e045678acb00ca0da470b8d791c02318c2268d3700ea0a942c88cff041602b435b89d90f56227c0ae8ee315ae130422286ab1d2633ac0808e0b0ac6140c03d807315a22a6c00784c709822b1c5668781159e019401f8ad3100a2b5c375855908fa14a435d86bd0d92067c1ba81c10fa2163422183cb11de1c6a039ced313a20f8c025854b0b4e04147348072809733fc5658d79007e2b4c4028acf15ae2b346318d4f00e214741048993009621bc3ef896702fa19da052c00f159e015c0eb81d91596144407f406583de08742db867a80af2b4435980571caa2b441f18ee30d5600e6569803f06d2385c7008c63089a2b2c67f820b092e061c01c85870b2210640e68f03158e2b5c5688ad9088a3a4c56681ed1da62a6c6758313093219cc0c78e5d04ca158a02bcacb08fe2b3456b8ad103da0edc563800f0dd62b3c3c08ad9153602440ae803f15a62b54402846502f6253431a802900ae019418c89e70cb1027640288731422196204dcaa3014d01b67718e5500f601f4040854b0e8601b2038cacb19fe01c204bcacb03921a92032c1b30b2a1b1a027cacb0e6e1bfa01fc03f0d662b4201fcacf03722b2c0e68ac7001e1bac5688acd0f0200fc45c8acf0122318c2268cff0416125c0c38e011af20a94569806515ae1af47818e5515aa2b2463c80610d3e043403f83f10d32353c6758e931c161d3c26284f70832220c72e80970126013a04bcacb15ae03d40298067013a176a049cacb01ea014c0ea85da80cf07b47698066812308742db85f080cf3b8c1f1818e807f2b443598acf03722b1c5688acd15aa00fc3c0800f0dd62b242e88acf0cc207bc033408b9536293c35d86e080cf2b2c07a805303aa176a01fcacb039a019c72a8e0118c611345658cff0416125c0c38ac715a201945668ad70072161c6bc8823098a10646a781ed1da6022c7498f03001e1bac5648c7900c21a7c1cd877507e233ac0898e0b0e9e13dc77184d30a0a0f8c01f408b958e2b4c5688ad715461af40534065958e2b440328ad50a2218e404582e71595022e5638acd0a22) (q (ReplayFast.packedGroup 6 0x1bac25c849f13c6019401f823502fa004c35e874901ca244c251837d0cc60ffc4708063049101360028049159e2b54004896c80970ee4568804b0d7a11bc03f812280972b3c002804912da2b52024c30115a9011e56a8005060200240028acf09ea111c56a403f8f022b2c0eb81d900ca013a004cad7000a00fc25d8acd001e2b240058ac708ea011c453895f1532174c4c188170c1a24845688935124a0022023c36308de014201fcad7158e003c5648005159e13d40058475007e229c0078ac912be2a645668ac70ba6260c40b860d124224d4492800915a100fe1dc868515aa16fc237812280131ba40048983004a00ac57240098f42002201ec01701ed00de73480368033152c3a1801880731af435d811a80331ef40d380390032074201ccefb0281006677d8018806f141c0cb40338252002a00aca19002900c600b8698805301a402a402180522b4a00dc6bb15a1003e56a800500362b1c007800b116a2b341e4859f159611fc14a401b800a2b3c27a801b001e2b540058ac700622b5c01086b315a100c61dc8ad7132e21ec5688887088a11bc0914021959e2b2c0ae80050d5e002c56a801b005a171c0188ad1158e2b3c007800500162b343c086e9149e2a6c0ae8983102e229c4ad85dd0a9a05f4205860d0d0e248449283b302e602e426c858d029600841e781ca8063221c00f887b02ee051c2a74027873e2152012ca4514d2290a00dcad10d662b2c5638005159a003c2608ad100362b3c0ae800b09761abc01080010ec221e40a3815680430394568400f95aa003c00283b9030a2b3a00fc6a3110d0076357809e801f003c3598ad0801f2b2c0028ad500160c04567821d02ba007435c8acb000a2b3456781b902ba087427a86af15aa0c04005851106fa00b42e3800f100a0044331801511c21d7424f8063025d00762708247077211bc4b684b30f220df443d87610bda101431a8049027500465688ad7158e1e04005883d0baa1b9c2c686610026196441b88310ab5003e270824708de25b4006c6e310f6194a002cacd000a1acc568400595aa0034565801d15b200444968ac715a21e043748ad7000a2b3c04886ab001d00160088005001a2b2c005846f15b224b45638ad10f021ba456b830901b6051c567809105061a8c13a81af00be02340fa88ad01c9003656581cd18c6113467f820b092e002c69b86b700c212640028ad715a22b2413c8187054607c4563869f18f20a0400889af19d60fdc0068e1706c63a4c781892d1caa0c440338e5d07a635e446f400595aa2b64565801d000a2b1c5688ad7159e009c008892d0f021ba404889af001f002c1e8800f133626645658ac7159e00b41be824702ba11bc3c086e90d7a05f407281c1035e16344bd85ad003e13ac3c982f1033a01bc06384050131007e567815d026e14ec2b3814b0aba007a002cacb003a002c2378247158e2b4456c8ad7159e009c0dc837d002224b4374851b0f2e0c2401680db028e0bc40378325019605743c080910066318c2268cff0416125c0e689af19d60c4c4048519030e13cc15181f11caa106470b8d370d761af401281c118f600141bb80211af229c47818ad915a21ba4008892d15ae0c2472a8a471496318c563806b100a180474982bb0062019a019c09709dd009e564802580160df45638ad10f022b643748011125a2b2c0be8ad707de00741238acf012211bc35d86bd01ca092c4dd81c106121e5c06d8147004a259c24887e50cee157c41680290fe20bc44d54025828e0df41238acb02ba03ec029875705e2065449981a4803b2b440f68ad680232b443598ad515960094567815d003a0874005802d00222b5c56881ed08de2b6454d8ac70f021ba43ad86bb0d7a05f40e0802707a2092c11e81af0b1a06740a380db003e04dc2ae8566804f11bc56c830906ee036c0a3827f04ea1a8c02f82f2804b2b2c631844d19fe082c24b8d371af2089c35b88230016007401681cd004a2b5c56881ed07c63b4c56c8ac70f021ba4771840b02fa1d6c35e8013006633ac781806b159e353c0028e03037201c41b6800d1c16385c269878312b6140c72a8e5d006e092c26f80f911ca39a47408026806f2b1c56b895b15a2177456c88a71536205c4908935124a002c23787810dd20c243c680db0296051c13a80850aca05cc1d985230fca23c407c80e4804b2b5456b801d158e2b4456781b912ce2b643c086e915362b2c0be800b08de057410e83ef0ba20df41238775021e1aec01580e50496070424887e50abe0ddc18481250cee29a452580db105a18440dd401d95a21acc6318ac715921a7c63c8017089a188c24b81871a9e34dc6a08d57010e09c41518cff00c22b2c5678ad915ae2b442e88ee3001607b454d8951004a3a4c6bc839b04ca33ac0be836d039a00cc72a84f71e061064706857300f6019c72e80eb0c8a1224026826b1cd20074104402595ae2b440f683e3158e2b2c5648ad915363b4c631869f18f2005c2268623092e061c6a78d371a82355c0438271054633fc0308ee3001611d470184c51af20e6c1328ceb02fa395470581cd006610643a784f71e0601ec734802480670a0420440298506173a012ce5515aa15a472e807d1ce60a842d3816903d2059420b8efb0f7a225c23b8e7f1d0215bc198890f13260a6200fc1f31231005e04a803c801f) (ReplayFast.packedGroup 5 0x2b5c5638ad10f0200145648019003a2b4456b80150032002c2378ad509c2091c5678301000a1f4c4b683b90019007600e88d90026007e33d896c803b002c23780210037002c1238301000a25b41dc879110f609bc2ed40178d7a005a008cad50036002c008802715920054567801d0772061200ecad715a22a6c050401b80162b54008837d060209e43a682c7000a25f450c8ad11142002c12387f0802300545678ad506022b44002800b14320074443813510f6007c0058acf15aa0074443887b0506001456b801515a2004454d8a73003621f40e08430803f13843a0880b08e213840058247078e1abc00f401d95ae00545678ad515a22b2400c83b90309006656385d1000a28643c086e907de006c33084910026235200bc6e90115005656586b315a1004600e8ace801f170413d82e90e7d002609a88050eb2032c1ea83f4800b002c00480050da62b2c3598ad0801300243598ad080132b5c0048005004a35e4631800f18f22b1c564869f1596353c67f8061007a2b3c0088acd002a34dc01484c300622b442e88513006e00fc70b88950f0219ec3d086eb0056004c011800b08de113400b84970d6e061c151836d07720f8c7498ee31da639540918369003100de5668005004a2b3c00a8b4912da2b5200acac7000a2b443c0800f1592174428983b9159e2b2c0ae84f507de130400d86e912a203942ab81fd10d21ae40098043002a259c24883ae804b2b340048ad5000a0ee45658acf09ea003c564800b158e0c041be8997088e2b4443d803707de2a6c2e883730d7a1aec072895102fa118412581c1092200043f2855f0cee176c416802080232b5c56a8ac7159600145678047159a2b443c0800b10f601940ae84f506020df401b8025093e12e435c824708de129408386e311c2032c3318805002100960028acf004a13d40854023801e2b244b38e17158e1e042e887fb0cd61474701812b095e008c402809d0a8a0d3a01bcacf000a00fc56340198c561fe401b807d0031011e56a8acf000a011c5a4802512d9011e56a8acf000a009427a810a804b2b445638acd0f02003c56485d1159e2b2c0ae800509ea002c1f786e91536254400d85570eea039400981c102fa009426484c7095600fc4b384910fca2b54320886306fa01bc3ce402593062b4454d8acd0dd22b1c3c0800f1592174400d87750382009456583ef01ca155c009810f00562b3c4a88a4f02ba001427a88bd011e259c24885f9053609cc3068ae50d62191c0b6860303d5002656b8009158e003c5648acf000a002c0258acd158e003c56485d3159e2b2c0ae800509ea002c56880d50f022b540238049009a))) (q (ReplayFast.packedGroup 4 0x6d40a4807700b611cc422814f03f213f4225401380b22b22008c00b0d662b2c0048279000a00bc35d86bd060e1ae45518ac70bba1e0404884ff035a0032004c005158e1e04066800900261ba4205400d801611bc006400f959e003c56886b31596087435c8ad7000e0014326800909fe00bc005846f04f2020c006400f95922b3c005846f15a22b5c00380050c9a2b1c3598acb00122a8c4be8039005e17743c086bb0d7a09e400786e70e4e109c56a800d0b460102007c00b000a1934565800904f21ae4237802f15462b1c3c0809109fe00364b58652801300140178ac70bba1e0406686850026007c56a400795ae2b44002800715b21ba4022400780162b1c56880090baa001456a85d1159200545678007060200b407280010bb625b2004c00915aa00540088ad1159e0c0436e800d001e002c25d82b8801b2b4400287d315aa002c123800904f20df423782b70042005456784b306020b1c160800c801f0c04563878112da0194049400d80f2003c02e841c8013002c2378ad5002200545678019005a003400d80051432002c23784e1048e0c041be8ad7158e2b443c086e9131a12ec08384a50cc200242c98013101619640198536801b2b54568800515ae005c3e9800b08de13841238acf060225b41dc800c803300545678ad50602) (q (ReplayFast.packedGroup 2 0x140228ad6800300043598aca8003002c369800080072b4400186b315950006566800f15ae001c5688005005e2b3c3598acb09661af435d800b001209e456a824709c20c041be803b00221bac37280010fd20c742528013001611bc1238ac70f0217740428035060e00140178aa30c8e046c010800d033a) (ReplayFast.packedGroup 0 0xacd00062b440008ad90dd2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800001080000040080000000000000000a0084000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800001080000040080000000000000000a0084000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800001080000040080000000000000000a0084000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 86, 91, 101, 103, 171, 182, 207, 212, 235] 0x800001080000040080000000000000000a0084000000410200000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
