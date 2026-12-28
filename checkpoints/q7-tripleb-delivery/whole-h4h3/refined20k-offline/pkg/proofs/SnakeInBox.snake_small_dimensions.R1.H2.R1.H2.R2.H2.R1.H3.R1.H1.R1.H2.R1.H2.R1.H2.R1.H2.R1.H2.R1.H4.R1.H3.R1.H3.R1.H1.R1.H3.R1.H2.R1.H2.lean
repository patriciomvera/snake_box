import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfce36f8aef0dc10fc652686bb15de1ae21f6c44b156611321efca530d421e3a108c21114a50d261a48a58841b083452943d788c62ae423243d38e4e285c3ad43d190be07421e0ca5705ca2adc17043bb900e261a172c2e514ad0ece0f38552842f085c52943af85420a6c0e7407980f2178452c43a3888e113c04f846f03a50e7e50c875a872f077438f86590ca50e560ad845c87271c7c1b3c9f513bd0d960ee86590d3a194a1b1c217154e08421afc38106fa074a1aec9ef135628d21aac79b0f3a29a21a9c9f513f20cf21a8c913122a07421a6c3fb0a250d2e47188e714d10d1e44c83468693068443a8347913a075219cc113022a074a189c3230642073a0d0ca5910e2068443a430f86260c3c0e74337862e0c540e7432f85d60bc40e9432d9dea3c12124c2491a6d0cae1248d34865309246994327849234c2192c2491a5d03ee07d8c4e860703ec62642ff81f6312a17dc0fb18910b5607d8c4683e307c462042d383e230fa168c1f118790b3e0f88c3a857f07c461c41f383e6309215dc1f318450ade0f98c20855307cc60f42a583e6307214bc24117850a561208bc0852709045df429184822ef2147c1fd174108261048b90851b08245c7422184422e0a123c221170107e65b9824703f22d92145c24716c10a2652385b8850f292c048828587ce0412141c60d0f2109c618e81ce84df19bc373425b94ae131c12bc28105b90956376865f0d81094e0ed85dd109a175a128c1091495093e6a58d4d04970a0c52b42499a5600046964245984e199461442238ed21dac3b6876f03aa20d441c8a68805b292c082802d021508160ed884b10c62964039806c8403245c48c81d083f729541618053059507ce60c81dd183507c661a8c370cf507be6288c5303d71a6452640fb9886078462240f597da03d45f7400b80162ffc5f68bef03d6002c11a824117fe03ec5d98bc317aa002c6008bdd17cd07ae5e38a93179103ee5f78bed17522a245d5400b849203ec1208bc5046a2edc1118ba704122e5c0f881ef03e607ec10081eb00163c0c7808b268017002c59a41eb83d62d0a100c201169907ee0fd8b5a83e707cc5b541ef83de2dea0f8c205171103ee120823503fa08241108bd917b62f1c5e48bc317662ed45d48bab17462e445c180fb03f207c45b18b6516be2d4c0a38b5081f72dcc5b68b6f01f60912124cbdd17d5091e1238b4f03ae2d42123c1f116a509163138a4a84832ee40ef8bba846b07f41118ba483fb08d412081fd03f207c45ba8b7716de2d8c5b28b5f16a605045a8424184422e1211ac2091725088e1118221040a2e1a111c209172908865be800316fd08265c581db171908160f781fd16f107be0f981ef16d107ce0fd81f316b107ee10081fb1695080610082051e023bfc592420580162cca100c1eb168107f60f781f916cd07be0f981ef16ad07ce0fd81f3169107ee0fd81fd1dfe3bf459141fd80162cc20fdc1eb167d07e60f781f116a907be0f981ef168d07ce0f981f91dfa3bec59041f980162cba0f9c1eb167907c60f78b4503e207cc77c8ef7163907ce0058b2a83e307ac59c41ef83de07c477d8ef9163d07c60058b2c83df2cec0f5ca45166d002e5208b288013002456b800a83d3002456a800a83cf0024569800a83cb0024568800a83c70024563800a800f0024556800a800b001453c800683c3001453b800683bf001453a800680070014539800680030004538800283bb0004537800283b70004536800283af0004535800283ab291c5218a6483a729145208a6283a3290c5238a60839f29045228a5e839b002c51f8008838b28e400541b991ea002a0dbc8f3001506b63fe8006834b1fec00341a18fee001a0cfc7f5000d06563f9800683271a3400341918d16001a0c7c689000d0636343800683131a1400341878d06001a0c2c681000d05c633f800682df1804003416d8bfe001a0b5c5fd000d05a62fd800682cf17e400341658bee001a0b1c5d3000505862e6800282bf171c003415d8b8a001a0aac5c3000d053e2df8006829716f400341478b42000a0a0c59f000504fe003859d000904f60038599000904ee0038595000904e60038593000904de0018591000104d6001858f000104ce001858d00010486001858b0001047e0018589000103fe0018587000103e6004858100150396004857f0015038e004857d00150386004857b0015037e2a5800881bb137400440db87ea002206cc3f30011035e14b800481ab0a5400240d385260012068c28d000902ee143800481530a1400240a784a20002052c24f0001028e0b88004814305bc002409f82d6001204ec1670009026e0b280048133057c0024097827e000204ac13b0001020609c800080fb04dc000407b8152001203ac0a7000901ae051800480d3027c0024067813a0012032c0990009018604b800480bf01ac000405d80d2000202dc06700010166032800080af0184002405580be0012029c05d0009014602c80048063015c002402f80aa0012016c053000900ae0288004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9622fdc87514b117e64168a548bef20ac52a43f783ba050a19dc33b14b10cfe19f8a5886830d0452c4345868a29620f1c1e307ed0d0e1a18a588beb078434745e983b601b2073c0e7149103c60788a4881d303a452440eb81d62922077c0ef14910b0e1618a548583075c019429985822952002c0050531117e22f8a5a8bcb119c52d446588ca296a231c46314b5018e00180628bc30774329424d800e093216fc2df14ad0b2e1658a5485930b2452a42c5858a29522edc6bf1499175e35c8a4c8bab1b0452645d38d7629322e8c82514a9173e0f48a348b9b20a452a42e785ce295a16ec2dd14ad00260048a3c8b971e3c52945c98e8a293a083c107149504160828a4a8b8f084c5294215842a294a1b1c36314a517160ed85d68b5f18e4525459f8f16294a2bcc78714a511e6004857888eb11d423c8a66856f1dac1fa4293949a1a5c4cf86be807700ec52a85af1499088615b8293181a303c6028c0317ba292408d8a4b17da2fcc5f08221178e183c5e4429385262fb42cf8a4917ba2f841108bc7016a2f2224fcdef093e37c22e1ca530f122bd43c645c1855e0ad40e7450b942e1c9c28545bf94b614fc52d815b03f916f606380c3039d16e64628b07119516ce64086f51905101e20381ce8b4f00242b485788217042c525426f8dda09ba170ca5705ba0b8413a805703a516964da85a393162c244c1454d8a9a2dc2149c29317ed10ce2198ec88b4310cc763459f85262fe2298c5311739147e28f8bac8b3b26b44c5459b904e29522cbcea31d4a165c26b8a5a8b33134425f8a668b2f3a8c4db8ea485e7367c1798da08b2b33443b88cd28b27293c3b5865f0e9916466f7889f1be1163e688823d1a1d163666f8cd119a62aa22c5c8ab14d116264bc89de858f0b1c52a45878f661e1a2c2c60d0f0d160e3cb87888b030a04233457f94aa0b2c53d82c68afb09a452c457b94b20d7c2baca59060a0edc1a2456d93de27b4534456193ea27e452c8269088d107e20f8a6913da27822aac89b112e29a22a9ca4901e229ec076439f8be60e7a2a8c80b0a9f16ac41244f98d3a1a8c0e8423d8f6e294c11e87c3149511860da81b3039d0b8e2f98638852b19e436f428f85c6295a120c4030962111a11ac46114b507f626a84f883e7075c2d341f18d5a1a9c0e8410f909a21240e840fb94960944543810e81eb0dfc1bd8a6681e7367c1808da0819f232458588c48017153c2a880fb03e2082461981f3052a0a3c00581fd046a090460a8c03182e2f1c5ee80f3178e300c5cc80cf149103ce5d08bb501ea2f245e38c0518062ea45d580f30c36292a07acbc317622f045eb8be701ea2fea147c28f17a22f745f2429597ba0a545f38bfd0016305a2a8c1ef18b9153e62f8c6e857707bc62d42098576153c1498bfd04120a545f4454f98260a4c5fb8bed17de30446028a9518050a4e1048bdd17c908860fc8bcc841307e41478bd283f30a4c2a78551041208842a681f88aa314c45cf454f8a3e2eba2a6c54d14962dbc2db8b6c8a9b2db40278b6e8a9734740038d1e8a9335640028d5a8a8f359c4088d688a8b38a41f48e2a8a873a6425c8e9a8a7b3b940f48ee6852f3bb40048eee852b0a3c5eb82970a3e08d45d9428f852a14f4298828e8a7b147c5d845319732293c5cd8079149114b633187448a5719e43d687628a4f0f444ee451f9752024c5d543d38cf21eb41e9451d93e61c4c4f1451784f60abc12c45118246074a151c0010546097c12c450f8e96293a286cdef1be20e0c4598a588a17277458689e284e30c641384509930a2bdc4c6450794ae0cbc0e980430781140650a890b13b913e6140845c89eb240c48281d089e71af452644ed94ae0f9c275c04905b907ee52a82cb03f6113c22380d5013e074a274c46f08e2074a273c0b70172073a271ca5707d20b9a270c833107a075210cc32f0589083e107821915561e4226fc87114b1137628d84030a25136e4cf89a304d20b0a26cc797149d134e73c89531cf5133e45788b503a9100626784011305133e4c1891114b512e625c89a114a9132e1408a568987296c13c846f0983119c54c8460809f013c52b43d190c20f4225eca530d361cb43c44035806a2922259c80303a112b642f8803118d10ce7618ec5086627dc52c44a58dce2b6c372449f914e228c0ea449d900a245c4c24499921e24340e8449785c2295a24acc87193512463ed81d4821b0434525448f90f22962246c7bb0bda1cac214441f940e107a245c20f14a5122626a82e2831b292c11b810e82e329340b8818d0ec5121e75681e51d5d1216551820e883b294c117841c870737bc1c18df0890339e473d895d12be075223fc10f149511f60ea84698fb621e222dc7bb0f7e0942084ca4b150a042222cc6971311024e04985f51495115e6e18dd688ab38dc0f18e3888873b3c2214453949608dc084444b94ae1334170443188623b62221c4311dad10f621e8a5887d30fa452b44418d2219d41cb418d831e063435c417182e2293221fc7170ca510f61a08ab3068510ee37786e688731bbc3798a68886f39e42398e7a88673b0c2918ec488633b4c0f38ed4830b200c42f87d10f9d05c60b881850d7110be397872d03a110b61a889dc8853285c33c875a884f201c464441f942629a220eca530356083220bc697131d0fd63b28b010eb9)) (q (ReplayFast.packedGroup 6 0x2c0c2e647898bba17123c3c76d0ec111f63b685eb0ec1057e0af84f2869319b43b587628327064c0c4876282bb17440ae85f8868f29641a483470bbe11f22f7c5ef0b891e1634b8a4c8a4728042918a588f0717240b5850e8eff1e5c34f87908efb14cc2a089dc8ef711741b6867b01260fd23bac7970ee71a4c3c847378a361cda3abca5904ce0df41a241318302060c138412f826204bc53346058af22bc4302475387ba02cc1d8469f8d3e1a6c0e8474d8b5607ca3a5c3ff07fa073a162c2c515620b223a4c7970d421e423a3c76515da1d823a2c5230a3627823a1c94f12a2075239fc9f313bd1cde29189de8e6b1a844cc898e880f1014203473394b6285a398c25d0bf91cbe3c887ae8e5b09842fe4725882a104c0e7472381920f741d844c18982296a38ec03702fa0b021e6c3cd11c22962382c90712120742381c80f11890f2638188d907922962381c8dd14a909ae13587e114a91bfe6fe8dff0706378c6e28dce8df7296446a84de8de7294c34987970b950d7652d846d0a5217920f4c8db03d21e741ae40f1949203c454180ea8dd7296c29f86e182b211720a6ca5b03a613a40a684628daf01dc07645319cfa14c236ace571cdd1b3672b8e6a8653392c70f83288d9737d470446a585a2379233acdcb1bc919866e58dde8cb736946dd424f849e363a32acd7b1b1d152e6bd8d948a8f152c2a3465399ae33b2326ccd719e5192e29e8cc08c9332ac66046479956331a16ac2d5193507be0f78c7a8c8b319463d464383de31d22c7cc6518e9152619286611bed0c96168865b1bc10b4616886551b990b4614886531b790a46148858f1b4d0a4612785491b21093e127829105a20c946a0424f849e35f2148c5830522193468245838b06192c67745838a86192466c45438a7a191c661453d8a7a1914656453d85aa190c64e42d5857e0b5464442bf83de0afc63b41ef854a07bc633417f82f2294c0bf8583149900ce007800d03ae01241d7803280db076c05b8073035201b221fc6a511fe077433a865d087d121e3ce81e911be26ac4fe8a34851728b44b541f983f22fcc145854318150a960fc82a50a7a2fd2219c487086519ae33584328cfb121c33e46c78cd619f2362ce771d111b0e73a8e888d8339dc74346bf9cea3a1a35ece531cc91aee7298e628d73385428f46b59bda380a354cdeb1c051a766f68e008d3337ac700468f9b863762346cd9b1b611a2e6ce8db28d130c9c6c3424999f20922343ccfb04911a166678ce28d0733346714681999e3392181cca3196d002e0058c9283f30c0c0fc8bce86072f2c5f142979dba0a5a169cedb052d0aee76e8ee0851b3b6c7704209841231f2005c209001631fa110c28d18d1082634082bb06060b4c110820918611a061468c6c8cff0a3463542979dbe0a5a218ced1086110ce76084328cfb3afc21945a19d7a1682338cebb0b41121e74b84868cd73a54243454d9d261532333ce910a9914c674785308a8b3a34298451f9c4e147a195ce250655115671184550a8a38c222ac4551c7d19866ee865b9b9219566dc86539b46163e6c68549849e35e2193cd49064d0bfe6a382fe85f7350c17d45479a7e0b42127c3250a8e152469e824f1a9d15262a48d5c8a8f151c6b542499a1a0922167cd0b059d0aa668382a88a97340c14843258c9a0c942a58d010b1e344a2a5c54b1a411936675864b99aa192665f86479952191664c8643990a0b5663982bf83de318a152cc09051507be2a181ef05aa0afc6158c07054907be0f78c548a872fc429ecbcb17bd091e5af8246865b2d741234297865a0a5c29e8eea852f0a5c779432d865a150c29e8ee88a870a5c7784487890e3aac2a18ea0890f121c75a454d8a9a3aa42a18e9e8a9b121c75945318a623a9c2a18e9c8a63121c758451f8a3e151471a451f88aa390a195c32b0a8a38ca195c4551c810ca619485451c5d0ca622a8e3c864f0c9c194824f1aad0ca62a48d64864f151c6b942ff85fe0c9c1278d54864f15246b142ff8a8e35c217dc2fb05fe093c6a942ff8a92358217dc5471add0b4616882fb049e354217dc5491abd0b462a38d6c84930924168858f1a350b462a58d28859f0cac167858f1a310b3e2a58d2685530ca4154858f1a2d0aa62a58d2485230c9c148858f1a290a462a58d22851b0a3417f8221185e0b42146c1ef18b10a2e14582fb059e0aa4616428b83de315a123c2910a3e14c4146824705161532320c03b149118fe70d8e190c7e38641e48e1a8c7f236452c458b9bde37c4286858a8b0b294c3d985848afb27cc4fc89f50afa113a31eca5b0a66160231dc98b09ae295a28bc0010a2d18e60ed80ad011601b22b0ca4d1332199c36044cb93e61582233c9b514b626ec26584668c6f076c047806c84b3000412f83fd04b118d60ed8073061601b20a1c1dd02e6055c0a141858002061212ac25514990dd61b98ab906e918a6308871904a5189e1bb8a8706e1188e4638ae51199084e529848b153a084a310ca4f0e9a2b743a5410982120432220c915088102ae0ef80aa88bb117452d461f8e92293a30ec747149d186e3a68a4e800f001c3e546198d86293219ec33d14b1185e00087ce83cf079c5154615927e296a304c94714b515de0f4857681db03b452446058f1a294a301c78914a5180643b8a588bff21cc52c45fd8002) (q (ReplayFast.packedGroup 6 0xd0246dca530c26236a478ca1913cd23be1b98ab506e123b652c834515060cfa470c26703a5237e52c826914b20f1c1a248db824203fc46d8a528897013422548dd8086042203cc0791491236e3cb869f0c0523063938a1713cd086652a829f043122f60ab845c87a7024c04883d29173295413481fa916f27cc4f3442f918a1c0c21748b3936a22c2217c80d085d22c6403881c805700ac07d43f180760fc2302ca53047a1c9c30248ad8072074a454c3c911aa0cf244dc89b14a51cce0ab8732914f08f43b148a38d26175244fc60d1495133e30684cf1491226e3d686f29133094403281048c1f184c1e840b5816a183c52541a58bf205740d281d48bdf181c2f74897942e2772449ca4b0226021c085406981d201a40754161860a02f41ed816091230f9c048836c86a709a41a947c58cf619e411a46c7822e046453346bd81ae074a35dc7b30ee910b650b842c854b07e4152811b17d91ae652c833b157e0cf21ccc3c907d20e64466466b83c207522cbc5970cd518fe31f86b886531f1431f83288a63165c29845458b2e151222ac63f08a919fe122867e8a8f1e942a342fb8f4a0bea17fc7a505fd1a263d286888443091411041ef848e09140f74209848a0822168c2470f4a09141688dde849f091c12287a5049d192e12282470c95150e12282470a850c9612387a5048a0c92148c247048a1e941488dba8c87091c12286428b070914123858285ab091412382d4857f091412382be854b091412382a483f3091412381f88a7b0914123853d198d0c0e00583028d4b09143d282470d4919f62cb86c68867165c21946678b2e19f22a6c5970a99159e2cb86668a771f1435e451f8f8a1aea195c63f0655131631f8e170a3d0f8e3e28e4e84db1f14728426b84d609b452c42438a7613141f182430ace11e2447c15907ed222e3038861118922260e7827104ff09fc1b6417782e605dc0e745878b0e294a3bcc1810306073a3bbc7790eee0752443c3e911d2295c140836c910b292c1f3810b04a2023402481ce8bff17fc58185fa91072964182835f0879220652a803705890f7e39383de871b0e141c68a66859329541788039059118ee31d898b10ff26d452d407980f2293a43eca170cf21d8a3f9ca591b8e0e0c3f947d98e0a07443ec892290f7294c11880b10b8d21e61238245057e16cc24a42ed85da0bbc53345b1901216a646a88c683e716c42d481f290ef362c52b8dad1b5e21d61798d931aea35fa439cda91b560bcc6ba865490df10c4338844310dd21c63ae8af90eb51c5638a8a4e90db1db42f3875e8f8f0fa416e400b848a317c436800a8f8b391448d8e46848b29341228a4e8b2f165c52b4247848e29223d2c7a50f8e296231fca490c7e1f1452a486f9dc60a5a436c221041121a630385ed0b891eae3d586971499219e032806101d9067e52a85ab0aa2067c2cd4865942e242c4f14863898e12a242ec60b0b6a1d322e4c5b318c10cb652d8281043f131c22e403f843e0cb42e44035807e00d416041fd83fa296a42dc96712ca07521e1c3c30796299a0bdc17902f62612428c3c90772188a244ca5705021222423c7ef0eae074a422ca171216279a420c1d103e220e241ec3e911d20dda41cc60b0b6a07ca41bc27906fa189a08dcc050236300a0cac1950c1105861dc83b0828f05840a381d0817f02fc05e88c6906b0a041ed83769067181c30581d08f8729643e18a54905f293437882938d2e0a4a416c1d1093219dc1b2482b9202279a2d7c857105105060a381410b5d20a650c89e0904f28642a083768f0f179c3c3403d806a00f41604825899212a240ec99f082d206e13088148cd3293434b87fc8caf07440f886690cad205613e85fc900313a41eb406f810601ba0cac1950c291496292880090271dc430e48018a2a144a3ffc6ed0cda1ba22fbc5f70bf10bde17b81d28ffb2934376865f04aa2b6430c47fb8dda07523fcce6d1cfd1fde52d815108e20f5a3faca4f0eda177c30e47f39b9e187e6f18df88c3b293c30e8ae70c3d1efe2f6875a83f32f740fc432d8f7e293a123c32d0076091a3f8cd7f1b251fbe52c8077070210f23f6cdef072237c23f5c53f05020db456283788fcf27d452746578402195a337c66f0c120644373478d94b608d455b846482bf16b40af878c8fcb396c73647e18f6a176a3d5c21f0f55053e14a8679029d1f5e2a0853313c11f4e6538cae899f045452541699bde133c6f8416582d205942fd416f92da277a0b5c16f02d617ea3e8c3391495061e3b081870eb5137e4cf898482db123c0b684de856f19b415b47cf845208ec23647cd843e29344cf82548f970acc15681ce8f93069c0d481ce8a1f293c3b5850e8f8f34e41368d3a8f8b38641e68e1a8f4b34e41358d3a88db11b43d2476f843a086c533414f829e1b9a3b4c7690edd1f0e3ed85f9034a123a2fbcad90bed1efe3318a4c8a1f293c10f850f0cbe2932093cc051806049c09681d28f731ee4525465783a2195c2f047b9846e04123b7c76f14d11ede6f38dfc80df01bc2f44363949a1ed41b18a5282ab174c0aa85d485270a4c3dacae709e51eae52685ad133e1bc427947a588d6299a3d1c76d03a91e6615982ad08c11e564cf8697136a261a3c7c6910d2a07422ebccaf19890d8e2eb85db043e07ac1b1478d94aa16b44cf878b8b36) (ReplayFast.packedGroup 6 0x1c5c38c81d09013296446a848e8d2b202434a48bd94b61c9414088bc85830e2c45782c094db074c13383a291c323841af8a6d03a529be140853f11210dd61c0808706e929b6274800494d7294c38d85c294cb024452e4a638552336c678448b8a0a13f42454a61860e073a52fc30914a129761b68abf06dd27964f289dc94a30d7c41b8373148f021c0e9410780ae041a522c33d00d60d12154c53b0551151e29d8546859f14ec16746878a761a1a124c53b0491093e29d824e852314ec14849c594b6285c4e24a4394321c4c4ee49e595fa2792335ca5903a60d7c1318342858319ac0e940c7818e011c160493394b60a0431e809b08b9213e525809112650c36186884f14b123c642b88f094830ddc033836c947f14cc2a089e2876f0edc18283b0947b0f440ee872c86cf212c1b34a3b949601343dc4a3990ae277232ec9050cb928de2c88dda8fa7337c2c685950fa528d6525804d01f528ce1088485114d000e3f68169000613a2518c3c9077a0f1c463884b14b11dde3bb8a4e928b05544a285d4945f1c3444d44d39cfe3a042698e550d9928b6419891481e7367c6d080f305ed186630c8ad90ba919963328a4e8d771c6c35d487b90f6292a515ca5b043e131c514c09b0bc9289e12084b1013f027c22749c18b6a270210fc21f14b5287e52d867b043d287637685da810b02144a64a05901e281250dc80711aa188a508c67b06c918ee263863a851f295c1738a7f051d1c7e38f872103a113866cf84e11b4117d632f876b0dda17d2507ca5709aa013416e490d879e2432506c6770bc1282e40385a894131c4c4224395872a296a502c60b13790e5626a83949407270c4ee4a018a46146c4f149bf920226fa29dccff0f3e33f2104c53b041227e463c42098412323a4fccc8119062a8463849f79b6e36d4186884f14b10efe29184e513c50ed61d883bf076a299a139c2730bf90e5652d8535072927a640388fb136a265c4c749db931a2bcc4c149d594b607f426a828113a72b2422f43f788c2102c1fb448594a6121410849cd942e1c4c4f9882a939702d41e888c4938f37e46fd85911bb619822dbc9b507e5013e2db804f1495271652d8679136a18524e1c30d109629624e0c7bb052926fe4258684937b215c47488c4937726d420b421594a6122c54882148d0b27c441d46818d0a1a046688cd319922aa465d49b791aa212c46749b3901e26124d8c011002e09c413d83db06d920ee4ef8b0113c91c0605e863f816a180a28fcd9f1b420bcc41d8a54841f083c301426d8c7e09b2262c4c504d90bee262851e85530aa417d453b84123242136c26d0a750cae1368e60864f0cac6fa8e0e85ff0bfc3d283271b11115617f8d8487c70bfc6c1432b88aa0f8a066ce130655032e06580cc8dfb0e0c52c81690e021bf42c544d789ae26d452d44d789ae295a3cfca4d0f3e293a3ecc9f10fb125be27a896e902b005440a49ad824203fc407893092c326d4485881c8e5b17040e784070e5919be3378a5a8bdf20fc2ee85ee9213210c4b048df8a46237a42ec5231211181611b86048d2b1a5442e43df87be294a42cc9b514b6295c14084d708b91c76155871c8aa3154452a482d826e20b218ac4130629101642c85ee84c3101418382610a2d08361068a528bff17fc52c49ab8352032c18e86368f171e2c52a49a78e2e196434d85e0858b0b1452a46458cfe191236bc6d71491042e52580850215268e182883492431c4449049a1847a08c4438499b8e421c7c4c8c80f101a07424c4ca1513c9041e525810d1522041a25ac4b7096a299a208c9f513c1103e2078411039d260638d89de818303042f4497d9c220caa1c9c919072525de02582c092df07440f886730e1e197240ac725102925ae42189f512cf1c4c41449639086258a40dc74b1036073a066c0cd039d197632e85e092cb06540ea45cf93fa173a4b1c20112c327d44afc71311e1039e0778a8f01cd102e204840b039d24862ee892092bb0f841d8495b949608c406483e1021520b6099811f0e1e20b24acc0c1018a073a4abc6410ba102d605a8a4892ab292c0858a7d0219254e27a850892a318fc28f494f89a6296a4a6ca4b021629fc23f494b9bf225261f18e0d08a9114e525804d08a51fee37887fa928f1ebc3c84945832207524a1c021003e049c52449418b3e2bfc3014481886e120452d46cb8d960ca249fca4b07ce0134086493d94a61a4c3d685ca89672024259493b8c26184424c49398ec22ba43af45238a46293a49bca5b08e2054c3c6493590aa074440688c49267292c118810a926326d40f88982825711b4092812b09d124be06981d2925b32ec2ca8cc519b50a965248bdd054924a646a8a54924f1bb433686e690ab215442c81d0924321642f885c4862b0c5412e829b1029247e01b82c288eb045c08c8475067116c630689148b1b33842c68cbb198912b646a884b0b6212b40e8491d861214dc26e420d842a2a3c106491590ae23a42dc449794ae0a3c55a84968e5b09ec183872c8b53212c2d449118182244210cca5509620862029c05300ae039a332c6651499244604685e8921f02b405781ce921b0f14533490993ea237a483c26d1cbd189e140862686832abc1a048ff82b21e32232ca5b0992119247cc6130c22074247bca5904ce23b247ac105151a041a479c3c911aa)))) (q (q (ReplayFast.packedGroup 6 0x64c0ea45e799762b0215dc5e70ec90a5e15d82969627201c4c346fb8faa1bea576c60d13f52276043810c88ff0ce423f448f86a223020d2c5df113905b60b681a5091d03366fc80cc92bb02cc4ae4ae188aa365a47acdfb019918e647a84e0836306c431c4a7195c21d924f8c70d023a18823a7c64712c9037e06c80de815b292c0568aec85a71c3408e874e851b0a3416945378a6e29c22a3c54714e523c64f888f08df324b415446f78dee1be453440db81b6299a587c1f90b1d2c366d68a9c825f30140978c029583293c652859515812c2672e8e6d1d0a159c21982bb052e2b142a284371cfd2bb6046810c95bb010c03148099bd237f2300c8d510122b7430048bd91d21834465468f943220aa343c013001e22f21fbc01700260fda17fc68705fd092612482fe8d131a1c344443184921a2215dc43105750a36218828c845708ac3474ad98456375254ec22b1ba508261048a9c859f33dc16747a3991a1e8a512c54114b628924d8c9b114b529e63e48a7882d705ac52c48419322210232bc71f0cad1cbe38a872e945f2b6452c491f95da2962061c0c31495161e2c38a52902b247c52a46bb8c1a1aea388c3810a7e0c141ed808905020de2387c011102919764268710815f1c3c32e4033815e00ca3f9ca2f14a50f5e1eb8a5a8513013c14445158a2a1fca051c07b014508b652586c7045a299a46eca4b022a2372583c33904a12c163d68b038e1a1e42326ccdb0c99042e0858a4a93f723a44fd48239046205c4c342db85b20b6c0824b01892a191a57cc8d5100e233257bc8e91066232a221c5670885187e30f80cc954336ac5504af5847a172a554c57115512bce274878c95e318444c84aef9afe2baa4b2c59519b5037e06f8a668b430a044b244438866151421885a10576110c14b4ad187ce2b424b7c80f101a25ba576c7db115e202256cc5df116a17fa47ac1e101e5194e56c8a4a8a8f194c2a340e991ea292a02dc05b01d12ade1958e7095530f6c14e8aa88ca72b343294a739aee295452b8d8b05e618724d8c53f14ae24dc084ca4b01220f7429f8a57050226c453985bd00920acc55b810895d7364c56f4ae98972261a439c87314950e3e46a8807118d0e1e6f78df1070e0e3c5334129825204aa1c8ccf5059d0b061c882c084ff14cc0e7831304fd2b9e64587a295cb261c58a898294e709c4539468592021a12568c32315a129c61918a708e2317743884adf9b522a8256dc9f50e42277a56cc23f050d2b5e05a8a0a95ab163c24a4ad391aa188a388c71110d10016175800495a302341b64acf892a32c230ac24b0c292b3624a8648958f1514562c5a108852b0e6c08d92858322d41604ac18c9229fa55ccda91542373a3d2c7a5154119be0a7866e956f0b94497836e956b295c13a82eb05c92ace6f1894a955f27c44f342a999e20aa2556c4951962331235ec37714821af24e3c71f06cd17f613d85fc92cb290419745838b06151a337c66f12c9030e061808d020914566e88de3138e14546fc4955810e255238ec047015e1c72116c22d04a12aae4fa8a08806700dc0194aa986360ef405e83b091eb024447a4aa592fe24ec46349fd91f2231a4fdc8d5100e233a32dc9fd13f629a22c3c7b30b0e2bec2cf424f849e0a4432d8a8785e635d230ec6550cb505ae52785df02d6187244ec89d0bfd2a0e47a8a4a930327d44c046cb8f860752296ca4f13fe14b2192ca530d421c6c3014245848a0c946ed85910d9527ae4f589e08ea70c6c1de87528bc319cc2f04a7594a61a8430149f791f61cd2439c6c701f5197635386730cb921be2a6886e871737bc1c58df08f4b362c52b8d811b2621ca338c97f13bd1526127865a8a771b2c122851587063712269ca5b1cce39b426943298ce2110a123c5150a32299a122c9f714ea2a0c29d83290f4a091c12285491c1121e65418a7510f1196e4fb865a8d1f27dc347445793ee115a0f7ca7503dd0b464fb8a75150614ec168424f94ea2a0c127464b94ea2a0c325454394ea2a0c2a1432593ee2a0c53a853b0649190e53a86428b0729d4541858285ab29d454182d483f329d40fc44959506125229eca8314ea14f2181ca830605002e541800b194632e2352c9f7150629d429d86a488632a1c2184443950e110a550c9f71b7d2a765418ca08f472a0c64f422b93ee370208ec76b0f45042e115811d02150a4654189f714ea362c148486f950e199c4374a978cf60cb2501c30914052a561af8a588b4b242c2d24a938c92193632682a895230fa4474836e81af0c3442583428147035c05181d2951f1ebc3868748925f01d402b892e88f30f9423c4a8d8b5a0752545c467130d2a264258410950f2a1c52d8ecb144a3b32543cecb0a823b322c6cccb0b19112e2258a56950b146c291873716362782541cc950e2a325a1e6c3cd14a9015602a81d28c83241c73842c38c820b0a48fc3c7123d136e01b84da88b3267c22c4a818d561692166c3c705990906134824094ff194c2a3421994aa074c01c821894fb023c185806c8a2f100c190825f0a2d29e60e784e7062618da53bc26905950b3601c82cc8ca31984365444584d21112327cc05180619443278a68857f29d45258bef02360afa42ac1d110aa185a152c2a514eb2f1c05a8bc890170f8c6cb4805900a202c0e84a73839e29c6047836c8e2f) (ReplayFast.packedGroup 6 0x296c266817f01360a7c52a82b1102216a405a8a4f1492212c2ed83e90c1a292c02684cd0c26184438d8a5b090e1e5c05288f111c6239c0ba817d0c421994053818f099e044c06384e9164a1394224417f81a205fa056ca890a822c9419684c30e6602b20bfc53305022b442e040a791ce1acc05340ad8b820ce4056417d8ed220c411141758e1a1e5c52a88d50bee1f543ed88f90cb227c431085ad0ed226943c541558c1a1ac207bc08d0b81031e0898339013a09dc16f409b8136293c063891b0821031e04d8a4f018e212c1c740c78136293c4fa871b0f2e02942668a5b018e05fc0aa80c714b6026c527871b0f2e133452480f7149e031c54740f79496013430283e71506024c42581ed0f12150459280f7016202cc25e84ac82ab295425886a109520c941058573109627840fa86710a82231c0678b2514920f241f4857f065e219c51d8a8e81ef292c52d889904a2045419c80d389d209dc2f240c7949202d452d809b149e1c6c3cb8a890c1a15045258b2509860f9c19c86a1031d02ee1ed8045009609c435e409b8136293c386409d86020bda04dca49035a292c5278797013602d40588a7481371a8404d8a4f0806133405d8a4f0f2e06b4525809d035a0f9c525409d831e027422540bb94aa12c4254856f0fe5027602684cd0175026e04d817d02ea0c4a04dc09b14aa12c42668403149e027452781790fe50276254856f0fe5026e5278797035a292c04d80b50162170a04dca4f0f2e06b4525804d02aa029426684470136111c5278797035a100c05281eb018d026e350818f0136045c08c85230a360274225827505d2034c17a83770a5e091a04dca4b009a100c266818b031e03dc04d80bb0671112e3cb8a4b0806133419c8b050fee24ec4da88b0813b267c46a8797107e02ec19c81e1068e16b437884f28137026c224809d01320672063ca4b009a17f40634447835a0f9c525409f813e111a05dc0bb0895026e050809b03390b4e1a88a0c83171ee40c541ad8c1a1a8452787970d61063e525804d08a62bd412840bb81760b720aac6a1149e05542b787f282ab293c33184cd080626643cb85d313fe06b4527817902fe236c30884f5099a100c4cc8a4f0cc61e5c0aa89ff0f06063c0ea87dd0e02248a0d6c4a9096229543ef88d50b56201c2fc852d02aa06b44a285df05a514b649184f50bba14b2380c743149e27fc3c1815510b618f2358c7af160518fe3068a8e832b0c640ca45d188ae1a62248c7970cc61752053ca5511aa293c4718921014d0576248815c8a9f1da43b1415d8a9e05b2053ca4f0e1a1e5c52a869f0faa05742e880a70bf1176e408829f12522332292c6f10bb5142e4fa8346831f293c32f85d5031e1882107c677134d0296266826b014a083c40882b1053e295442588d50b52188c46685f7149202d4309861114960fa40268b270e4e10b452d828107f21fdc16f83390602291c49f44118e360d9a1fbc99113ed0e3e38d828393ea2b8a107c6a1014a083c141890b0a150a0e2668a4b07ce013452d828105b9083e39387af05061e5c52741ed8e3610420c5caf50209029635080a4814f1ac431089f110621da2052ca4f0f2e02940538a490e1a0ad4266818b149601341f380c70fe602c411b8a35147602342e08149164e0ce20a4c14502920fda063ca4b018e255c11e808d1505062e386860d0f5e1e42052c0a50ade293c3f940c3886e39fa054c1d3065e011417440a58806030c5278797014a13340618a4f0e1a18343cb8aa51562295450540a594960f9c054818b0e1a292c1f3804d0d421e5c063823d014a02345418a48814b13344ab80a505b9062e52583e7009a09ac26684a909722ac452a88d5161620b41c740c782f2172a061c40307b6293c3cb826b099a1a8406184cd149e1e5c18d870d0c1a2a941ed84ab149218fc397870102fe083c10d81ed0a4a2ca41da40c38152062c386879702f229d40ba81791496013435083db1176172c524823d0ea6030c063418b895212e4558882d0a9e2aaa054ca4b009a133452d863d0fee14cc21289d515fe12a40c580b501522922552c4a902f229d2490c61112411fe637a819c8c2f296c73484370ff10e3e2a7838f154a185a4abc17d163d17de2fb8a54818f013413584cd07c2031c05282dc818f29540e78807133e05f44ab80c69267296c29989328c2f184c30888f9021e264430b4b219496013411f8b20965704640f1446582a2119257fc6a1095205e44a0475d8eba1d7c57f4b0b84960b722a7ca551616213408784b30a9d2ca62978478960f1e5c38b86028d0f19142d98ae685c71ebc17140a9949602a458340d194b614cc34340a98152034417440859496044c0424b25964a296a593c0a901a20b7a592c15108e21e32478c7270e0a23c2591c90f11b92c8652583e701d1125e02282f1092d2c7e0ba81ce96370f6c1d8474f994a32bc3a78a4e95c7278458d89de8c7f180c57185ca8417082c31f4b1d99b60b3a58ac91b13052bae2f98760857f29245ee82be8a7736b4115442994fe165452742d185a214ea156ca4f0c96165453f414f94b6242c0a74195855a17f20a7ca5b142e19e4214887d029e059c0ca4ac180ba0db2510c0f303be13824c6c2a9125b32bc496476594ae362c1798aea8013239c51087bd001118264c689870d5a08020cac609032a)) (q (ReplayFast.packedGroup 6 0x92c14089c49247296428d88468f1f1e3c2f0491194b2148c13486b89193165453f40ad815a296a1cec39d0792188a2c2ca530d561612444c53f111112ee52d84bb08d61f4a259c83309662322418ca5b098e103431e47638816073c189851184be17f21a6c5330699059e3b181670eb50f5e0ab83d6861b293454687e08143201c06a40558142015201bc0b9006e0c3206dc80d101e20c206ac6a1099d015e02b80d50a22036a487c727128d23fe230851291e3159459448bb901a203c4e34735921626d44c54599930a03e6445820081cb03e40728599165103760d58a4f194a24b206dc0dd01b515de10e857689eb13d439a47e792021f9a3f0ca4d0d2e1fec3f0488394b20ee444140e9846203a2108c23d0f5a084245bccbb0b2a2a4a452c533061220da450c30913bd227604988708fcf27cc3f3407f80e201fc2f4446594b60fe426487f71496130c2328339112f010407d488f944a1d121f5c3eb0b4d21fe52b83e70502283a400ca5b07f2200243cca5b0a6a0fec49b426f936a09ba20eca5302ee1072437ca1513122bf44ee486992920e0c6fc41418be6050228ec9010a39219e50c884312022aba2e9ca4d0d3e174a26fc20109bd08fe1888222833b08fc026819c8bc7148c28d81b88bb317642f185c48e87296c14086ea825304a43a14705854a1c1242dc8791499213614084449027135c26389da8587295414f82c289bb181426e44ad8412317c110444b896612b21a0c44b14950c36008834085a7047c16942d585aa0c32347c83f13f5116642b868e8293100c48d83fb10fe1162007c00f02910b8e1718a4a892f125c52b41a5834a296220acb09088506be20a81af111d1f9e4f18b1113bd15e62bc8a5283630c5c0d8425985360962055c07701551a1e19181b5016e01ba338c8610ce118065388762820b08f408245a59282294a265c6871499111629f836e880301e44fa871310250eb629189f5099629645648444874b12e426742e78c022962009c0130562295a009c01314aa0a7452b401390220b9c0098a4d1216296c48d88110376295c26b82810dd61f2a173c509133e29320ddc99f0d2e261a036c9010e5d004e52b8401074a1aac2d28a5b0a7e023c1d083ad0502004c1b6806d0e36293a009c3a507420eb435582e70b4a296c1408a5b0a7e24dc04788110026114c3068887136e2a52009ca4b011e114c29f88110026135c16d8983047a08c448b891911f215e45274013926e005400980d308ba01ac03a863703762212200c7e70802295a3f3c3a1074a294c4d58079011e213452d853f06da215c5248a5714fa1fac52c87e70bfd21363c285a488030a0452d87850b490b9e35583a1074a0eb4408891b08022a0426b8a5714b60acc3a583fb159214fc140808f08be0db41bc815310ae0b9c036871b149d0b9e1af8a591302293a036c08f0d560b9c2cf858500da2922173c8dd149101b60368a5880630b9c01882dc9093148c19e4831960e294a40dca570b420a0417347fd89ae262a3efca530f2e02d453547dd9216080452d81d71035112e1f0844a8fb739fc75b886e8fa7296c2f28a9b08c504ae38d89f313c504a61588a56824704ac094812309d11ee652c83b900e60cf22cfc83f15d901ee03d806703b115e62cf8afb0af1133e26789868f5f01cc488478994ae135402684e5141d1e0e1f483db0b7106c603981b08ea729542588a7684b309f412c47479236242c380474394ae0f6c12d47338ed21c343a344df8d42137a397c9970a111cae57385b314991c166388a4d18be16cc56a470194521172379cdf11bde1e6c3ce86b39142229453446b194b614d447f46718e5621a2318c713142e278a310c9b5121622c2069ca5b01a6074a302c56f149a293c3f945f983a609941d145f794a61c6c37945318d9a14c22edca4900720454075430d861a0aa2232ca5b03a613a423245c380f2204c52745bd9bf625222d4c71b116d15061348a26808f292c48781cf008e03ea297ca530d561612296c3d1139914064f9870513cd134e5258113113907ee52281fa8887399c72e8e6d09a63a1422144e595760b7a267cb1913090dce12e83af0bf90186035806106e50d060bb8976867f29641a0833e897b32bc66587d2803f007c00c808706be0dca256c1d110661d32247ca490ede03c2055c381010e044c0554487809e096a229c53f06f1112e52581cf0b7a012444c444787b60e3e1408a40861b0a9433f8c7915ce32c429e8965149d0bde42589de848f293434987fc84470ee44ae420b933226120faca4b07c2032451d41ed9496044c4aa41eb94962fbc08d8642838b295c16f8abd05c906e61e889de835b16cc5264105812618c4082419f8e4e225a0bfc72713b905f618683050c4505d60cf81d481ef215c28040ad942a28e2053c35f11d9029652d874b0981026e527809b1236100c208409b81360a7c52782b114aa292440888d5015a188c4638797090e02942ed80b50e1a029c3ea85f70d4206e4590870d149601341f4818b012619e43d687470eb607140be40c793ea123a056c09b109a212434f8a4f0f2e1c3458280a78c1a029c3068a4b009a184405a869f11f2062c0ee80f6814f0f9c52540a581360ac414f8a55149e29244088a5b0b52212c38d860d0bb6292c1f4804d015a026c158829f14aa20442d4860d1496) (q (ReplayFast.packedGroup 6 0xb3c1818ce9144e32cc3408249072212f462f82a509950b3e65283030d762fbc0fc867f041232cc34085b318be132c25e82ff059e1d3c15f849488331a5c20ac99f07a7201c4c243cd83f219fa1d9cc5f044208240058ca519661a0434484bd054a132a1cac15b13a90b4e65d859512ed04ce38681330d36196416943578f2e1c343b984410c1e1c9c50b88f90082244c4ee435384ca15fa13dc27b0f8d0cc6198852686a30c1c3b241ef840207ba1a7ca5b07f209da198c90b13590c964c8898e852b150c214424189ae126c4c3420f8f2e0c920dec6191499059e5248553079a03b20b1cacb080e04de52a8269102904d64ca859c82431e8439940418082183452540418082242c47c8677149e269c5264041824204d409b80410931031e0638a588083010452440c786fa23da020c04114aa1884526407d94aa17342cd826b115101065278a4d02c61c740638a590c22184c1a8860d078e0c243028727142e02d410788f90c1e000446085010a46237c1a98757048201cc19884030962073c04f807d014e0ce42898041069e0d5c0864163818e2964308861306a21c9c50b80b507a61eb433c8a57072a1aac4da8163052a013c0de8166872b1c9c281841b083218d40e78033149a1de426c893c837b0f4c0638a590c26184430683c70612285c05a8a4f072a283c02887570a8206f423f41638f5a295c1f3829f0d5626d433c866f052a013c12d40c7949e27d406381631411031e5278613018d0b8652b83e7039e170402484d305c204321cac6110c260d4421f860f0b510da6525804d0ca5006e52c81e1003607541608468865714c456240078f36001a168ca4b016208c404242a992fe22ea12eca4b01622372053ca590612029a128c31b0699080e2d684f283ef1c343c9879083e308041b340518c0a2472015c051005507be0e886590f1d053e302840d0a2504665508d8b0ca900460088a4f0fe6293206eca5b136a053a008c4ff0a0a13dc28184f1149e004440380dd11fe075c0f840dd8a0a295406e8a55149e046412e8a5910962aaa08cc5050a0620442fe40dd84b2296a008c11910c2293c28281b5036600440e785031022037412c8a5a8233201c52a40dd942e19e44858aab136a296418a86150e6100465278a490a0a13c400886710cba01e452c880714aa0f1c134833c8023218452580110be20f9c52787150356140c2788505143224e43b88a491496204402480b909ee19cc0fb8a8304a2226440381150232045c52a804906b60da455a885d09da074c415884514b611c4268878d0766026425a844c802306ac65d8bdd054a19fc104800b149e16543418ca51966332466f8bef1492292c08d81ef0e56037417f881118be216c15484550d1629342d98011072a21840da8e050a061c546ed86730406060c0bb86af19d23a2c63885e7100e1e9452a8d7714e6362c43b8ad905e614541158de705a2252435a86ff1cba25f4262832b1ce61b1420a84431cd20a0439a884509da12e4228857c8ce72924019880714a907c64068991040207c44fd8a4c8b0b135412b439f8f7619cc1cf4395872a201c52a8aa914910e5628284ff100e295438a881114920ef44ae8585149509f652d827d0729020e0418370944f0824152867e899b0a7c0bc84cc818f212c0634a0f8a46146c3188350846b296c0a984710469283652d840f065926a62b981608ba7293409080ff135216ac2e943b187c2032418883b093ff135c0278256874709a425883f9013e0e8c19782cc93fb246448b897f13f927ee33983968803023c20081d88eef04fc3bb48ab9bde22ac6f848779b1621da4fbcd8b14ae1a2c3468a8707c521de22a887693e31f2c01848779b2e21da088c11500860442216c3d10859095e52b83db04ad17862f081d093d728645754839940e27aa382c6ad101e20e20c8cc710b6622da0c4c19103121b92293ca170e26242c41685268bb321842ec46498e0a192238bc7170ee90ba635589b5131d041e08382e88927204425c84930a11273635e85e4938b1aac4f448558fd22152359c6b31bdd26de3508a4c84ef296c13b846f0fa5269642b89c314dd1a2e3458d8b1b2d265e2998a5e8b1f0a942c7493f8226021c0884023804600740538a58916f31e457340dd87220b3c06e8ce68553293c652874f055222dc0d58ce680c30c2403044999322126449f47738f5a1dca155ca5505562052131c023003a098a4c4c90b15010896112823314cd1d4637187510dc9034652d84d501a1254e4b789528ea70a7c3a941418242292c3dd884111d205024c0c7bb0be621c24bbccc919bd251e01886bc8e5f201c39745f58cda17d2172ca5705ca0b7c26b89468f231e843c84965901e06e24aac81110fd0cfe1e38a590792212c465406194b20d7c0e98061067d098e1af82630009251e408829f15c91d9613d87308a8b362c22a8d970d1621dc22b8a9d1bce1ad44a886bf1bfa25f44838e711d06159c219828d158a151473f8e6d1cb625246fc87651bc5251602182de9283295c6c580f30d191d966bf87651b9d1ace3598df0877f28941df493f8d5626d44c140a1933e0282496c51b06991d4e2588862874b295413482cb0ea60e92494c4b90962262a266c4b1099a12a223bc477149111ee29187d688ef02c452580b5149e2a3c526447588ea11dc23d86c68497) (ReplayFast.packedGroup 6 0x154017810c844b14cc1c7420589c229541798a5681e703cc52b419594aa074c197816682a7296c238815282fb0a940c88c6082cf0ef42cd415382a6117a092c2810a7e0f9c532410b98e20f32083c5111b16364a07cca4b07c22372065c3af0e4a1d0a047c037039d02165258049050d01c60388a4d149e1aac3cb8b0480e311dc012860d0f02292c1b48a4907ce03a433c8a4d009e16da028ca5505d60d4a016ca5505d60994163402594b60a04263802d07f2150401284e900a2021403883db0061021652583e7008602440834071805a296c14083f9004a14fc196867b098e0d3c11a8071010a2922038ca55065e292410c8071079229642718a4d1096188c19f869712fe25ec4ba8607149e0e5c192408580e229644258a1a8107060c01a4071805a014452d828107f2150401284e9098e1d0c1308a7d09ce1de401a872c805b296c26383f90e8601442e0802d016e2922016ca5b0502131c1fc87430a8200942748051055e0ac414f8a550b82023c15a87c9005a292453e820514362962016ca4b07ce08c44ac802c80a3296c14083f90a82009427484c70e86014452583e70062292c1578b2314910146529860d0d56161c527402983560142012c08305ba01c4525802501662922012c07114b6292c121802500ea0f6c009808907f2131c140835d0e8612ec085810d071a01242ad8271076a2922012c07101120f6c52d82810a7e0de418c83f9074e131c18e83a90e8609c4426808314a6009411a80291492167c170402994aa1d4c0148128810701c41ed808914b60a0404189ab063a01ac229408380e2296c26383f90e860a042a08573002602142548425032a032c3a98a55149a1a5c1ed8083004a022407c807114b6131c1fc8743050215042b98013010a12a42128195019629340448075070a256c5248a5b0a7e131c14083f906ba12ec52782250d76121207cc84d01f22354425859f1492121452787cd0f56142a07cca4b04620d02042c02500e2296c42583db0106022426383f90e860a04098818308a61fac03589ab039e0a8c0ca8a5504d60b9c527407180e202141688a48810b01c45248a4d01f202143ef8a4e81f308f42fb8a4e80e301c40358075070a296c26383f90a7e0e54012884b1436295414f817d065a19ec140835d0e8612ec52480f914aa296c26383f90e86181428b8753024a294c0b3852e81f3293c1c982a90bb2039c112803b01da293438280b509ce272c000827b138e074438f804f12f2094c31783f280e300944258a1b14aa12c414f808914b614fc26382811522292403880f9149e27d442582a9118a222c305820110750b7652986ab0f6618342bc8a4e844b08743b7822507ca169a0beca530a5e059e38d8a4e824b060c53c40f98d0e145c3bc85e681070094044801914b60fe429f8281046a0d7c38880f914b61c441fc853f050208d400c835f04c2009404484c70e8620fc041801906be131c14083e709d5020e5258a911492020a07cc84d06e20fa41f389c314962924041c26114b6131c1fc874300be295414f84b1026e073c53e807194a614bc306842e804b022400c8a5b098e0fe43a1853f050208d452c826106be17a40388a5b14b21c441fc853f050208d400c835f04c20224263835d0a821d0c25d897b0bfa292c01283d507ca059c185808310ae1852012c01906be02242fe8a4b14ba0de40be830b137a0f240e785c1016a183452482dd14a601dc01280e700d2049410e876f044a169a038ca5b14b21c441fc853f050208d400c835f04c202242638743152201c40e785c103ae10f42588a55149a201c07c88b0887b075c21e888b0402292409b881d149917a652583e709d510f64038137149101c60448a9114b201c41858083087a0f2442b88cb117a02d452981a90bd1059e29f80891522296430c89c302fa231405a860d1492294c03b876f0ef2059c242855d024518661b888570c2b0e643f78a488bfb0f9c275c379061613aa2f3c56f080612a22ecc8d9077a188a2e6ca4b022a225a152c2a515ce1e8c4fc858e8b53293c53185948b3b0cbc2cdc0390589154e62f81f88a87239446988ce8a83296c26387d28a7b295c2e0887e8a63013436f45158a660a04568451385020f9c275449189222932275ca570b8213ac0e7444d8b1e2b32142c04d050900161328004889311345588448872b0e5452d405f90962be202dc05f00b507e60fc8ae70f4627e458743cd879a31e43d1819118c22c3a124c4d909e21a04169824885c30b84525406180c22962288cdaf1539140e6d78ad8845736bc115445588aa1a2a280c4551b310f8e1f1868a89ff0f8c6cc44ad895a32ca279c4ad1969002e256800a8413082465944f1841232d226cc2090015132e42d8646896b216c65842a5854a19121d8c2a50cfd07e60fc864483df1c7c0f743a3853e0e8a1b9ca9914ae095c0ab87ca81cb15c41d84015802a0dca070c0e101c9126e1d7876289331a444fd4495856226a223fc84b155511a630385d888a327d44884443853614421f5c30912590cfe1de833e84eb08ec1f540e981d2292a01bc2a1006d098e18587ae84832044120420f841e294a073c0e7149105ce13a8262801f05cc007442982761dda087ca590d2a043c37d81d0884f292c5f7811b0a79106e46984268607207c284424987220922167ca4d194a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2a041c2b501050a160ff84ca84fb1c84234403785360d42006c00d006d081e2298a5683ff0a9425a41bd995e0ed20d7c36b033d057e4cf815e833f296c26a84a8833b24844c8414388ae1a72060ca5b082609f2023c49f0e0e10ba00bc017149a1e5c33185d3100e1a840de86d30d9e13d438c8510802f005c3558a4d1332124436986cf13162b944818905101e2bc438b4017802a15e40a18a5b002e011c0ce8a57009a1c34526879709921aac4cc84910182055c3d685cb046e1fe2060ca550d5629344cc84910136296418a870d0e3a00540e7833700e6067c23080c11432024c3d686c90eb5067e3f98a4c833b29340bc87f2808f29343cb814314b6103452a80170e3a13240ad8a57013609f43498a590362255c0e7819d035e1bd42b04017802a292c4748017008d050e52687970cc6266435085d511f610fc4da86cf05d20fdc57887190ee9011e525860d05c5005600a804707f2050a0aaca5504d20aaa0a1ca5b149a04cc023801508060f5c23b87970e36246c0cf886110be0f44307869f0efe075c487823d080e292c046828514ad04ae1a8808e808f2934023860d151d011e52b87970256296c3868a49008e0054525847b0a82289428e412b802a0f5c095804714ae13344e28a5482570f5c0238207002a15bc0958a5b0992050c0ff84770a1a29343cb86a102a9050e52d82f7086a050a1e5c4af0a420f2c2bb4047802a17f452684dd0e360f5c232860d0c22184c25584650c1a29241eb801509ba17f423b8a59008e295a255c4ab10be07ba255c47714b613245248a4b046e173452c8a570fee152c255450d9496295c286853c808f292c11b85cd14b6132413083e7050a152c2d3808d008d12ae52d8a6d111e034a232ca4d0f2e1c6c3b94047895612bc5258a5b0992200423281570a521b1c0234603813e211a2d3c5390b4d17f652683568a970f9c026893e8a1b023414244ff88c20faa26ec015149a026c52b44c1846a20ea23dca4b09920fe4261804d09fd113e0e9827913990f960ab81fc87bf29643a28851108d0f5e3f98a4c876f113c37c41f3850a292a0baca55133e07cc0ba438f806e126a0c7c3e907b6033a0bbc0bb0a95031e1ed829d076d029628688ab014902d6350899d099d029637b86fc806702241c088ee801f00dc52c83c70612126c0078922802b295c5268015149a18fc5258a57009a29343cb83df07ce2924541808d010e130405a8a5b09aa1a8423d871b071e25542e684e9018e063c0468a5b05021354183836102ee02942f280331236105452a418f831e292c0268a5b09aa00dc0b9874b09fd063e52a899f082a127448d891909fe008c47c874d07a1031e526871b113500565248a1707ca2964485871b14021e5c31f8a4b07be0f9c0268a030d422a0c26e80c7011a067c020820f031e0ce400780a114aa005404742f787ae296a05ac79714960f7c52489f514960f9c0268a5b0502135438d8a83010e02d423b85cd09d217a417b40b5949601341f38a83010e024c52d84d5041e02d42e684e90bd217f21ebc3ff07ad13065268a570c7e292452c89f514b60a0426a87970e36292c02683e707be2a0c04384c108ee173427485e905ed13065248a4b009a1e5c1ef83e71506021c0498a5b14b2135410780b50b9a13a42f485fc85ef0bdc544891b098117f64fa871b11b60bdc31482008bef1aac58245e994b60fec31e45b7938622822cfc30507ba29422cdca5907720c143f7819488f711ec35d8a4c8837239420d458783b6264226ec90b10c220b44c889b513b511ee5268357149a296c525895508f6295436e84dc88f7292c1d48a5a80472964133883708f6008a214ccd30852334209cc139027608121efc23d07bd161652d83fb069e13fa2bcc71b0fcd0f7e11b83de8257285c095455b94b2371c1c18650802f29344cc87970cc6005a27fca4b0d420e3c3fb833909fe03ec11e85ca8a97295c52d85330636142c1ed80d105022b043e544c1944a130215dc76d0575150652b8a5b0a2a034429e4531862a023a272ca5707d213943e3452f80d20cba28bcca51319144e1f3889f0f05144630887488a17161452b44ff949608dc23b80fa89d704646e7416794aa0a74178816689c7165458e4017949a1b4445140158612005c204801489c32b7c281435394b2210c1a944dd8d42267c4c344bb816a11dc30144a9964a034a1dac3b51b9d10be217849e88b327cc22c448584d2146c522445f811e0cf652c83c700e60cf2229cae106d1041e6bf8106889f06b4567443d959e2c02217c7090d650f964258aaa820f140408343cd8cbe06f21dac6f915dd04ae47e812a868b2964134851b06890ea652b828107ce1e2219eca5904d2146c19e43a1853a295a1cac7b10f42196a1c7c477016a29d21c6c40b089d0de625884b9136e2612173c4d7098e0b9a1b8c84b13cd0da658688750a210d7e2d6882e868f20fc1a340ad92360fe405643538a1629621a7ca5b07f6130a1a0ca57098e144a19fc81107d20e84462412d825a2922173c6ab13050b861698ca70979063e2d28477031d0b766bf84fe858f013c29842b1949608dc51a42af86121372123ca4d0f2e091a151c1b50ef109ee0bc882484e736042a5425386260d32121c23d021908d61e38450842f0c2c530410d94a6085c54f85c680ab073c1878272805f) (ReplayFast.packedGroup 6 0x8a029ca250ef5008e52585cd0046074a023c833137900f652686f30d66011c3858202802f0ca414b400f801e2932008c5190aed003e007801108fd003e008890b14b20c2400a8a5314ae003c3108010801f295419e800f078e09a409084930591004601e8a5701a2005c0088a5b002a294c11785bf018213ec2738063083900f652d83fb002e019c32e8a5710960054529803d0ae215942ac84fd1436026c52a8053122e2464419899114620162029c067002e212c00a8a530ae2286c52a865d013613f42ac856514ae296c29981fd0cf61c4c1b28991073a016201eca5714b614cc0fe867b09aa18f400b80670cba1c4c14080d113ea212c008801514a600f405b891713a2246410084f910da26440eb83eb06ba0c4c1a68519084610ac091805311aa286c05f8aa902ba084a05bca5714b614cc0fe801700ce212c008801514a602dc0bc820d032e04a450d84cd14a902de745801700ce197452b8a5b0a6607f433d871306ca264448484d50c7a24cc14080d1002239a400a8a53069e0d742398127016e198c4cc820b0d461f6205bce5501be02f405c80b715ae126c52a40df87d6371423584371bb60054529853309aa00f40c58cbb0b2a0f2c425806719d2084c10e821b0ede329462f838707aa0824169839105fe039c235828109aa14cc18d88350176094406f82de81cf381450d8a551aee0ea42a28bdd01ed01660068a5b09aa18f414080d10a660d742358123093602dc343819f007203ac073876f00b20f541b640f797da0a14531406382b614cc19184010c6d014e52d84d50bd211ac29983fb164a034452a8259011e1a1c0cf832f008a048401c80630346243200bca5b07f6005a01ec23908f1005e52c83090022296c033801514a60fac2b2855914ae034426a8281126617a407b812314aa1c4c403813513ae245c4e889191392214441983df0f06011401e82df0436089c0d1801700a504d652c8a5b0a660044157801514a6295c06880f70832295201ec46b08da03d41ea82f903c5004600a8a53036a06cc52d853300ce0fec0088a5709aa0a040fe89330bd200f433d8a5513ae245c48c8833026a286c34780bb06e504d600a8a53154e14cc01e8a5513ae019c48b8919106627442828807035606d40d98a59026a231444380930f7621c20afc38703ca162a008c01514a6019c008865d14b60fec0d987150a66295c26a828103fa24cc2f4867b06ca264401e8a5511aa212c4fa895f02ee188a0aeca5511aa267c3cf850f02be057201ec1b503660e3a008c69714b60fec52c851b002a294c0da81b3154e295c26a8933002214c42f48a55133e0f4c0bd85c104c21cb443184e7007a063621280a68317317c110414198be0a9209ac7cb02c104ce74585668243050452a40f98f521f0453440f794b20c5414c40db906616e206cc03b01cd03565028200813728144b1406780ce026c23f40b591ae1e742e7406794ae00545258a53046e02c42e68066813700545268a530136292c11b80b10b9a295c0f9808d001e188452a40a19332267c25c81fa813700545258a53046e02c42e6806714ad005e2e1824c802b293400a80170136295a00ac0150c7e293200ac015002e25ac52b8b2101b2292c52b804d149a1a843cb8017002a1c344908a23105a12ec0ce80b501aa265405080db07d2238c473818b0ed2024c3ae876102420e541a5855503ce24ac49289da81b712ec5118a4b009a20fc06788cd0c2624ec47c81d10fd221ac44a83e70126062a050ca4d01b2005400b882d033a1e5c52b80a114aa1a8455485a5136a24ec4ed40d994ae296c26a8a4b009a29343cb870d01b502ce52580b301f1005e00b8a4c815b145c6bf406794b6135452585e907ce07b427440178d761c6c00a88570f2e296400b818d045a2a1452b80d9015a295414f84b100a2292c0268a5904d20f1c04f88b90d420ce403b84bb00cd03661168133002a063452b8a5914aa09a41e3871b10ae1a8448580f7108a04d402080d913de27b4107874903ee1ec42b6834b036e1c0c49a881103b60b240074299801a296419b845e845b296c0c68a550752292a0c6c3571496295c3f98477046e152c52587f3046e11dc2e6822d002a295c52587f3009a08dc38d80ad031a067a0c2c1ef04020c343f18184847f12c42be422d8e361a844cf84151626127448c88f90db61d220c6ca4b07ce0dac541414180720bc414c406780ce0cea09ccde302722ae2033c067031a2532072ca5b09d20b7c231815103a624bc47b40db94b614cc2c240d98d42292c0598a5906220ee400b851b01422954134834502820cf41d08a5707c2013411f80e50ac6155c06d84cf074a12e419782ef01b204dc1c684830459036e46180da831b063411e85ca851b1b0c14643cd9cb610ba1dbc3b706d10a361d68e83051a159c1944047949a127c02383cc864f37e4193443f8d9a3a0221ac9070d8110be4838e72882737a46ff43f79bce1aa21ebcde71bfd0f2e26c86828017002c34143b580161a021d6ceb70cf90d4675b866686533adc19441b7918a06dc46342e980f21712095c3af025505d63518174839b113c52d415f82be2952090c1cd0241074642a81d085c711c422480990f1905062428a58823f1c4c22c40ad880602b207fc0ff023e0502071c3f90ea5038607180e0855727cc1d6429b8aba)) (q (ReplayFast.packedGroup 6 0x295c526801514a600340478269078e085c0ed809b00e61ae43f7885f08420efc27c89d5082a0544090866a8043008423f80211216293452b8023004e22cc52a4045921622cc5264027801e270c52c83c704d2011414f84b1006e009a022ca59121602dc0ee89ad07a100de17882cc804f29644858713142e1474500860280470084007890b13ca285a010c00f00aa00545298a5b14ae0a0426a87f70e2600844fa884b06ce1f5c1c9891703fa130c06f8a1b0cba20cc52a8991019e0664272402194ae16fc3898a5b09aa1fdc02a8a4d002a294c52c80230042077c06f80271386218442f87ef09f20f1c1e48a55100e00dc48c89cf040220cc2598059089500de02a8a590046009c4e187ef078e2954526899f0792217c430801514a6295c52d84d50fee008406f83810e2600dc1df88ed04d615440f7403794b60a040fe883d0175009e00a8a5314ae296c26a87f70046008406f8a5900ee362c1c18dc718be08842df859519760f2c0078713086e39a402a8e05149a33a401b8901122e246472a883300ca29546ba88070b72106c48a84310c4621446ed87ef054a0c1c27882d3072227dc22b869912a21afc01384e702ae07f451287d70d2a07bc33885ed0e7a24e2013cc5f054a23ac1c0838314b613543fb82810b7e009c62f822109e20b4c1c8880b149a07a44cf89011caa1c4c52d84371cd228943eb89ed015a2c343db897d0c823a0c1a882970652153430b8e5b129632940de8de2804f07f40ab82170096009a01bc01514a6295c52d84d50fee008c01080df14b20e0403b871305020d7402a8a4d006e1df439b8a5503fa1794403867b02ae188c428836511e61ae4183830b042e1094273804b004e222c068846b0536170413d848904b615a402b83d5008902b65268da10a3e288440c835501f205c2032ca5900ee1c4c52d801514a600341e382350fde1f5c1f28216808b1dbc36b40278f8e2a44013806501dd008e52b85bf14b613543fb8e6900aa381462f8a4d002a294c01189c310ae218442f8ddb09f201140568a5501ca1a5410040e594b6295c26a87f714b2005452980551c0a39a42df8c5f0046215c6ed885f149a218427c80ad14aa0e0c6e38d8b01e608842ca8cbb079633a46ba84310d1a115c34c89c3008a1c4c0728c5f0549039627882d30722202c58687b712fa03941c1800f14b610dc734801519d2289428e8e5512a21afc3208e8306a20a5c194854d0c2e396c4a58de31b9e2b7c6c98d7f0df2329465740e583fa19ec1b2869507a102b60798d8b14b20e0c6e384d5050210dc62f8221149a003c00a8ce9059e0ea4197868d194a2fb44708457041207e424b869905a632bc408829f07221be474582070f6e25f426286bf075a0a5c19485671d06190472a804d9202082a022ca5b09aa292c11b804c8047296c26a87f701e6362c52c83831b8e08842df859519760f2c21b8e69001e381400a8ce9008a29546ba880708621a3422b80ad1202245c48c8e55054a13c4169839110162c3434e89510d7e008c0238ddb0f6e25f43208e8306a20a5c194854d0c2e396c4a58de31b9e2b7c6c98d7f0df2329465740ad94b613543fb80f3044216fc2ca8cbb0796005467484310d1a115c1c1800f0e2610dc7348e05017e1cfc6ed8e550d32254435f82a509e20b4c1c8880b161a1edc4be86411d060d4414b83290a9a185c72d894b1bc6373c56f80ad1b25008e52d84d50fee00545298a4b01be02c4011404594b613543fb828107520cbc01b8a4b11c2245c48c8045092e20cc19f82de804708dc261802306c207ca06fca4b01620ce41584037806e003c3898a5b002a294c3be809b03fa055c04740bb942212ca054ce5b1d06185c1a8854d06520a5a02aca4d01522954310800f00aa295c4b5871314b613543fb828107b627d452680a914aa267c42588070fae07f42f2815701760dcc16f81db063a07c435e85ab06021e2a060ce8b051901560548a55149a295c02a86210b7d015652c801514a6295c24a8e8b077202a452a880701be0e0c6e38d7518be0884526800f19d232ec2ca83cb08620394485890114b639a472a843709aa1fdc0798d8b1282115c02a83ab037603046ed8699054a13c4169839110162c343db82fb051a19040668de31b9e2b7c6c98d7f0df23294657405594b613543fb828107b629641dc80df0062142c27481d31106012c17b826700e60152060ca1901810396054801514b2294c52b849514aa106452640bf943202fa054c01514a6003c073890b14b603944fa8a5707b6003414e828109aa1fdc389896b0152003c38984c3144a2a22054c0a901ee111c42587d681ef296c18f82710fae0f92072c0e712160ef452c80df14ae0f6c14e80e481d709e447040e7949a003c52b80e70e260d9a073c29d002a294c1ed83bd001e296406f8269060a125407286310a4e148c351880f0142133a072ca5b050213543fb80a908de05ca06fca59060a1fba060c0c10db21b6c44e81f481a3267c402850881831b644c040bf90ae279205bc00f002a294c52b812b00e608d43898864813701cc260406792021f9c4cd820a80c7215c485886e80b305d43158633030d013652c8a5b05020d743fb8a4b01620f9c2a5804d0b9a28d416f81cd03a6039417a85390a421b1a011c71314b600545298a4b0162152c2e681f3035e) (q (ReplayFast.packedGroup 6 0x2be263826107f20c2429982250ade24cc069808309fd01760a783e714aa02bc0cb8713120227cc095824b0b6e296c2638a3f04ea29741bb808d06fe0dec05d81b903ae01741888a2b0d7a251c02184a3094e06740e2821505fa1dba05dca5b098e0f9c058856f1062103449986bd010602ea0a7cce914aa201c52582bb029e02bc0cb871312020ad44f9812b006a06e434a8a4c825702bc095414f9aea00342ca8cbb001610c45f6829902160b841c883e31496295440383831bb6381472a8437056a371c2e88951029e0634734827d001a292c0a7828117da29546ba83f9046909f600b897d033e041c5318ca50bad08d60c68e691caa38141c185951976002c218829902160b841c883e31bb6201c15a8dc70ba225443898a4d05c60bbc5318107033e25f4320815d1296378c55c8d8b0fe1063638989b51216285c158848d10ca279411a873b10be27042f0414f9496295440382b50e2614cc1fd814f0c4229320a7c035149a02e640386950376106442c820113a219ec13e40358a360fec2998309050215bc41884c704c2053c51584ff036a0a8c0ce80b90bce00d40c642bb94b629543108a4c84c72fbc0858c7103d605d202ec91b081e28fc02e826282eb05d42e48aac810f296c1fc83e70502131c515808714b902ae15d82cb0f0d008605580211125090e1a4850f0485075609f813d02761eec0ea431194b6131c2c0430b8b5a1492183c8d5068d09f63dd87be825f296c093812f097e09da0d7c8c90231043e4fa85df04fa043a0b6ca5511aa200c3ea816c815b134c05688928007000c3e281ae85f30be4595430186be293217bc7a708750bd623985f500050bbe52d84c70f760bb41028a210f0e289451542ed94b60d242fa8a2508e61792175cddb07062aca172c8c9044d0b8e0858c71149a317c2d98b0f15590b7e11088b7194a175a166cc7118be2c3c52685b30b2a32ec53f8ca5159904b66028c03128604b4022417b90ae05ea165ca25152d0ad64258ad285631eec43e428390960a0a06bc3c700ee0e0422880d713c10a9641088171199093e23687d283db041c53182a50bad06b66c58d770fe22ae46f188f50cc206b40f6424d8a4e1a5c4da89c0846b1a9c356842c80af26d434b844113e626644dd83250e42259200ac3cd002a08d4361824f00ae0a5a0eccca503b2293a02bc329049a39fc02b843e83b306b40ec405780ae3952157c4f3076905060a084f28533154c279428f887a16a2146cddb0706295c1798208830f19d407c8186850b2c542c3840a84f708c404242798f6e09966f1897d12960992117c95112fa005a00ace67045e10dc00a42339216217c43088bf1261089e13984ea83ff1024190844283eb07fc51b8212802f190421a801683b3376c2de86610b2a07d200bc227046e005a051c0a303b104ce2688232818739a46e38207033e25f41c1894b156e296c0c58235018604ca119c23311e109ae4be812904cb19043f28e7f02671b0c099826484cf0e0c0ff42658456086414b425b8fca096a07fc0ff12c5096e73f822a83ab04740ea866d0ecd096673f824c84a3067c4be40e5936a039452d424f9d0a0d42099ce8502650936742854c84733a0c21942379d0604ca11ace5d1cd908be72d86d4845b3604280422b9d162b1a113ce8b075908667458596842f14ec1fb421384560fda107c45707ed082629d8698840708ac34c41ff84561a720fecacf0b19046608c850283f304646e841f795be37420cdc9f51091039e11e819b01cd07d61278a56813b027452b40eb85c6296a070c0eb043100be2b280e0803b007400c802e83e7109c5258bef023607fa05ac99d0169038611d80e083db160c5394009937200220f3c32f1289079652d8a5705020f9c26b846703ca1c0455d86bd00860b920f2ca5b0e02206a0f1c4390dc5077e17683c083bb1de4071402393ea1c4c011417b94321c4c0bd41d190a62b6a0e6c90110961cfa0deccbb0b2a1522042c0851495021e04380d281930f840648104835f02942c587a70dcd068e057852c80bb017452e419d856a06742e0419f9bb60e0c3db407380e6296a0cec09514190666380859e832f2404397418b9bb6156a0bdc17b13b9061e1c180cc82fb1d2c233417b962e27820bcc88d127105de10080be82eb07fc6624171893203420aeca5b1cd210dc35f807282b71c4c4f980af037104d652c85550269055e2f5876d127105466ed83830c3d04d632d85fa825727a4356852c825319d443440f98706202206ec7bb01b903de62f81ad049d0316512875e810b031404240eb94aa12c414f826505d60b2a073c04f0dd1039626b89d310b1037e26b828e8177098427f40b78e520e7a056c23d058d023e638808e813b0a041ba809d128a2382054c15915e5026e138836c811f293462f85b3089901ce72a843701510056741801480cb266420b405993321a5c4c54057886e253a02ac5f11271012e1d8817c808b03ac0e9402790ae290a011ca1910862782010c771114d005621a87da801f296403b838106850036007801513ea0034010891b0c61005652c800d0042246c526800f0e26285c4f1852703ae0054022800c802b29541e3845100e6101c198400d801e0034010891b0e260d9a006c02114b60fe448d8a4d001a106452a400d801e008448d871314b2296c1fe83ff07f2) (ReplayFast.packedGroup 6 0x33a400685951976002c218871317ba050402582e107220f8c52a8a1b17de295c4fa883b12362a24512828314b60a04515831108de049c0158a63020e083c4a88e6900820b946f1841312fa19040ae894b05ea2932056c197143639545ee8a4b17de012c0a081eb02360b840ba839114c60f8c52b8107041e254400b897d0f6e0f5c6f787ed1bc628bc31c8ab91b161fc2046c0ad149501560148007001a01546748a551aea362c2ca8cbb001610c452c884b14362fbc14c810b05c20e441f18aab14b610dc29983fb1cd2065c72a88071bb637147028ca50bae298c083820f12a2023463081bb08ce192417a82e504f1023652c884b155639a40cb8e551c0a37146ed8c710b2a32ec005843114362fbc14c810b05c20e441f18ca50bae298c083820f12a21afc525811b00820b946f1841312fa190411b8219052e08ac73f87e517ba0762041cdc5020e1fc402fcdc514b21edc1eb813902d1015652a800714b223544fa884b0e26201c5558a5b14ae20c42398a4d0bea267c3e1816b0619010665286488053001c52c883f1556001c0208029004a295a020ca5514b2017c47388e31416242448c891714aa201c52c883f13ea069446a8a4d03d2267c0dd83010f8626bc1a987e10cd2051c3cd81348053001c52c8029121100f652685ad0de21ed40414029949a28643898a5514b220fc4fa81a511aa201c48b89730f860c043f0830d023a16ac02a8656800f001c01e8a4d0f2e1a4c0148b050c2618440bb4029807a2954003808d1312215c50a86ab0052010438d852b160a1ce4504408d94b6001c52a803d0b62292c526808d0a6a0fec07e8029011903f64038a5703760b4426b83e701ef097407a408d94aa001c01e82470e3628643d6847d149a1e5c3b986130c2229344cf8184807b00f452a8621149900f6674808d0079036e26b80f48177099c55c80ba807b35d40068c7114aa001c403804b055e10c42798a5b032e10dc72a8e691c0a293462f85b3037610640f48697133e135c4d789b91236245c48c8a571b1600f45168bdd14962fbc15f81f302360b540fe84e305ba1fc41f180db14aa001c4038a4d0832245c48c8a2d149602c40dd8a571236135c52d84371cd203dc1688277046221e40e98043050d03de52a800d149a10644ec89d11aea31c4003880700960abc21885b309e6317c48b8919145a0afc0fe8bdd03e6138c1f18d8b1496046c5f782d50fe20b740dd89b903d226bc52b81971caa381465d8595055a04641338951015e07e407c826b1b8e017c4718769111a24e206dc0f705a2036c6e3805f07d2097429f80f481ef0b5465d896b055a371c08c8227028602ea07ac93701a5036e52d84371cd2041c0a18951002e25f44048ab90a7e24dc07940bb81f208ba057c11b17ba31c465280f6811b02340128a56811b001c52a87131432296c42b83f9011a02dc02e898114ae245c33d877d06590236674800d18e2001c02584f305c20e446ba8595149a16cc65d8c5f17ba163c5568a6305ba002c21883e3023e39547348e0514962fbc08d82ad04e604641338951015e292c52d856f07d606cc0da808d14ad02be4b58dc7044e03e44be864102ba04a46528290811b09841a040838616293202ec8e901b500ae0258c710c8605d2003c00714aa1884526400794ae017452a800714b604941408a4b149a201c29f8697133e06ec34a802b01ca166455f81cb152100ae403853f0d2e267c0dd869501ca00ac2cc405d94ae0094003402b8396221a003ca5714aa001c40389611499001e003870d0f5a29540158a4d006b1dd420c86110c260802015ca5b000e1c343d68a550056296c23b80af006a212c289402b805618fc526402b949604ac5268a250eea1844309820103de217c0bf400794aa02ec52a80070c422932003c00d1aea32ec2ca8ce9029e046c02e8e55086e39a4041800717de0a6408582e1072200ac04640bb94b6188452640ab84a2005a046cc71001610c41f183831bb638145268c5f05c616cc5318d8b05ba1fc41018951002e25f40cf81af17ba192a015c14f07ce01741408083000e29541848533114a08943138a5d06fe0dec0498a4d07f600bc29982810162201c0dd841909ae216423389d10e8e034c33d846b13420ce4015848e800f39a421b8e5519d229546ba800d000e1c4c29983fb01722932003c00718c2201c15a8dc70b2a32ec00584310706376c702804b02820b841c883e30ba2254400b897d033e32940f640078f761c4c403869503d21a5c4cf81bb083216644d789b91232239431283d10ed2107c3778006810701740a783e7016233a400680af033a053c05883e700ba02bc1fc871319d200343dd80ab010628941a4820514aa201c15a8dc7149a362c72a8e050706376c6ba8c710b2a32ec00584310d1a17444a885b31cd2317c11081910282163c1708aad0722298c08387f1033e03d2041c3f90502131c1ae829b07ce02c422e8a5d010e0c4413a808d01fa020c235872d012a043410d80bb0edd06765f7812b1caa38141c18d750b2a32ec00584310532042c170839107c6376c3898a251512371c2e889511cd20b8c5318107033e25f4320815d1296378c166822682570fe414084c706ba0a6c1f380b1010e0c4413a8115008611ac07d822901761f3a07acab912fa378c320894b02b902ee07a83c305f1)))) (q (q (ReplayFast.packedGroup 6 0x27d441d4057802a33a40068c71002e2fbc62f8b0f02160a6452685b303fa0e440038a5705e6292c0138ddb059e381452c8dc70706329414784550ba20cc42d98a5b024a32ec2ca8acd14fe08b4586819f12fa09b401bc0dd01de240472a4015949a005c5258a570162001c00a89f51096021c5554015800e295c674800d18e2005c5f78c5f161e042c14c8a4d0b6607f41c8802714960bcc08d8ddb059e381452c8dc70706329414784550ba200dc310890b00ae35dc72a810712a2067c4be8d8b0fe22ae41758015031629cc5ee8294810f0a7c34b8a4b07ce296c1fc82810e261f5c2c4821f062228ac33d846f011a141a01bc29f096209a401b8a5b010e0fe42638a250e26147406b84e910020fb40b9809903a501ce3208072802f009c6748007059e003452b80d5002e02aa095c97d01b9033e33d80e4802f212c50d8d7705e6376c7028c71149a317c2d98221116e04ac425839305e604bc48589171202296c7348e55086e362c34680171322197200bc84b0726362c419838318e2317c1108a4d0b6622dc27980b50d2e286c6bb8ddb1c0a033c0db88eb0b1e07f41c8880b0412254400b897d033e13843f885950e2619743dd883914c62a240f78439155a16d465d87590dd104be42589f5107504ae6e2812f1236242c4808a5b1cd239541408d8b0d1a163c095412f909627d441d412b886e13cc2d989f503fa0e444058b0d041e254400b897d0f6e1c4c3eb8100815700340138ca514b2371c06a8ce9059e293462f812b1216240452d8e691caa10dc63884ad044216cc45b84bd07220e0c6ed8e051b1627dc2c785d1051e254410380aa825733a40068c71000e009c65284ad18be088452685b3116e12f41c88a590706371c06a8a5705e6376c1678e050832362c4fb8d7710161744586819f12fa09b412680ef81c22034407871f14b639a421b8281002e39544f9805912ca28fc50880e481c31a5c4ed820b136a395406eca5b1cd210dc00b40d5800e295c006829f01aa0aa4425862311a2235c1c98a4d0d2e038442589f510750356526800714b209a41e384b114ae003434b80d501de201c406897f0e3e037400384b102aa0f1c14f8a7d004a058c51e805702562a1409740dd80ee0372077c00d14ae001c2588a59078e09a406a829f01de003452b8025049903be0c687130f76296c1fc828100ee24644bc820107a2222c33883e900f2121c22883f30fae287a070c90b122e25e452d8833019e063c38987bb11d6121c41c81e280ef126438983c70372178c0ad845100ee0e8a06ac7050d2a0b0a013c02714b2008a02eca5b07f2131c49b80f511ba0fa41cc8af901c1009e006805d10ae1c4c414802701aa2fbc0118dc702f639542ca8cbb00c6296c21b800714ae0bcc7348ce9059e38146388a4d18be16cc11088b709e60b4c1c881391236148c0038269078e12c411f83a312e604d4155809f08de292c3328339016203ba09cc2e314c611541668d8b045a2b0c0a740d58e2603543dd84050e7a27aa05dc80711d2222c40388570c460354181405d80c6296c21b800714ae0bcc7348ce9059e38140068c71149a317c2d986970272019c72a814902361c4c6c5868d02ba293434b80671caa31c462f82210b6622dc27980631cd2215c70280bf122e246406a805d0bde35dc6e3858f03fa0e444058b0d0176051c3f8415d97de008c6e3815d029e046c2d98bdd05aa2b0c652829482bb088445b84f3161e07f41c88ae117ba0b520a7cb0d01750526526869700ce39546388c5f044216cc45b84f300c639a442b8e0514962fb458781fd07221c4c6c589f7017e245c48c80d500ba17bc6bb8dc710162c3405d87f1028f3294147413994ae018c0124135922e24644bf804681df01dc36b80ef0f3e0fc2097c45100ee22e2095c44107a22b8a08ec7ad0e1a266408e8748825313a435840cb8542032a093c3af05ae1b82051ca4b012208c429a81ab0a2a0a0413d83e70e4a111413f825d0d6205640514011879e12dc2ac8010823b184c308895280e304842fc4029949608c45268697000e201c4cf8a5705a200a408a88dd00e20fa437a82a506c5046628d88b9026e102a002ca5b0502300c097812702460e240024117933e0c04081411389ae296c14085330a6e1c9442c8743039609fa086ccbb1559040e1838a5882031a5c6f78df105ea22d445784670f8a1fec25240fd822a01c206dca5b005e0f9c058827b109e073c23a86b0815b1a5c6f78df105ea22d445784670f8a1fec17b86e50dce013c3de845b022e057a038c03905e22b7202aca4b17de046c325404197de2fb40818101047608a40ef400b949a197c50e40078016001c52c8a5500aa002c020807114ad01564038a0b0c26184426f8a4c8083002c0038a591096295446a804113fa1042020ca4d0016295c003840314b2212c52a835714b6131c3d6871b0eea184430989f505020bb40f7899f02d9002e0038a591096002c52a80410016295452b80250c422932020caf915ae286c1f48a4b109e04540898041100e1e54526404194b614fc2748a4d0057201c20c81bb1236119a014c697133e05243ca80db130d002e0148ddb19d2001c6e28a591aea2954702800d18e232ec2ca800b086201544fa884b0e260a0c52d8e69086e02b40038a5900aa212c3428e551c0a37140148ddb1aea) (q (ReplayFast.packedGroup 6 0x2f740a08021000a295c02283e7002a009c2848917003a00a452687850066261c0eb811280430b4c1c885951976001452b804507ce005452d802f050214cc6ed804b120210dc00380111caa27644e8891b0162046c1798e69059e38145268c5f0b661a5c05a80ad0b1e261c5568d8b13ee26bc4dc846701ca298c239867b15c217d410489510042212c31187bb11a2153a010cbef00420ab46e28ac3040e2ae402f8264808b001c1678ce9004e003428489171232011c0148595000a046c00e8bdd1976098c5318c7102820b4c1c8845517de164452d8901086e395400a89d913a2246c4fa8a5705e639a47028a4d18be16cc34b82ad130e08b46c584d7158613840fa89510d7e00846e28ab9101225f4320823704320a5c1158e7f0fca252c33a8a730bd2045c23985f48043001c0028a570162005426b8a5b0a660a041f380e50bd224cc33d846f0042079c0e9402994ae0b4400380270a12246c00a8a5b0a6a24dc1978011003a212c00280b1149a00a434b898709ae03d401c88dd0bb60b141f783d905ae086c127401d800e295c17980271cd2296c67482cf1c0a00346388a591b8e011465d8595003a201c6bb8d8b0d1a01846c58d770b2a32ec638811f1caa10dc5268c5f0b66088445b84f305a6163c1c88aad1016298c58687f104ce2ae44a880f904d629cc53f8ca5011d01866ed8383149a317c2e885b3044222dc2798ca505a6175c047839114c629fc405836914e6089c0cf867512fa09b4061401d800e005452b8a5b14b2001405880270a12246c28d8a4d0d2e261c26b806114b2146c48c89171236011c4998a5904d20f9c2f48309014e0d1407e835b00390186452853305020f9c184893300c216844a2404594b2001c00a800514ae296c0d8826907f614d449b851b024a011440388110592029a022c01514b60fec29a8a57126e293434b8005134a02c401380070a12261c48b891909ae011c168802901a6237409382c8800b29345258099000a203c40680338cba07ba002c00714ae0bcc167800d004e292c03780991096362c3468bdd0d2e013472a8a1b1aee296c14080150a66376c2d9843707f62fb414c810b1cd233a47028045001a009c525806f0132212c6c58bdd0d2e013472a80070bb2286c6bb8a5714b60a0400a85331bb616cc21b83fb002231c45f6829902160bcc7348ce9059e381449b8133000a190c0fe839107c600cc6e2880b161a083c4a886bf02021edc4be8641046e086414b822b1cfe1f944a58de315721fc4652828e808b32ec169859502020e44405820912a21afc0228dc5161a1edc4be8641046e086414b822b1cfe1f944a58de315721fc45318ca50bad01166c58e551aee296c299843707f62fb41798e6918e2146c0758c5f05c6298c3f884e1033e25f4320823704320a5c1158e7f0fca0bac0fb8a73055a250c197812c8067296c1fd8533126e146c134830914fa00cc1978071008a12e403f82c88133296c00a85330d2e0fec52b8027000e29641e3851b04d20c2404c8811100e028416480a701d624cc48087fc813301bc0038a59078e005418487ef194a0e0c28d8dc714ae07fc52d85331bb6003434b843707f60bcc0138e6919d20b3c702804d1caa03ac4a085d112a202ac04c80b90376027c27340b994b209a428d8a5b07f614cc07580a700720f1c184834506fe0dec34b801102660264015846b0246123a055cd8b18e22fb414c810b097a0e442d98a4b1976165438985d714c602e41038d77033e1fc462f8ab9161e151c135409f89ae1d0a04cca5904d2146c52d83fb0a6603ac0538309067a0f1c164805d00ff0904065406f949601bc502807f101a1c7c2f7896280ff292c0378a0511d2222c4b1406f823e001c52b86971496009c05d8a0511d2296c00a8a59078e146c134805d0b32204416480a714b60fec29980ea80bb2964134851b078e0fec25c8121013e029a013c0271096296c52b84c7000e0a7c00a840d0ade12c407181830302015c0ee82a309ce01bc52b8a5b002a15bc003829f00ae0774071818109ce0a8c0c18437004e27d40068c7118be088452685b3116e13cc1798e6919d20b3c702858f0b2207f41c88099023602ac48089d113b225fc09a8e5517ba2fbc16a845500fe212c52d853505a2017203fccbb04861654156822d01aa146c19b807f074503566e28117161a35dc0a1822712a2202435f897d0c82362c539867512961f9412c8e7f04720a5c1958ca5048902ae013890880df1454418893304a60c4c0378a4b08560cbc50d857e8133001c52d801514ae009c2b7829f00ae07740ed80fe80af0c8412f870e804f001c52d801514ae005e52c83150ade077418b833c802b293400a8057002e242c4da88bb13b5005e5268057016a212c4fa801519d20034638801717de317c587810b053216cc0fe8391000e295c1798a4b0236009c6ed82cf1c0a296c14080991236240472a80ab1b8a1c4c54487d71426362c4fb80d71aee00ac5ee82f505aa174410380d481af165452d86970b66202c586820f12a203744be87b707ae0bd40528de308ce1f1455c86e70fe21d540868a6281ab25443db812a81573814167810b05e629346388c5f161e0a642d981fd072202644808e5514b6046c0928cbb0b2a0b8c53184551b162b84146895101ba25f40cf84e115862f7415640999096) (ReplayFast.packedGroup 6 0x18440f7880d04021aec5258a5b0e36295c173802902ee07c40928a58800b007400289b5121600540038a4d0d2e18842208929005a204440783d115562964013813708060a12016ca57003a00144da80071216293434b89290c4200544ed829f0806009c4258aaa804f29641e382690a360c240fd401d949a00144da890b00ca203c0d14005800e00741e38a59109637141e483cf000a02c408d8a57004e39a452d801519d20b3c702800d18e2293462f85b3016a088445b84f3005a376c2998281005e0f9c01c84b91332267c0248e551aee32ec16983fb086e1654056839107c617444a886bf007e2fbc311804b0cba12644c8403f949a16cc62f8e0518e20b8c53181070f6e25f4320823704320a5c1158e7f0fca252c6f1822717ba0ab201cc00514ae00b41f3801514b600bc14085331bb600346388c5f044229342d988b709e6001c00e83c714b202d434b884b1b8a0f3c05882f3004e39a467482cf1c0a362c346803f1caa0fec21b81ff0086005452d83fb149a1a5c0138a57005a14cc003801d078e29640518039101e2034019404399760b4c2ca80ad072217444a886bf0086201c407880d1aee00cc4058bef161a0b8c3db8a6312fa1fc43208ab9046e378c10c894b04b60a5a021c3e714b60a041e38a59078a0f3c05885d9130e135c233835d08de11ac23a87cf10e622144498043029900fe5268697004e001452b802d14b60a0400a8515000e00741e38a5913ea240402689b31022203438f803f0bba25ba016ca4d000e00741e38a59016a212c1e48047132a0114003801d078e296452b8a4d008e267c25c8015000a00b44b88908808b1c4c0048a19121225c446688e30ed205e2016ca5b07f614d449b83c714b2212c53d85d907320b4412e81d301ea0114016404794b6047c21b8e5519d200346388c5f044229342d988b709e6001c00e83c714b2163c0fe839114ae0bcc16783c91b161a342c8884b1b8a001408d80271cd238145ee8047000e00741e38a4d0d2e296452d801507f6295c1e78005004e14d401c8811101e203402b803312c6076c06d4047997616544848aad122e24645318af715c20da45f78143055a254456186bf157220244be8641046e086414b822b1cfe1f944a5867514e60a0440382bd03760ae406f4039878e296442585d9130e0e6416884d701ed00760028a57008e0f9c00a8a5b005e0a0429985151bb6007425c80b1000e0bcc0138e6919d20b3c702800d18e2293462f85b3133226744cf8021044222dc72a8d7709e600441fd8437009232ec1698595015a0e441f180391022203c4068d8b0066202c5f7820905c6254453186bf0fe213843db897d0c8208dc10c8297045639fc3f2894b1bc62ae46e2830906ea046201cc01d149a267c6bb8007059e33a40068c7118be08842d988b709e6005452b80050972011c4cc804905a60e441f183e714b614cc1fd80b1133a0a040108011005e02b42ca8cbb086e39544ca8ddb02360bcc0138e691c0a01645ee858f155a298c16e820912a21afc0258bef055a09cc270803880b335dc1678c7118be088452685b3116e13cc169839107c61c4c2ca8cbb14b610dc1fd89f507ce0a042998ddb05e639a470289db10260dc44dc80e51b1624cc503867b101608244a886bf00b2212c34b86230f7623443b4843907ea18b4374405997de0b8c53187f109c21edc4be8641046e086414b822b1cfe1f944a58de3157237141348121132d012e4b68919122e1a5c3dd865d006621042da86b70dc501260ff8a5b07f60f9c29980b1035608c449b8a6f012213bc42681110bf224fc035807b0092056453c4047803a295c52d8015000e2934010804712e22422023c01d149a267c6bb8007059e33a40068c7118be08842d988b709e6005452d8a57000a00842c781fd07220f8c2c88999086e395425c811b05e6009c7348e05008e00745268007002a296c52b802111d228144458962808f2fbc0258a5b07f614d449b82d1065e00a40228051008d012e65d8595155a298c5ee82dd055a09cc27081f512a21afc01c4047915a0b12022c2d10462296c1fd80b105b60b64045825d02520eba014c2d114b614d41fd80b101ea0f9c46e40219332267c02e401d800a295c02283e7002a296c01782810a6614546ed80290b2a32ec00382f3059e00846c5868d101e203438f88071aee204400e89f50162009c7348ce91c0a00346388a4d18be16cc05a803303de088445b8bef0bba13cc1718977163a298c40587f109c207d401f8e5500220fec21b8951015a1afc3db897d0c8208dc10c8297045639fc3f2894b1bc62ae46e2851b04d20c2407582c914a100fe34b8a5b0a6602c44808059007e1ff4276872503ca216424580810625011601485951976001c52b82f3059e00846c5868d101e203438f88071aee0074002811b004e39a452d8ce91c0a00342c8886712c639542f7843717de2f7414c826312ee2c74531880b0fe213840fa89510d7e00e621b8e551b1635dc1798c71149a317c2d982ad14e607e4404897d0c8208dc10c8297045639fc3f2894b194a1a92014c01514b614d4010880f100e204400e8a57000e293434b83fb00ae24dc014880f101a00ca014c2d100520cbc31d8881058a080401c81db09d21ac40e7402994b614d41fd89370b3a03d2010cce9001a31c400e80270a12))) (q (ReplayFast.packedGroup 6 0x2c00186ed005a16ac01d86690d2e1f34123866d0ed6078400080bd002e286442b896b149628cc4b38a59012e1d041dc80f100b61f2c008806302ee060c2f8801d1271009e3898a5700060034526869700161f34123866d0dda000405e85c7047a039c137892714b6135c01383db0502095c1598035056e0d241768093144a00e61ff809a806b07240e380e4804f1c4c336876b002e21ec300400b94aa0034001866d03c2293434b8001017a1c4c52b829d001612e4028819515520f6c2cd836712da012c0464025847a292c1ee80fb060a041408a80c514a1002e52a8001053a0ef452681e10d2e02f4005825500761e7c29782c4803b267c34b8807083206ec24e891b0402135c38f8277080a1f42001c00314ae2934009c013000202f4063847f14b1004e3108a548007295c0008a5b0006004c18d8533003a2964526899f060227d442581030071007600081610f320faa009c713001a2934001899f0602165452d8a5718e2317c110819109e616cc0098cbb05a6009c4b589bf02d22a241b3884b0726376c72a8a251426246c48b802119d209241c880251b8a00cc5258bef161e0b8c01a8a4d0006009c3898367122e00cc52b801312d6212c1c98a89144a284c48d802511aa27d4403899f00021a5c05e80870fea007201ac11b14c600ac22a8d8b08e2174457083b714421edc17d801f019a378c55c8ac317ba0ab2019c69500650096403899f14b60a0400083db0d2e02f41dc849502c2031c18289a3037600ac120837d066a0ccc4d78471004a292c04e833901b201f2013c00d149a317c110819109e6004c1698cbb0006201c389899f0b2a295c52d828100020f6c1578697017a29646e3849502c2031c18283830832065c24e81bb048235d46c5891b1232395401089af13721a24674839107c6009c526800d0006295c0008a59092a362c05e80c71aea31c462f8221032213cc00982d308322464389899f0d2e12740108ce90722202c157868907c6065c72a83831b8e32ec2ca85b31432055c1028b0d0286163c5568a630fe22ae407c82fb003e001430e8a7f194a2b32013cddb0ba200945f782e314c6041c3f8819f05f6007c0a882cd09d500960f488070e261eec34a883307a207bc2a185ed0ed2014c3b040138006296c52b8a4d0002004c013803514b2292c53780250079000e2ca8a5714b60a040068c71149a317c110819109e61a5c2d98001017a29546bb83bd15520a7406383b3163629646e2884b016a1c4c18c831d12d626fc4fa883b07261f5c4f08ddb1caa246c48b8a1303ba0084674803d19760b4c1c883e3007e2654025816f14962fbc001811b05c6174453181070f6e0bec00f80cd1bc6089c5ee82ac807f35dc52a83b3001a293452b8001155202f40638a5910960e4c38989f51076245c0108ce918be08840c884f3077a0a7458d8a5b063a0c644df81dd007a0b4c1c883e319762784509891b1caa25ac6ed87d7016a371417985950d2e362c4058b0d041e00fc52b800114aa2aa405e80c714b225ac6ed8d7707660034526884b07261c4c4fa883b122e00846748c7118be08840c884f3077a0a7458d8a5b063a0c644df81dd007a0b4c1c883e31b8a0bcc6c5880b161a083c65d816713c2284c48d8e5510721f5c05a8595050216cc32e803302022644304884103ae1edc26b89af01ca00ec1388bdd05f61d1c1ae80d30c9e02540348081003e329410e820d05be16a402081ac807f2fbc1718a6301061fc417d8ab9003e378c0668def1be205a417a80a5115e22d4233875102961f8201ec84b13ea20ec48b891b0e26278452d87d7072625ac00083db001a1a5c3aa8759126e00f4025816f14960b1c074403d94b60a0400083db0d2e00f432e8033132218240eb84d70dd609c201eca4b021203a43a184d7058d00e641a8a2f123e0c3201aca5913ea29344cf884b0d2a23541c9810f061a00940d084190bba0802009c01302c1009e52b800100260584013402f926e054c48d87fc805b29344cf8292805324dc52a829d02ce03d40ca84d715d20142013ca4d14b227d408b401f9cd2296c72a8437003d00863d688f90e91007e32080c0803b295401e86ca802f286438985f303a9005652c89f50e261db45178165104e24e2003c3bd054e001a008c30f0445001e2b981310e45001652c8dc71572061a000c00500020d5c52640019cd2296c002871b000e0b3c702800d18e2293462f85b30d761e5c11088b714962fbc27980b1161e07f42ca87ad0bee2f74309861103e608040f784e30002203400a8cbb00aa193422a802707f6005c4fa80b512c628fc6ed843706f2004452b82f305ce145414083e7005e24cc056801d023a00d46c58e551aee2b843f8820909c225443db86bf12fa190411b8239052e08ac73f87e51296378c55c8dc5078e09a428d8309003e01c200bca4d000a1e5c2fb86130c2207bc40682010d26001c52b8021002e2612013c007059e00346388c5f044229342d988b709e6001435d8bef161e07f45ee81f309c6165400a8cbb00aa193422a87970bee184c30881ef101a217c1008a4b0236296c38d8e0502ee056c0f889df1bb6395452c8dc70a460e0c2e88379078e09a435c8ca512a20aac03c85830cca186c2c9822d0eda081458687b712fa038403b8a56803b15bc0ee4015949a00143cb85f70c26) (q (ReplayFast.packedGroup 6 0xc2b88573000a242c50b823313c9001652680090002000c2b98571000e004c48d800b000600042b885730012001c002899f0602295c1ed8a5b0502004400080030ae600240068a4b000e1c4c4fa800514ae0f6c52d8281100e06ec26b800e80231c4c4fa899f0d2e296c46a83a70756212c1dd8a89002a1f5c26b882700360042009c1d102e100464a385e4801f296c1d5884b00621f5c0cc400d8006001c0008009133e15cc34b849d0065002e00380050002000c2b885730012295c52d82810a7e002c48d800f0002000c2b885730012295c52d8281000e14fc0058919123600344fa8005133e0c041ed856b0abe02f400c844701120e6c4e1836f00ea01ac16083850bfe177407688050c12086c2368466801f003c00080030ae6002434b899f093a001c019400f936202cc054400b8d2e002c2d180cf072d00364cf8a5b0e22201c0dd850909ae246c0094007800a376c0068c5f0442064415784f30012000400185730d2e15c44cf849d1b1616cc52b8a591b8e0ee418283830fde201c03681bb0a12395426b891b1232004c65d82d30e26001c000800314ae15cc0048a59133e0ee41ed8305100e142448d87ef0376135c0098697093a296c1408010800f2fbc00782e305fe007c4fb82070ba2067c17d80dd02a2001c0108ce9059900463898919123626e44d784d707561a5441981e9006208041e8854309d217b43b48467144a24e2002c001000615c4002896a800f2b0c1138a87157100160068003000215c42b9800918be08840c882af09e61a5c4cf849d1b1616cc52b8a591b8e0ee418287ef100e06ec28484d7123624640098cbb0e26001c169800f17de0bfc17189f7003e081c0108ce917ba371c52c8383028600346388001000615c42b9800914ae0ee418288070fde06ec26b899f0a12246c00980071496046c5f78a190e26055c31c8cbb1b1616cc1568ac3157203e40088005194a06f2009c3db14b60a0429f8a7d0e8627c407a400b83a20342003c857100e02dc38980bf0b5e245c00340099aee0004001857114aa0b3c0068c7118be088452685b3116e13cc00b82d30b2a32ec00e8bef05c62c741f18a4b0012002c52b8713002628940e6816707b6296c14082f31bb615ac2af8573017a02d41d3884b06ce20d41c9891b122e02b40108ce914c60b741048d8b0fe213843db8011019a378c55c8dc50b3e0ccc075401f8b2a0034638864d17ba015200ec00d149a00240058a570002000c2b88713002628940b38a5b0ae61c4c34b83a7109619741b384470726264448d804b09d22a2a00bc0090016295c0008713002629340b383db14b60a0434b853f0eb21d5400b8a5b001614fc0018a4d001200042b8871314ae1a5c2b983a7109619741b384470726264448d8028802f292c16880e9112209ec27482c7063a05f2009c001000615c4544400b8012000400185710045002652b800d18e200245f782990216292c08d8dc714b200040018571059e35dc52d8573149a317c2d98b0f03fa004c52a800114ae0a741de80030ae2296413482c910ae002c3898a1913ca1d1448d857b0aea0d6407540139bb604941c1859519760b8c58e8ca507c62b342e8864d020e067c0088151044e2f742c1400f8b2a00346388bef0532042c62f8b0f149a16cc0fe8b1d17ba07ca005c001000615c452686970ae6019a004ca4d00121aec67440098012295c52c83831bb6371c6bb8001000615c452a82cf001a293462f8221032213cc65284bd07220f8c2e8830504d20ef4007869714b615cc14e82c909d205cc0ca800b197616542eb8a63020e067c0088151044e023c53f4011898a00da005ca5b050229f429f8937005e136c3a540098002000c2b88a5914aa09a452d8a570e2628642f987e710ae259c4f287450002000c48c891712361c4c52a829d077a0b2452c83a71066066c3dc8a4505d213a43ee8173089205142cd4007801227bc38987bb106627ac2a187690e7a26bc4c984050c11000e003800b14ae293400185f5004e188427b8a5b08e620c4015400794ae2934005800d00061bb401685ab0bea19b409f813b0d2e000438980270022004c52d8017003a00d401d80351caa000c214800d0016091c6748c5f18e229345ee858f044206442d980010d2e1bb43368a57004e00440098a5b002e32ec5568a6309e607f41c8801d1496046c5f782ad045a015415782ff08aa17d423983db1bb61c4c01687cd0ed6078405e823d0422224c0798007000607840068001149a1a5c52b801100261bb4336802714b6005c00e83db017a08f444980f30f7a00d472a84290016091c6748c5f18e22f742c78221032216cc65d8aad14c613cc0fe83911496046c5f782ad045a0abc17f84551cd2376c09d813d090219a43cd879d135e362c56184e1042602bc0fb8de308260bec35f803914b237142c58661019a0c9c03940078312013c064802508b624e46e28339144a2c341c582170f6e0bec00f80071045007e6ba82e51bc6033400f84a1062100ee3ff892703260a244d78a070b760a2c52d847312d100e60a88495003d00d652680030dda002c01685ab1202056a00eca5b050217d423983db0e2619b437687bb094a1ffc0c982b709ae27fc51280930bca0acc01c401785020f6c55181a90382070c0df81a71112039425280848023009c3898a57149a) (ReplayFast.packedGroup 0 0x5248a4f00021fcc52640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408080008004000008080001000000000000020008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408080008004000008080001000000000000020008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408080008004000008080001000000000000020008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 101, 156, 175, 183, 206, 219, 235, 243, 250] 0x408080008004000008080001000000000000020008000000010100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
