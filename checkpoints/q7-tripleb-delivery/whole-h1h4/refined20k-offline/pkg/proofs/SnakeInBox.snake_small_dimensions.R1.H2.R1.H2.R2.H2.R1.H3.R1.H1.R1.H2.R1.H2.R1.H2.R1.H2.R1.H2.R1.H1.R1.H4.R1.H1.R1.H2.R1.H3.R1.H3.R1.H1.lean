import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c668cb)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x117e2826c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14d69328a)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xced96242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x136e6627e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1025fd3f8)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1706d929e)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbfd782ee)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf55e3258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x15eeb6294)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xdcdb224a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x141e7c284)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10d613424)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x15787e)) (leaf 0xf61ac2d84b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 49 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb6d66234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xeddd4254)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1566a5290)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd5da4346)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1328b4)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1538f6)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xc758723e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12fe5827a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfcdf225c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15226444809) (leaf 0x165ec4586)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12789e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x144858)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13583a)) (leaf 0x1de3446788f)) (.fork (leaf 0x1722644b889) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 1 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xb2d5e2ba)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11be3026e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe9dcc252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14785e)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x140850)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1318b2)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x11318f) (leaf 0x176ee65ca)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xc357f2fc)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12e82c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x20220430841) (leaf 0x1626bd578)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdf5b736c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144e82286)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x110619268)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b9)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(bitC h 6 1 3 (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xbbd702de)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13a844)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf15db256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x10a177) (leaf 0x15aeae292)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xd9dac248)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13e675282)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x10ae0e264)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1558fa)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xcad8e240)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x133e6027c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xff5f73ec)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x14e8ec)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe45c124e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x108a0f) (leaf 0x149e8c288)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x114e22442)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb0d5a2b2)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1378be)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe7dc838e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f69728c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd0d9a244)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x137e6827e)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1035ff3fc)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1736df2a0)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11e80c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129e4c276)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf7de825a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x104a07) (leaf 0x1616bb296)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12681c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x142e7e284)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10e615428)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x18ff1862e)) (leaf 0xf61cc2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 50 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xb8d6a236)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121e3c272)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12b826)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x149862)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd7da8248)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1418d2)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x109e0c264)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16625449883) (leaf 0x1548f8)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x120810)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13e84c)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x168eca592)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe35bf24e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x148e8a288)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x113e2043e)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1b22644a889) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 11 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0xb4d62234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11de34270)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12a824)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x153ea028e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd45a1246)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13a66d4d8)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x106605262)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1528f4)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x11f80e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12de54278)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x164ec2582)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xe05b9370)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x145e84286)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x10d197) (leaf 0x63e)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(bitC h 10 1 0 (by decide)),(finish h)⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbdd742e6)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x125643484)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12c8a8)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4294)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xdbdb024a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1428d4)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10c611266)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x15687c)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x121892)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x134e6227c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x130830)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14f86e)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe5dc4250)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x14c69128a)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1368bc)) (leaf 0x1a233c668c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b8d3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x118e2a26c)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14685c)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x122814)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13766727e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x102dfe3fa)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1508f0)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xc0d7a2f2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x128e4a276)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12d82a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x14b866)) (leaf 0x2023fc7d8bf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xdd5b324a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10de14426)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x18bf102ae)) (leaf 0xba16c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb7d68236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1398c2)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xee5d53a8)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x124818)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10960b264)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x17e6f52a6)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xc7d8830e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130e5a27a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12f82e)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1686c929a)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x148689288)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x11361f26a)) (leaf 0x1de37c678cb)) (.fork (leaf 0x1422644a889) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x11a804)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x138840)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xeadce252)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x152e9e28e)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x139e6c280)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x105e04262)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1776e75cc)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xc4581300)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xfadee25c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14c8e8)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x145683286)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x110e1a268)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x2bd)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(start h 6 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xbcd722e2)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x124e42274)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf25dd256)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14a8e4)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12589a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13f677282)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x133836)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1857032aa)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xcbd9031e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13466127c)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xffdf83ee)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x16c6d129c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x128820)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1458da)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x115623444)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x17627c4e89b) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 7 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1298a2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15069928c)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd1d9c244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13866927e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x103e003fe)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1518f2)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc2d7e23c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13c848)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf8dea25a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x161ebc576)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdedb624c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x143856)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x1348b8)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x2b5)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 50 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xb9d6c236)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122e3e272)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf05d9256)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x159eac292)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd8daa248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13de74282)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10a60d264)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x181efc2a8)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xc9d8c240)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x13365f27c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xfedf63ea)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1696cb594)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x14968b288)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x114621440)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1b22844c889) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 48 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb5d64234)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xecdd2254)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x148860)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd55a3246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x107607262)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x17aeee2a4)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xc658523e)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xfbdf03de)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1656c3584)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xe0dba372)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x146685286)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x111e1c268)) (leaf 0x1de37c688cf)) (.fork (leaf 0x13225c4a889) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11d88a)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x126645274)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf45e1258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x15e6b5294)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xdc5b124a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14167b284)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ce12422)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac)) (leaf 0xbe16c2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xcdd94242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13f84e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x16f6d729e)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11762726c)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1b62744d893) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 49 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8d3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11862926c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe75c7250)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d693524)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xcf597242)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x102dfe260)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x150870)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xc05792f0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf5de4258)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x15eeb656a)) (leaf 0x2023fc7d8ef)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xdcdb2362)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x141e7c4f6)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10de14266)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x1578fe)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 49 7 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11b806)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x139842)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xee5d5254)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x156ea6290)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd65a5348)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13be70280)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x108e0a264)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x17def42a6)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xc758730c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13065927a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14d8ea)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe25bd24e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1448d8)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1358ba)) (leaf 0x1a233c4784f)) (.fork (leaf 0x1b22644b889) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 10 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb355f2bc)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11c63126e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xea5cd252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1478de)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1408d0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x105603262)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1776e72a2)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xc3d802fe)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c651278)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12e8ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14c868)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdfdb824c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x144e82502)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x110619430)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x2bb)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(start h 5 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xbc5712e0)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a8c4)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xf1ddc256)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x15b6af292)) (leaf 0x3f43f87e0fb1e43a86d07a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12581a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13ee76282)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10ae0e41a)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x184f022aa)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xcb58f240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x10c15f) (leaf 0x133e604be)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xffdf825e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x16bed029c)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe45c1380)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x149e8c516)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11562326a)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13e2744d893) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 7 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 40 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb155b2b4)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14fe9828c)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd159b244)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x137e684ce)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x103e00260)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x173ee02a0)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11e88c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf85e925a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc296)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12689c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x142e7e4fa)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x134838)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x2b3)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(start h 1 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xb956b236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12263d272)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12b8a6)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1498e2)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xd85a9248)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13d673282)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x109e0c416)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1816fb2a8)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x120890)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x132e5e27c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xfedf625e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1696cb29a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe35bf37c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148e8a512)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x11462126a)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1722844c889) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0xb5563234)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e635270)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12a8a4)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1546a128e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd4da2246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x13ae6e280)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x106e06262)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x14224446889) (leaf 0x17a6ed2a4)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11f88e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13d84a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1656c3298)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xe0dba24c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x145e84506)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x114197) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11d80a)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x125e44274)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf3de0258)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x15deb4566)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x140e7a284)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ce12266)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xcd593242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x134e624c2)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1308b0)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14f8ee)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe65c5250)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x14c691520)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x116e2626c)) (leaf 0x1c2344678cd)) (.fork (leaf 0x1762744d893) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 49 5 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728e3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb615429843) (leaf 0x13783e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1468dc)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x122894)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x172ede2a0)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12964b276)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf75e725a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x160eba296)) (leaf 0x2023fc7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdd5b3364)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14267d4f8)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10e615266)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x18c7112ae)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 50 4 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12163b272)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xeedd63aa)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x124898)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x141852)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10960b414)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x154878)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xc8589310)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13165b27a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12f8ae)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x168eca29a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x148689510)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x113e2026a)) (leaf 0x1de33c6588f)) (.fork (leaf 0x1722644a889) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 6 7 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb4561234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1388c0)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xeb5cf252)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x15369f28e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x123896)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13a66d280)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x105e04406)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x152874)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xc4d82302)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12d653278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x164ec2298)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe05b924c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x145683504)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110e1a432)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x2bf)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(start h 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xbd5732e4)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12c828)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x15d6b3294)) (leaf 0x10f1fb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x142854)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1338b6)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x185703604)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x121812)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1346614c0)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1005f93f0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x16ced229c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1288a0)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14be9028a)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13683c)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x17a2ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 49 4 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb255d2b8)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b62f26e)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xe95cb252)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x150e9a28c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1386694d0)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x131832)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x11018f) (leaf 0x176ee62a2)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13c8c8)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf95eb25a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1626bd296)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdf5b724c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144681286)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b7)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 45 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 42 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xba56d236)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12363f272)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf0dda256)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x108177) (leaf 0x15a6ad292)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xd95ab248)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13de744e6)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10a60d418)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x15587a)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xca58d240)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x10615f) (leaf 0x13365f4bc)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xff5f725e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14e86c)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe3dc037e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14968b514)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1b22e44c889) (leaf 0x1f636c5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb6565234)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xed5d3254)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1488e0)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd5da4246)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b66f280)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x132834)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x153876)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xc6d8623e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfc5f13e0)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19224444809) (leaf 0x165ec4298)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x12781e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x146685508)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x111e1c436)) (leaf 0x1be3446788f)) (.fork (leaf 0x1422644b889) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbf57723a)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x126e46274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf4de2258)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x15e6b5568)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14167b4f4)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10d613266)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x188f0a2ac)) (leaf 0xde1ac2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xce595242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13666527e)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1025fd260)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x16fed829e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe6dc6250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11762744c)) (leaf 0x1a233c66891)) (.fork (leaf 0x1762744d88b) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 6 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36361468d8b864e0bf26c4c32b0e561d826c0c65b1b01361e12b82411b0b084c10a8cd29b0735d431e8d818cbe33626bfc42b0ead35f60f68cd29af703b40778cd69af31c741824d778c2a185c66a4d758eca18e465c863c9ae70c5c2734d718416081c6694d6f80da031a696c1ef1a5935b6108820f19a535ae5e48bd89a4f349c5174d699a4e28b26b3cd27145535966938a289ac7349c5134cfb99f6250a6b0ccfb1281357e67d893e9abb33ec49e4d5b99f624ea683cd071269356668389329aaf341c4984d559a0e24ba6a9cd07125933e667c89169aa333e448a4d4f99f2244a6a6ccf91221352e67c890e9a9334744834d479a0a22ba6a2cd051159350e68288aa9a8334144544d3f9a222232685cd0b10f934f6685887a9a1b34344374d019a1a21b268bc85f1a2e34044284d3b9a2e213269cc75507ad34de3aa838c9a6b1d4c0f14d338ea60202698c75300fd34be3a9807c9a5b09441204d2b8b3e1bac2d84d2981ca1d62693ca2319c22892692c919090e246a691c50d0a1e14442898cd90c1e18443b94d21827a1d7268fc7531a06047262dc06d00cd33f6442888719ef0efc3af4cf99216337c4864d07925224ac681c75d0236123c3b04cff92321e9c48d4cfb926e339c49c4d09880a02b43b14d1b91ee23d446487a11195345646f80d311c1347668e88f111be23846878d1d1a2634144788d15113e22bc4608d1d1a0a34444788d1511e6235c46c88c9119622f44568d1b1139343e459879f1169345647088df112a1e4c44b4d1d9a3a345468288b11a26228c68788931a16220c6848cfb19fe340c6838cf919ee2f5c5ea881299ef33dc4104cf999f220ba683cd071071340e681884699ff33fc42b4cfb99f6219a684cd0910e934566828d131a22342c68688c5118e22cc45a88af113e228444a8897111e21f44378d151a0233f44278851109620fc62d883c9a2b217c42c885b01ae345268ecd051a26344446d88dd1192232c68c88c1115e228468dc88d110a1e3c4434d1991962324459879b1169345e68b883b19b620f268bccfd107d345621c87589a0b229467288a69a27344468788909a2334446898d051a0233f4430886310b6213c428884b107e316441e4d139a1a21c2688cd0b10fd343e6878d0d1a1221ca687cd0b110134364348ce310d5342e43b8cdd10f1342667d8d0510c933ee67f8cfb10a933fe6818cff1089340e6838d03106d341e6838d0917aa2f4c4084d0999ee207a683ccf91059341667d8d0110a533ee67f8cfb108533fe6818cff1069340e6818d0517a62f444074d0599ee2072681ccf91055340667d8cfd108133ee67f8cfb106533fe67f8d0117a22f3c4064d0199ee206a67fccf9105133f667d883119fa33fc5e68bcb101133fe67b881699fb33e44124cfb99f633f45e78bcd101533f667b881899f7209c67cc753104533de3a7881499eb00243ec800a99e700243eb800a99e300243ea800a99df00243e9800a99db00243e5800a99d700243db800a99d300143c1800699cf00143c0800699cb00143bf800699c700143be800699c300043bd800299bf00043bc800299bb00043bb800299b700043ba800299b31d543a8876e99af1d4c3a7876c99ab1d443aa876a99a71d3c3a9876899a3002c3a68008999f002c3a58008999b1d1c0054ccb8e8a002a664c7430015331e39f800a998b1cf40054cc38e76002a660c711001532fe2d78006997b16b40034cbb8b56001a65cc5a9000d32de2d38006996b16440014cb38b1e000a658c58d000532be2c58002995b16240014cab8b0a002a654c4a1000d329e24f8006994b12740034ca38936001a650c499000d327e24b8006993b12540034c9b8926001a64cc491000d325e2398002992b11c40014c9388de000a648c46d0005323e2358002991b0fbc0034c8b87da001a644c3eb000d321e1f48006990b0f9c0034c8387ca001a640c3e3000d31fe1f0800698fb0f7c0034c7b87ba001a63cc3ab000531de1d4800298eb0e9c0014c73874a001a638c3a3000d31be1d0800698db0e7c0034c6b873a001a634c39b000d319e1cc800698cb0e5c0034c63872a001a630c393000d317e1b6800298bb0dac0014c5b86d2000a62cc3670005315e00383650009315600383630009314e003836100093146003835f0009313e003835d00093136003835b0009312e00183590001312600183570001311e00183550001311600183530001310e0048351001531061a68008987f0cdc0044c3d866a002261dc333001130e61798008986f09e40044c3584ee0022619c275001130c60f58004985f07a40024c2d83ce0012615c1d5001130a60e98008984f07440044c2582560012611c129000930860938004983f04940024c1d8246001260dc103000130660808000982f024c0024c1581220012609c08f000930460468004981f022c0024c0d81120012605c065000130260318000980f01840004c0580ba0012601c05b0009300602c800497ff015c0024bfd80aa00125fdc05300092fe6028800497ef00b40004bf5805600025f9c02900012fc60028027000d2fbe0028025000d2fb60028023000d2fae0028021000d2fa6002801f000d2f9e002801d000d2f96000801700052f8e000801500052f86000801300052f7e000801100052f76000800f00052f6e000800d0005) (q (ReplayFast.packedGroup 6 0x34c607587589a5f33642ce8640997f1a8c3294d338eb21e440724e0d84861f1411f4dbf9b7e0f4c3ac4e07956a2b226e1ccaf19a9386658e8ced163d31e65d18c789bab1d640de80e49b731d9c19e8bf317ee36e43ae876700661d6c01a80310eae2ffc600803717ea338c66d8ddb1baa38641e98dc30eb61d9c6ed87571ba21d746208e0719061d9470685b50ba6365c6998cbf1bbe36743d582ed1a5d34ce3ad87671bb615a464f84a51bd238042da85d30d4e0f4c6f78d3301b6378c2f08d3101b60f4c3ae817902820b9c7024d318d421d6c2b487610ece376c3ae8d311bd2321c7054d318eb615a43b087671bb6323c173828d058534ce3ae8ddf1b3a1eac1768e0f19aa0ec43af4dc39b86377469980db197e1aac6988451077211243b283f71c1934c63ab8dd10eb6376c3558de31886385c6f4875b1bb61d5c6e88e171c02327c6f78d310ec21d6c6ed8def0eae0fdc2da84251b7a142463b8c9519aa383c173828d058538663ab8dd10ece1d6c3ac80e51b7e06f40e487910ec61d842b48e070eca383420185b5084a174c64185f919b237a46de8509099a1d7a698c23f1c1a085c69887649c2f37bc66c8d970b3a174c3b285b51c1934ce5fa8bf31802370c3b080310eae00cc3ad87671bba1d8c1e98cdb19c62fdc01b8bff006a36e43ae8dd51ba22fa45f38bdd17b6377c6ce8dc11a061eac0b4875f1a3e0ef41db81210eca006c706808507ee16d469984251b7a10dc2844e158f8e0c12709c5090ec1384614082fe9b7b174c2fc8dd91b79383e65786e29c1b082411f4e078eb615a46f78db50b3a0ee41d98e069c171c943264c8f8e4a1b7c3268e01190d37563ab8dd11bde1d6c6e98dd50eb236fc0de81c90f221d8c3b085691b8a108c210823f07f608243b28db50b3a335425284db096a37646474e099c0237a43714e0799aa33642528c9e9b871d8c3ae81b71bbe05d46e04dcb99761b8a6f5cdeb175931e66f58baa9beb37d43b24db99b720cf43b34c338dd21b9c3b94cbf8b0207043b14c9186260c1a65accb5192132ee65d8cbf0b9d31063ab856907ea1092702cdef0eb615a42c08de91c02327c6f184a51bf61b8c621c5e70bc2174a697cd031bde1d6c2b48e01193e12943718dfb995e33541d8875e993f1d6c25b8c9f09693806700875a990f321c6fd4dfd994a32842594d318c6a194a6dccbf7006a00cc3ad8bf500621d5c6dc80dd17b62f9c1e98d310106006413787671bb637340e686b10eba37f401b8ce319b634bc62181c11bc6381401887571b7203741e986b11a5e1d7466d8ce3006e00d40198dfd17b62f9c6988083003207341378bf517ee1d6c3b38dcd1bb6310c0e081b7188209b46198ddd0ec237bc3ad87250c96193463c8217195a321c6e5824119aa122c2da84771b7a14026fdcdfb19b1310e35880dd07a61d8c1fa8581088638143b18c4104da310c0e5817b02e2370a702c5e90bc6174a6f4cde90eb534be5fb803500661d6c5fa8bf3180200c43ab8db907a61d9c6ed8dcd0d621d746fe803719c6336c6ef8d9d05ce34bc6f0817502fa370a6e9cdd30ead380e1f983ac9c03329c65184b29bff1a6c34682409bfb37f419e87669bfb36e4019875b00621d5c01b8bf717ea1d9c6e9cdcd1bba374a6dccdb90eb203646df8033006a00c4600803717ee2fcc5fa8ce30eba377c6ce87ab1a5e05f40ba87670d5a0cf43b3875b0eae336c6ed8dcd1b8637826fdcdcb197a173a6fccc790ca5370e3ad85691b860ec43af4dc39bde1d6c6e18df90ebe12046e54db98eb203646df8c0117e61d746ef8d9d0f5636e46974df98ca632b466a847b0ebd34be5f48be717ba2f6c6978d1f010a37de17881209beb087c3dc82209b97321c6e54df399b2365c2d985950ba937c65a982b316a937be2e888010b9d37b633687729bd72e9c6788ba89bab37543ab4de39bc61d626f4cc99193612ca6f3c5fd0dfe174a6f2cc9d19b1378e22187ed0889374e6e98756991f323c2844de18ec605746e04dcd8d1a37326dbccd5094a323c25a4dd59ba237542b48db69bbf05143ae4ddd8ada1d7a6edc70705020b126eccc89194233626ebc5fb0bfa1dca6eac7630eae066469485751ba7108c3f684209ba31a6c3468242997315b43af4c9199223352645cc8b1b2e336465c85ce9b9f0a8c3dc82a49b9b1a5434d8765041209026e5ccb919b137264e581851399371e2f788010bd937163ab85691b6136f63ad84b30ba632946cb4dbb83321d8a6dcc17d02ea36e419e87669b7300cc3ad80310eae00dc6718bf717ea37042b48db11b7236ec66d80310eae00cc3ad8569006e108c1fd80351b861c1c6de4dbb8ece36ec17e83050ebe1f1c10b83150902360e6c187649b871d9c3ad84b5094a33542d985d10b2e1d941898209060537060ca87629b7f01e41ea87609b7b2fdc6dd82c5067a1d9a6ddc2810ecd36e634a869b0eca364c1204db79b621d5c694824307ea1a6c2114db58b6636ce2cb85d09b631d5c3468403084536be6cb85f29b5b01c41e087649b571d7408c82e71a4135f60f88d7c9b53123466a4da78982131c6c04da5833a1ecc0cc4da382c61d826cdcd9b0b0d368632e871f0c99367e3868d9d827e1d726cdc5211b33147c6cbc5ff0bf233626cac763067e05940ca4d9384121d9a6c8c37d0bfe17526c7c4270ead) (ReplayFast.packedGroup 6 0x234445b8d411cc233f469e8d011cea34ec424878710953b0668588df1d4e1d5c46588cf1d7e39e2687c8c9119e343c73c4ebf9166027445a4ebd95c236e45714ebb83e607e46694eb98152029c6694eb78eae158c1de8d8e9d6b096c34382429d67132c6c04eb18eba044c6904eaf850a334a756c0e70eb13aae16587c1059139d673a885c9a17342c4744e699cd22e72754ce6917353a9e68588ea99fb33f44444e619cc22262752c7650b461a5c31c4ea38ebe0eec750c75f0a2213aa74fca91040a2a4a74ec9cb0a2a273274dc2d90e1a09ec1654e998ebe143c24084ee9d2f2b843308ae29d2b33a466b4e93941234545034e9193b2276c4e589cd137e1ed44db4e8f952218045494e8d89fe1d82745c23f0f32092271bce3707161d62744c2e71cf93a1e1dd86971d0b365c72a8cd89d07050c3ae4e819a2a15ec3ae875905de01346904e7f822a1d7273ec2cb0f760b0a73dc65d0cb21dca68bc6191b17362c3b34d4985d60b3a68acd151a9207243ae4d498b021d6268ac7630376070c3b085830eb134663b181a51c4934160b3816519a5344e13282670eb234461e884429a3b31a463885ce9a8b08a433087649a8f336c1b74cf98ebe13bc3f984ea9a0f11fc2734cfb8ec2122c287850299ff187430d8cd49cef39dc67f8cfb1a0e35444938cf91a8e351468e8d111a26341448388f5121222cc68c8d15116a22cc47b88f5110a221c05a84190ead345644688a11a2a22d445988f711ea225444b80d1085e1d6268ac8af113a22b446188d71a2a23b26a2cd45117a352468d88d29a8f352468d8d4711ae23bc68e890899ff25144a74e7792c6258473b895119fe254a73bcd51124635646b08d0d928a25326a8cd511a1a342c4778e771a8e2362686c9051a1623a446f88e1120623dc3d188f49a1739dc46a88d31a3239e66a188b89cef350c6a288be9a87350c73b8e791a16343473a8d169cf333f44454e779cc2226a73ace750eb221641c5885a9ceb216471b885a9ce728546758a169ce329346748a4e9cdf296c2dc8a5c9cdb39b43ac8b1104d62c4a736cb110d622c4a735cb6f05b62dc2734c76717320c545cb4d3f977233cc5dd4e67978233d45e14d479a8a230c6a38e611a26227a6a2cd451cce33f469f4e679cc2227267ec8850ebe221c67e8dad0ead39960c187609cc712142734e61912a36fc44b4e5f91ea23dc72ec46508be336260fc75d027a307c09f4e5b86fe1a346f74e5999ca335a72bc379097939562ce85d89ca71a4c34787729ca314442878d969c97180c7254e4f89da1d7a726cb53056e2d52725c60719b1392672185211bad391e31b87649c8b13943af4e438a46149c6cb4e4186061d9a71fc4b70eb531d63ac844718ea38f62298cd89c7710a43ab4e3981361d6271bc04f0eb938d615782b119ad38ce14a829319a5385e16982dd0ee137e6358875898eb1d642238c7d0885323e31c87649b3f11743b94e2b96a61bbc5aa4dfd85961efc1624cbb8ec606f46d24c018d3a1a943b94dd19396062c4e64ddd8766108a6e9c4c9098e1dca5fbc767067a2fda6fdc5bb19a936e6338866b19b12fce28e877297eb1bc437a877297ef2fdc3b3875d1c521d745fa8bf7006200dc01a80330eb62fcc5ff8db91bf6387c3b38dd30eae37746ed8dd11802338c66d86ab197637a46fe8e2b0e1a367c0a087a9191d38ae3ad87671bb61d5c6ee8dd3197637a46e88dfd0d561d74647875b0ece376c3ab8ddd1ba632ec6f48dd11bde38047158c9f18a61aac70484a519aa31d46fc4cbb8eae374465d8e171c1a0ee43b24e319b2e174a6e1c97f132931de1e28504992b1f7c2264e1b8caa1fa43274e1f81d21d626fdcbf5006200cc5fb80351b722ffc600803719c62fcc66d8dfb1c3e1d6c3b38ddb0eae377464f8dfd1bd21d843ae8dcd0d5a37bc70d8dd307a2323c71085830a12140464a8c77065233546da876504fa0c4c18284df02d21d8a70dc75b1bba1d6470e80eb03921d8c714875b193e12947008de90ec21c9470d86e109ba370a717c28d05ca0b0a716c6410ec9324613e8c909c57383c3868c40991f1d841e88c8f0e4a367c2c185009c530a34713c2e70585387e3ab875b0ece37746e687610eb61d9c6ed875d1c3e389a65dc7570b6a0fdc2e9842508a2365a645c6550fd6194a713c7250d5a37bc7138c8b0c9a0f241e78cd919aa32ec24686df0e1a3102645c757190e322c2104e278b2a32b466c83c90c9538960cb87629c470aec3b84e218eba377c3d58d9c9c3f0b9c6204dfd9bfa1d6a70ec759037a03aa70dc7610eb637a46fe85069c0b11f423a4c4185861f341634dcb886210e46bf4cef970633bc5c24cb98f5e065a6fdcdb9006600d40188bff180200dc5fb8bf317ea336c6fd875d1c161d6c3ab8ce30ece376c6e68cb902320b9c0a04cb98eae1d6c3ae8cb90d62372c3d481b702821d8c38682011882320c7028df89b971d9c3ab875b19721ac46ef8d9d1bc2367c68182011882320c7028dca9bf72fd401880330eb61d745f98bff1b72382c01b8bf71ba61d9a704c763036e37826dbc281060d37e66f7875b1b9637a46438cd91bf216546db4dcb9bde1d6c6e58c9f1c1212946fd4dcb9bde1d6c6438cd90ca637e46e58595196a335425284b49b7b2d4c5aa86fb0dfa3362705c759038a03aa702c4311b8d))) (q (ReplayFast.packedGroup 6 0x3bc27e2c4071d953f0e13086970ec93f060fd81fd19a53efe6eb85171b2d3ef63b28687191d3be63ab8ef90f1a3bd27ddcb37168d33f65968b0919f93ee65728af69ed33da456b4fb7957a2b5a7dacabd15a13ece54b8aac9f6329b45404e7194da2a1a739ce731ce13ebe4e889e69ebb27444f64f659eb626ea6b1c9a51375357e4d289c09a97352c4ca4d9b9b3625c26b2c95712e13a4e6cd896a9ed7255c4b54f6f9eda3dbc5734f6d9ed23db45694f699ed23dac55f4f699ece3da45574f679cde3d9c54c4e6f9cde3a4c5414e6f9cde35946af8d63147139be7378a6e9acb3d8c6b28f6513fd3d8e7b08f6313d13d867af8f6113a53d7e7ad8f5f13793d6e7ad8f5d134d3d6e6a58f5b132d3eb667085f50b8e164a6a5cd531a9626026a9cd9b1aa625b262dccdd17c235b462d4d9b9ab6366c4ac4fab8d5a09b2679c56f19e61a4c38287190e813ea638783909f4f1ce41c74e698e6a11a269fc1cf010d39ae13881e49a870d2408f4d519aa2350a730cd5111ca398473588fc9ab735446ad8d3f11cd33be6778e689eeb33bc7ba4f719ee23dd27d2cb5116c13e8e5a78b609f432d445af4f9f969e2d7a7cecb3316853e6e5998b409f332c046804f9795be2bca7cacadd15e53e4e56f8af09f232b745784f8f956a2b2a7c6ca8d15453e2e5478aa29f132a3c5524f879a9a29e2693c9f31a4d3e164fa8d269f0727244ee4f81938e27727bfc9c913bd3df64ce89b09cef39dc4c64f7b9cee262a6a1c8e51ab535466a88d431175354645b88d09ad72ec46b54d4f975e35aa6accbb1176935865d78bb49ef33de44ba4d0d9ef225ca73bcf791cee25da6aecd5d12b53de67bc8d0d1ac235646a78d5112493de66ae895e9eef35744ae4d6b976635aa6f5cba51bd539a65ca8e689eeb2e4c7344ea997223aa27b9cb8f1d5133be5b68cee9ee32dac6774e7596d239d2736cb671ce934ee5b28d3a9a032c3c6804d3d961a34f270ccb0b1c3239b458b4e199c322c8a7b7cacf1edb2aec7b5caab1ed32a547b3ca7f1d2739bc5354d4d947e35326aaca3d1aa9355e51d8d569ce328dc6af4e6f9ac639bc7388a351482290a738ce7114a139be7378a5e9a4f28146934d69940635a26b3ca011acd39ce4fe8d649ac73d946b18e7313f63a4c5054e739ce628627b2c9e51ec7273c7b0c9b91ebf268c7aec9931eb725f46a5c9691aa7366c4aa4d5b91f639826cdce6b1b36356c6a9891d11f2352a6cdc945128d39ae4718d3f916e23326a0c84b1a81399e4248d409ad735ac7338d3f177d399e7338bc69ad735ac7358d3f177939ae7338bc499df33bc5c08e6b16ed33be6778b8a9ceb39d45bf8e6b16e939d66778b889a7734ec5be8e6b16e534ee6778b869a0334047368b1a9a0338645934d3d9a7a39b458c4d3d9c322c9267eccfd1cda2c5267ece19164135366a68cfd1482292a67ece7114b135367378a669aab35546a68a41149135367388a569aab39bc5324d579aae35545208a469aab39c452a4d579cde298a6afcd5f1aae29045224d579ce2294a6afce6f14c1349e6938d5f1d26284a6afce73144135a66b48d5f1d2628426afce73143d359e6b38d5f1d26283a6afce73143935966b28d5f1d2628326afce73143535766ae8d5f1a9e24846ab4d5d928a252a730ce611aba35546a6891e9cc325144a44d419a82398467e8d3d1a0234ec73a4e5596f21c345bd4e538a1a1444289850f19b2394c72a4ceb99d6366a7accceb0abe366a7abc32b0ca93d5666f811302093d4e67085bf0b2537e666e83af07593d467a8826b1bf13d4633a82449e9f337c13f810902093d3666e809500ee019a6dbc767062636da702ccdf1c093d2e35086ad0d5638e41234ddd8eae0fec6ee4e0399ba380a6d1c7670e4e1c946d182fc9a5733a46954d8d9b1a1d9a7a4c75918062fec0754f478eae10943f18d7e9e8b1d7c27787e509d93d0e3b383050f920c02699cd331c3d3d0618287669e7f0bf43b34f3d860e1d9a79dc5070ec13ce628187609e6f13ac3af4f3589d21d7a799c4ef0ebd3cc628287609e5f14043b04f2d99d6161a795c4bd0eb53ca610d87649e4f33842c94f2599e21cb2791cce90b613c86679834a9e3f032c3ab4f1d88461d5a78dc4210ead3c6621287569e2f15643b14f158aaa1d8a789cce507e13c4631f87649e1f18ec3b24d399b7e34e2786cdbf0ea601ea785cce103b13c2631e876499db33b43594f0799be0412782c2190ec93c0e10e87649e03087c3b24eff84461d9277ecce709453bee66e80669df3033c3ab4ef7818e1d5a77ac0c90ead3bce06687569de3336c0174eef82821d72776cce300bd3bae09b875a9dd304e43ad4ee799be11d2772cceb03ad3b8e25c875a9dc312cc3ad4edf89761d6a76ec4b50eb53b6e679874099eb33d43a44ed98ab61d8a76bc4e70ebd3b5607187589da703843ac4ed185fe1d9a767c19b0ec536966d287629d9b11243ac4ecb99ba0eb2764c4430eb13b1e22587589d8b11143ac4ec38aba1d8a75fc4470eb13b062ab87629cf3154c3b14d0f99ea0d3a753c04107061d6a6a7cd4f1d4e23fc48088f711ea346c6878ea711fe346c47a88f7120211643ac88e111ca233c73c88b31a1222d2687c75701ea237c47288cf1cf2342e45980a511693a9e7538d0b11c2237c6878d0b11be3b047538ebf1cf2) (q (ReplayFast.packedGroup 6 0x35047b089ec9aab41f46aa4f87a0fa3e1a686d09d1a19447684e8d5c9b37350484e8d9a9ef342747bc4e6fa13a41f46a08e6e9ecb42746a08f649ebf42746a08f5e9edb350483e909d1ed93d9e6a0909d20fa3d9c5564e939a8242747494f63a13a35047b1511b9a8242747b089e69a9742746a08d4a9aa742746a08d529ab742746a08d5a9aa342746a08d509eb742746a08f5b13813df67bd8f7c9ed3427483e8d411ed13dc672a8f7099df39546774f759caa3dd273ace551ce939b672a8e6c9f3b34947ce4f9b9a4a3e6a69ed07f1a79340683f8b031a0144666928b2ea22f3494598511587f60ffc66a51138d323b6a888c5a503c21d92887c1171e0d443666b8e3503ba0a82885ce91133e26a2884c5290a4a3362883c75f099a44162888cf8a2073f7437151018e1a0b0a779cef30f0a3c7a784cf0f0ffa3c2287fc2e7022a348287ec75901363ab287dc2eb058536b66d6875ea1f30f2432750f78eca09546fa50f591ee116447a4d0b916622d468583f90ead43ce3b181b71d9d43c63ad837321df15b476e50ed9a8242744b38d4aa1d71a843414e9f9d3e2a145348a70a1d339545a690a91f4a3dd473690e19bd63dcc63c90e0a1cf3cbc3fc8e8ca1cb1ab47a88249013e3f0273bc5b30b6e335286fc4d30ebd42062b0875e9c1b1ab43508e0c9ef742747bd908112ca399c86f8e76a103343473b4e67a1322542692cb29050e2caa84ec91912364274692875ea13b043c3ad4d419a8242743ab83811ccd41f683e90810ec941fe5838b0520fe438e34d8756a1c32edc6b550df9aba3de280ed01d0ec9437620483cb1d9542163b18099037a4212606cc0f181a3c7a86dc0a3209d2fde0218bf71de143660ab80471c413f560a48fd499771d8c04c8cbaa1af23dc07a88f4a1ab32f4326502da05a1d82869c72b1e79434601c8ef0a19f11ec76e50cd9d9a318c764501f8eae114c1bd901f0fc23c62818c761078a40c280fd01f0ead432e3b285a5077a323a7f6d0c50fc23fb263ac75919b20e1c63a50c98eb211441e28ecca18f0b9c1674e038796380a7f6c75f0a1e3fb2862c75f0a1e120c72750c38ba632dc2e84ca19dae328479b4de38eb20e1c6f14c7198e231b478d4de38eb20f446f150c186160c2285fc763034a36ea85ec2d9058942ee1c3875d037a1d62826cd97209a3362839cd9720e542e66cb8cd90b3e1762838d0710bb142de2ff9086a16b0f4428550b3864e0c22830c07320c142c61688770a15f1d8c0db8dc09903192c82b865519023362856c3d10c9542ae5a68fa5208a42a65ad8b5d1be22d145a450a792f2055c4bd50a592ce3daa851c31b1e4142865608ad515d139863af8f350fe23cda63bc7611b2e394463b4d1b9b2e17d26a8cd511a36398284fcc071e5141be0d2906f0ebd42767338ea71a81426e4bc84c512f542664bc815112f5425e6c08e1aa12b1d6c24084c51dbd424e32f83c70ca142466b08d4ea11f26844d44c9d9e623274746508d8ebe12042b58e4ea117165c793508982b2056c669508786fa1c1c81c50858ec606946dd508395722b02840ca3103c228ca83fcb051f862c1a83eca310b4a28ca83dc6551902192a83cc5a30d8941de4e58525139941d60d481a30ee141962869064a0e73364742859d20e31f742eb4fff8ec2143c7ff506f890a1d6a836c8f711ea03f407f8cd6a0d7328c7275067a0ce1d62834cd810cad419e0de8ed2a0cb144c3b9506395b22bb2830c0691df5417e5768afca0bb0f3c66a505b8ec606f46e0505980963f5a82bc655197a17d2828d0511b02194282ac1b91bc130e661c8770a0a7365c2fa50518fd640aa827c255048141362cf85d498d73b746358edea0972cf4824cb4b16b5411e1328e8a9a8b351466b50459ee239b46f58f731ac231e46a74cbb99761d8a762cc6718e23b1265dc1a51975410e2888cd8a0831444789503f837e1dc281ec2450f7a090281dc9a9137d40e62e987fd0ba940de1da8ecaa06b0b9c16150338eb20f4432550318a223cc2817c3bb0c8540b628883c91e6140ae6c08654a01f1d5c1bd85d3201e31c43f08e3aa0530ec4765502781460954122502586fa174c6398e3ea047165c66a50218ba231b42ec4d2f8eca360c6c083bb1a5d407e1bd84531c7540766c08cd90b3a3c426fec2d91bf9406e3ac8451078e3b3280cc2d91a91405e3b285a30e36323a80ac7570d2a0dfc3ab83bd0ada3c72809c2eb0585404638e831d0ec9403e6388c6d1e31403676b8c851c9d3f8e7f18760a01705cc0bb8d20a013027c0508cd2a00f1c3416350058e1a0bac2f6500398de3b82800c16302c23f027ffc48b1e753ff60ae8fde9f7f365c28d8fbe9a8f0dd46a34ffb894e129466a4ff986ee351a7fbc1151e0d3ef63b283b50e363ef2702c4a51c093ef63b285a31f793fd66cb85f49fe7120c66c4ff18d0a1a2c6194fef9ca2365c7f6c4831e693fae35a86b719a93fa62cc8f269fcf1d941dd8f37191a3c227f2c2d705893f8e1e285111fc3384c3fa8f309fb31ad47ec4fdf81463f227eec6eb0dda33627a9c5991ea533de67b87569fb707bc0508fc69fb3166c7a94eaf85063aba7ebc03901423bc2648cc910ecd3f560868ee89fa73cfc7e8c16302c2334a785c1db1e153f3e0898f069f9b05240a68cd69f970c4c1844fc9836e06940cf4fc78076) (ReplayFast.packedGroup 6 0x95404d8244a3e3278c2a489e0a3df1f3c72051ed89aa135c66a4d5b9ab6354487a88e0a3d70dd42de868d0bad37f6140833f1bf938b63b286871c5947a616f82c6a3cf170c2e28f1c9df31d5c0778ef8a3cb359c4ea89eaa327459459c4d579d42355a6b4c109053d30567948c151dfd359e8d58d669a4f46ac7c189c51a4e27647c389ef1f1a35a470391191f222a2483f8a9f1f3e2acc8c990449ce746ac73951e3a35635a27c2d1ab1f0947868d58d269cdf46ac7374f67a3563d9a8efc31304fa0a9a8eecdd31dc1476e79b8ed71e36318c6ec51d9968a35345a58e551f4a2ce48228b351c562d6a8ebc0a900923bc28eac30d0622467a8e9c3111e4143ce3b1833f21e53be63ab803d1df1474616d82d92186473e1bf875aa39b1d5c34a837f1e39472e0fa91c985d63102847c9d91d223a7484751c79b2e3a141be9038a38b362419386dea21344243af51c38e4a0f3c8cd50f38ec643cc3cb90aea38325e4265897aa37f196c6455077a0ee1d7a8deca910c122a4a69dc9d7133e358a754c6dd100e1b7a848d1ab168a357c4ea89eb1ace29c45428a9b15622b0456a8ae922ca35345a58fa51ac63ebc7398fb11f663ed47dc8b3b16922d747368cef1bd6424463c8ea91a762d5c5ac8e2b166a3eea8ddcb5316aa1bf48d451b99e561f7476f51b7853e451e8a3875ea36b314462a901ca27b44f43b251b399d2336289ed13d1b0537e61e18df8a3631d740db8daaa35f1d5c231837b1e3546b622d84611b7946ae4fc918b13ed3de67bc896712dd46a65a9912b16a9469e19e91a58412413a8d1c3d1219935be3ab8cd3201235ba8d0c4d90ebd467e0a7814b0ee13b2e1d98ecaa33b1dcc28987151e6d466e32588030c99466635686a10491465e34085b90481465635686ab047e02ac3ac5193958a2d6c56c8b4b15da45ec8a04f9d92a635943ad8983130a42644b28f6a99731d8c05181a50ec632e46dd5055a0aa1d8a6abcca119b1445e74b8ae89bdb19946f64f7f9b0219527c1cf831efe272c4e689c3136e1ed44da4c839e32320c78e50cf8eb2237c6858d50a1a343443ad8cdb1de2335475390ce9fdf3fbc3af4d019a02445a7cdcd011f35359e6b38d569a1b34344c34f799ef2262288bd1171f39353688b8b3e9c3338645728afa9aab355483e8d4d14f546466aa8a76a233355453a4e199c32446269ecaff1a7945e60579178a31f34241fc8758a31b34242098758a317462c3af857303621d5a8c5c75b0ae21d7a8aacd0908221d62625cc4b22a93f9e7f3875e9c1f32bc70787f50dc9460634a9180a2eb45d43af4ef58ac63bd27eacfd50eb5422e2d9908aa0df06940d5906f1db93fb67f6875e9ffb0d047fe4fc589ae0ed47e24f538d6a3d4a7e3c1f11f8d3f960f78fe498b72f6c62d516d809245b2895c2bf22553b3e76787629fef0a447fb4f099e121d92773c4d508f612947734fd98c363f626b2cf771ac946263ac80751d593a062688e80a30f34540dc90e7a1ce1d828c2c6ab0eb146061de9180a3070dec2eb51818b461c6c321517f88f63b5a8becd7d05ae0b128bdcafd1a7945e60588cd29e3f1d5c0518f1ea2ef11fc773517588f2143c799517385420a9c8a382db1db945c6144828b19a539163af8e451dad3a061da8e80a2df09941254d09814a34243ab4e1f8eb23ab43c48e1ea0ff41fc7cd516d812e43428b5cd531a96370c84c8964a2c7458c74b8764a2d31d64756878b1a61459e5749165a2322be470c4eb392f225ec84d8eb2a2c72b841178ae2a0db2fbc5f688f711ea41b407c875721ea1d62760cec10ff63c5282fd05f1a79458654887c315253ee67dc8d249bf716f46fd515fa27e1d728aec6a10be9456e07a845f0ead4046808875ea05313441e79028a2b31d640dc8eaca2af0ff41d884d11d013bce7798756a2ab35dc81b4e458ff239128a9c761136a3a748a8c9bf13a943be3ad837f21dd453e0578fc099fb1d5c4658cfca09739b488b904aa29b2d6c736514b9ba237243b84e238c3e188466a4e818c420f3c7654e7f9cfe3a02858c2d521613a464ed8e91136a26fa767cecf0f2e3702726cb5316aa39347115149939644244e65147821e121c3ad512b857a335c37d912aa28b2bb48a1cb5b15fa2d2c69e9141a22e2cf289fc2eb1a413b6e2b287011db544f61dc8cd8a277105c20a8cd4a2731d940ee91309dab3b4c3ca8ed4a26f36fc32551358ebe0424085875b0ac23b5a899c6a10c9544c63b28eff0f1a3c0a896cc49188a44b43b1512f8af63a3267bc563077a3c726d6cdad19ed44b62b08ffb1e29449e893875ca257338c66c4eef8eba3bbc3c48e829fd316ec7f451298d421952893c045224b07146904dc58eae0dfc6e24ef58eae15842b3875b007a3bd2891c75b021e3baa607cd29181e3b4a696c33d1a5944867478a9a9d8f17648108cbd19b1437e86f815f0ec142fe3b18345014642fa71ec4511c793afe3ac8ebf0fce3b1a88fc0f101e61dc2708c7670626384267ecd511ab6435c46f4c278816129c1c48ff8985330a46138d9c9f33026c05587571a123b0a820d04119b142ae34886990ee5395672a90aa9abb42744b3875d0eb6254c84c8d5d12de260a822ce55208941fe83f8f989a4b349483f8cfc9a77395469d4e19a0fe38627bbd09d1eed39ce83e8e729aaf41f46ab4f61a13a)))) (q (q (ReplayFast.packedGroup 6 0x3c426e1cdc31abd4b9e56a8aed256132fe6298cbea40b1d8c1a09204a5cb463c6e052e395822b6c7db8aed25532ba48bd92a8a40b057490252e18b423c8a96fc6d70daa439a775cee90f0a3baa6aecd5d24853e767ce9242a5bb2a7492352db87ea15ec95d52d99a2a3b6296bca7125814b5665b89d4a19f433c6ad908511914b4e47b80fb11e94b4615387a505414b3e8088313191d3c86170830f1e414b360de819e9e4309640d78f20987303c40798c391af54b2e6de8b3525254b262ce85f90bad4b1e7f18fff19b146768ce875e996f3a744db4faf9f5e39ca72ccb5316aa36f415f82bd1cb132f66a08cbd196e190a962d18b1c494a5e0e28ed2a207314462a9102a14342848b24fa5969643a47d28b39166a38ac94b4ef7980e3bda726ce4d036a303a69bce371a6d4b0e8b892189f5f4a947d7528b899e4a2a83eca91152646f483e4c6998d23c7261cc10d187144ae37e912aa567254c3ad875d12ce42649595121a242491a68cc76301463462960ca85256d4afe6738cd6a57b27bc8f152bb899a158c78b52b99306490a86ec3b521b94ade54d9246a56b0e1c2f752b39ed6370a86ec4d121b9493634a924ca5234a445aa52b1a2f64a9e57492a6a55f122c37684831dfb143c77e52ada2f64a4a8a2ca9f1f22490483f8ac51f3e2b648a252ab9b8626aa954cd01254f459491552a59b86358a951cd632411417e56c905f245145168a29044a54333a472f5299a2822e3494c529f95824a7659c8ad522cd4a6e4f58d66a5332d2c94bcb5b1cda438294acd01245545e68bc819e9ec73d8c73952939f3e4504824d04920894a4615e82bf19ad49366cb924ca51f0dec2e9528d9b0233646cb859d1e454a2e24691769f8f012404b8fc69edf3cdc79a918b1edd4a260da8d289f9f05847e74e498902158464f8edf06ee32948f68f449c87390c724528789161bf436f528589023d12941cb53057e2d52940d01123b23b440848d84a4ff1c6438a8772a4fb33547e2c3cd1f8949ee7d88fb2a4f3165c7935277899e134466a4cbf989a36041e38cbea4eb197c78452738b421b1276aced50eb149c63b3820923ed398e3af871b1cc549be4e59223139949b6355902a9ecf0a9c15190111ecd49ae3b180ab20b549a671e8f469c8f168c72350f98cbe43e2765c4dd1d95499e38f8772a4cb345476752638ebe1c6c930c4851c89497e86f815d1e29363e37d8f22a0ab100c1fb90550eb1495e3fa925698d331a46c7525d877a341e38d8d06a0833604820525b9a0a3cfa765c3cf1d9549662cd8f26a02f0ef480b4cf58d5e33d292bcc5118aa494292acc4f18a64942929c59b1e4d49467ee86e4a49f122c370524da0720dec74250c186424302925cc631e35492637986f90ee53dbe8a38ee8a13b10041ba8f1c9a8317c43ef85f4a32b1a848ca4e0389a2380a83ec60519b134963b3830b063e3cf28b5c6ab18f30f44392919a9ee73dcc63c4d0b8ece0c2c1908f40a1230c2c1878770a3b3404438d829ea45748ac8ec5229a45648a4848521da43a342c8b551aba452342c90e91ab1a4a41f46a0909d1ede2bda693d2292456349a72ad22b1ca943a691590e8a1db487468590eca08b48ac8224fb3a4523eca7b0cd0b243a3d827c7d2291f1d381e9148e069b37342c6cd4f659a1648747b24f5f9a1648747af4f6da452487468591ab1ed93a4e6858e929ec7342c90e8f62a237342c90e911a9a97342c90e8d4a9aa3342c6a84dc3a43a370a7add21d1a163d6a7bed21d1ef93dee90e8f7b133a26ca7b4d229243a342c8d58f689bd748ac6f54c79a45631e2923d2291561491690e899aa48748744cc5241a4522aca91fc69507023c7280bc695202d3b367fa87df0be132563ac857b1c7a3254766523d8d56414a6ccc6ab071217b27efccf91fbd31c66388d8119b232dc7884e499c9236646eb51db86f6476c2f8523b8ece3cf43d88ed0a4731c9c8cd4d839942360a91bcd75244148d6120879d0491410e28790429e0f04247835233a31e02ac78b4fdf9e6e3d1480891b69ecf451c76b4c7582223c1a80dc75907ea1aac80d8c7498730a8c61c8c3f853e30fc1514c3b8ece0c2c79e8c3b054d39be90e92291a1639bc7d991611ecd43869158f7521c142268448fdea463358c917cf5d1acd48b671b8d20a2c3458453e522b973e1c9c5d05229954e48a45538619155148a63b2820d1551489e4e28e90a44b1d7c2fc85ff1b2e0edc6f2d22120d532666278c5719321d7c2b18ed71c9e0edc6f2506b9b1e1f6c6bf4ca9995241aa911c51503121d826ecc4e31d6e3c746348dd8a4433b5c6ec8f369f9f04247e7521f8eca16748fc521d931e437c4c8521b85be0b12885c761136e270c88552198ece0c4c1048ed0a42f028c12b8240a42b1d9c19e82091c2147be3b391ef1e7d484e5ab8ad51692464e5749192a4232bb48fa520fa2822d2a906c5bf0b823352905c0f508cd48267d78e72a40f272c0c389cca40b1d8c0dc80ab1b81480e12387c104894806132809b0485354e685875911c2435c6a951ff8682436a8fec64f100a19328d0c281067a3f92684c217047d33f6346869b0491356e6858d5b19f9342e45988b51a1634243ac4d3b935626fc69d50dfa1be46843b151fba2322a228fcc7650d2a0ef472351f786260a0470887b11e7947d68bd904aa3e7) (q (ReplayFast.packedGroup 6 0x4b54762920524ba158c92985b90b6616dc162911523da0b6c68e8de4a4a71d5c3af856324ba460432d83bd0d2a1c6c2d192531c76445497f8de49d8b3a5c7478a7d223a3de47bd899f135a3e0c6ad8d65257226a44e28e911f0e3e348f1911915122a7c9208acd1f221d7c3ac88df22d64d1487a89b713c6446c7b08a73262e3ec482a8fb315863d7271dc5ff0be231842eb53458d563f146e3838707123fac8458cd525f2360432983c71b2e4b82999c7610eb60cf43ae82e72686168c386875f0e364ccc3ad833d0eba0b9c683934316c60bac84c93451d1e29f453489b512a644747bc8f7b0ec21d7c74e8f81133e26b44e189d91f0e3e34386896712de4ae44d4915323c644645448a9f24824c74246848b0e4a3a5c57a875b0b7207ec0fe8e3b1a323fb476293071196435c4708f611ec629c498b8fb120aa3ecc7c98ac315b62bb48bd8d011c4a4c2435690f91a354d1616c82c4a6671d5c34a9181263a4ccc32d848b1b2e33641bd82d90bae16e41624e259d2e2adc5c692b09a331d8c6828d18a58b445497f4f538e3649d265bd22f196e3d829a0cd971d9949d61dd92749fdb1a5438681ef1fd9341e1408d070eba0cf43ad875f268232e438d82eb1ea616d434385a30e1a1a8481785f5200a4b142ff8d971c6e08ec11b823d20023f7479f91c51b12122432593071b7e4a5c3ac52b58b6a1a1c350902f1a35495e353857b1fc63fd27f6c4cd0e36168c1de85631fda3914883924d1b2e1ae42eb925706f6355a962c2d905894d06386875d05d60b9c3af93410ec143765748d3ca59b02649664d078eba1d6c19e875f1a0e0a043ab918d23020ef438d8f530d0e43742b18cf725fe0dec6508d80a1bb382411e82d90589341e14087610eae1d7c1de871b0eba0b9c7a985b50d0e1c3419e875b2686341c86e8563099a33dc8838ca11c8a0dec66c92c5249943767a9876321ba05940b38fc121794b1635c9256a1bb1d5c1de868724d61d6486e90bd03f608f496292b51c494d0638d85b50d0e168c350902f26814d0e0f7921aa6834c742fa848b1b2d45be04d916ea67f4644544533d95d634f299dcd8524753d360b18f4ca6730ef42b18ca0a66f3ed470c5335835e474a817c65f205d384e3f58e129fd33fac7f48cd4a5d30ee497453338772197c3214e3b8d6a49e268ec75706f6347471d52c58ec6336c84e8d052589341e1de871b0d0e168c20083fd19aa11fc2678d071e6a107472885d6a66334140d2819ea65f13348218f44a65b150c7a2532b9abe4b52881c4cd208613c292ac72524aa3dfa6a7cd01256135866b08d4ea4af495c88152b599aa462c2678d069d8b1d6435583d10af6195c6c08ec525694ca683287211e614c9e8a9929aa64b1d5c34a837519ed34fe3e88ed0a4bb1d7c26a856324b93eae7d58d3f04e54b360d292cca64735447b5532195123afe54f9244a5cb2b347da4de38412094491a5041877a1d641e88e3d20821d643558de3070e34549728ebea37b36146c552dda56e4b748de8fb122924822951c75f133e3a74951531f9cb22d6a98ec7251d514c6e56d8aeca63317c46309038a62f39c474792b6a62b10549824f8f8b2e4b3a716c6871c5a3c463f28f109aab197c329513d98a6313489e4ecb87f63b2a985cac126162ce27c2cf851aa947868f08d549f0f3e147c34d59a3c23e1a6f5cdeb1ab135866f58d60a48349047c75055a4822b1a922d2411589343668692449ef33de492251e393e2478a921c985248537966f28756a44b48943ab4c7198e21d926ecc4e11bb145ce9689172a5874b0c3b34d6d9ada1d9a7b7ce611edd461634386ad0d2e1a5412287570136461295dd2bb0ec5494e35a9252a4b3185492c509da13a1d5a8c6d18d20a948fe91f8756a3ef47dc3b351d185ae4742625cc4518954c4e13d82d9218d4c4686f816aa5b74b6c3b150dd8c3a43727e7c28b1f9d3c8619d8f20a5171adc9454e038762380a80bd0170ec941ae8358756984f16dc61350ffa1fe1d72702c4db0d6e1234702530f807a03bc0a68eed808a3bb2986cf9320fe4ac2908cad924214c2e8b28fb715d14ac65608adb15da3edc9585309841247ca983cd9924f94c1634390eaa5131d6488f92890ee14c0e306860b20c930e607880f3223e30e484882b925a143f63ac911f21f94c0673d85230dee3c9272ec48d225d40f61048255207946d63ab8f1b236a39726c7cd8f19b149269248b54a5ff1d5c34a8cf706ea47b2897c76107a244ba97ecdad1df54b2e5a28fdd25954bee7d88fb315854be637684890dc54bde0e280a700ee3b4a683cd070ebd40de1e790369ce72b0c7aecb8d1eb9446e88d8e72a5234a445a94ed78de62d528d4c9e1253545c610a8d8522e23f3a911c9d5245d367e5a98b550df22d546de91ad0de6367a96ad2d51a753d7656d8aed22f63404915916515d2359e5668ad4a5c336047ee92e119b1491e5a2907d153e49045628ad915da45ec680922b22ca2ba456a8ac1248e2a6c5428a711ace3d744e589cd244646a47cf904516b62d2c8a08b350e361b0c76b4f619ec2359a67bccf70ead35b61898d6d24754bd67ee86e4a19b1d8424684cf1e714ab657692aca1931d641e88725219243347ee86e4a5e7122c6c052f198be3352977c3c90cad4bb63928d810c9d4bae65386dea0933e7c82452e98cbe) (ReplayFast.packedGroup 6 0x184c57a916b24393cd63ae82eb0ece0a041628b630ec21d7c74e89b512a644747bc899f135a270c4ec8f7b1f0241042669085042e0b9c17482e30eb6426459a8c3b234235ac0fe8f2114d23e1c79a8af5159a45ac74b875911c2026c9028c391aa238244f08d65233e1dc495e92b9036a06b4772911913521454959905f156e18bc3188f6e9b631d5c4648563077a356c7ef8d650a22143c95c89a922a6478c7c28f8d1b622bd48d08d6b03fa3fb4534924d166a44645448a9f24822b3474b8f9120fe4acc6b18fb1248e278455b8d052429495e2da8761099a495a6d8c75f0eae0ef426685631fbe394434a861b0c3a36c484e925d06f633fc7b39043091a167437d86e31e4632d43128e44a43b3a3c53e87610ebe3a744da8953223a3de44cf89ad138627647bd8f8114d23e1c7c6875b2132356c6b292b91352454c8f1911915122a7c920875911c2435c902921d13c24a8c94d8a731aea4c5c82a8ac31d2e3e4c56d896715da3da4954525d8ebe1c6c2d184cd24ba158c1de8cd51d4639147f783750d86176a79ac7670c2642126a9c7571196354a820c7670ec60d0482051f9900647e2820c75b0eba1d9c3b0876305020b6485e8d6b03fa3414935916b0eb134660fe8d18997b2a7c92050c9a1921d62701d2091d3a1d7a8ecc75f1eca3a7490452c58b46176a73cc67f0cfa39e28bec28122f935d653e8e8f24f5417e53e8e8f1f1a2a2454f92411f2241fc82f528184ae48d2704c24f04c60912683c9a922a535ae0fd828305894a8e4da92a30ec137ae6f58d6aa10b0cf43ad82d905021d7416290851a0e3f3c704828105b21d7c3ab83bd0d2a0b142dc82eb0e1a07f480092712502323c2cb8d7509aa4b12704c763229e3822683c75b1a0e0a0416c90850eae0cf43ae82e7058a0bac386876123b21c943b1828105b21d7c1de86950b7207ec0fe8d0524d64a043ac8e03197a366482092871e6a4b447c78cd49aeb1d7c93a8757077a1a546ba85632672360c63891daa3b31d741758e8f14fa254c88e8f790eb6341c14082d9133e26b484c90851192356c6b292b9135227147488f7b1f061d7c8a991e31f0a3e343b08757077a0cf417382c50b722d8c17482e30e1a2cd42b184cd1fbe143c2888e511d9a1d648ec8e970be217d40f781fb03fa361475c8e370d5a1a845348af5048a44645448a9f24822b347c8907f25663ec44f08d051baa4a0461b8e45228e30fa7d8c99f136a358c3af87611d3a454c94d8a71150a4adc82a8ad915da45ec9048fb11f662b0c56a8b8d254d30fe3ad829f187e0c3c848919f18563ba28ecc28105b21d7c2668757077a158c7ef869519be042414f91d906264b3c6ba8e450b2e44546ec5085867a1d6c16c82810eba0b148428fcf25964d140fe8d84a68b0cf468382810eb60b643af90850eba3f3c17582e71d2e254c88e8f79133e26b484c896712de4ae44d489c51d223a3c16285b916c629f47bd8f830e1a2cd40f781fb1e4240047fe8fc114d240244f08da31f0e4af47c6911915122a7c92093450d5645ac8498d411c3648a48029057233626dc7fa85ff0bfa2bd42189149087610e44df89d5260a4a6c398872f238a39ec64d8f58a4532b3474b8e8f168a29f44a9911d1ef2267c4d6875f1ef61aac8498d4120ae466c2ff91491b7e36f462d8ab7171a349a9a2c2e905c60b6414087591872071403b8e1f1a621ab471b9004a10b1d74175833d0eb60b6414082c50b721d7c38687610e4a42143ae82eb1d1e29f44a9911d1ef21d6c683828105b2267c4d6909912ce25bc95c89a9138a3a447bd8f830ebe454c8f18f851f1a0b9c3b087251d3a26d474b833d058a16e45b182e905c61c340f781fb03fa3c84534911915122a7c92093450eb2238404d8c391aa24acc6b1922f14e22a1495b90551f262b3487c8ad915da48144f092290d4208dc83b919aa4533a3c53e8b3515ea41fc8bd9229156e0c4c98492d10d5a4a1c68d5085a10a42fc3ac8d150d560f446a090e70cae17fc97950779b7e387a902cd0525994d163b084cd07a215ec6a08e511e614b2e3b181b7217d34660fd8d189e6b1d7c28784cf08f23cd28e2d1f7156e0a040f7900114d229c454292b720aa3e4c5668ac115b22bb47cd8b8d1e7e2b348e28ad521ba4b2a99cd3390ebd32e61de85631fbd4cce808923aa30316e41624d0785021d74683833d23024cca82fd24520bd432635590c89d8b3f1c6c351818eb64d0c5348b6305ce0bac174909915ea168c38689530ebe267c38d91810eb64d0c5b18ec50eb607f48b890010b723a5c5668e8f14fa29a44a9911d1ef23dec4d68f830eb63ff44f08d591f1a426465c934511c235446b292b91352271474892bd22322a2454f92411f221d6486b81c50e362bd42d19205100e3cfc19091c520ee340c04d8fc3230a09146e382631c6e377c790919ea0ef40bc71d928d20ee122c4db92b31ac634ec904922f14e64c5c7d890551f6639ca902d0010b721c6c53485a3240a3a5c5668e8f14fa254c88e8f791ef626b47c18d591f1a26a44e28e91257a44645448a9f24823e443ad8695230a232c2fa921d0bfe17e46af925522924b544db929b1ac629c490493171f6241547d98ac31eb948168178e3b1fba1b946c48f3e9d8b0b6416251818eae232434a83bd2302356c4b392b30cb6359495c89a91abe))) (q (q (ReplayFast.packedGroup 6 0xfec16c8281274a16e40fa81ef1b2e4ea490c939905961d9438686950be217d471b86ad1da636fc873848d0d8e33549468e0f23054ea63b087250ece0cfc3ac92cd0eae0ffc1fd93a505020b649d4848d274d4ea62dc8cd524f248543b253a7a7320b2c38686dca74b0a0419f90bc9d930a546c25045850e0b1278cc209067a3c629b2cac115b63e5c83f8f9f26ca41128edc7591a2a06dc8ed8ec8a5bb4adc96e860515214e8e1e48ded0cad4e868b292e5a5ca2baa720d1010be93fe62538ff89a7f1d9c69f8e40a6fb09f466b8e3526f94b1634a837f0e064b129cfcd7d26d54e768d69248a7371d6c7fd8edca1f707e487d539985ce0a341655397841245ba8f4c1ef23d14d563ab8d7b26aa335a9b9d3730bb14e563b3833d23ed4e4e3ad810d02923baa6a3c5b71a8d4e461bf856908594e3e6cb85f2a71b1ab41008dc69a1b34344bc8f79223a254c4a887ad12f5482e3ac920b0ead4e2e3b383430e654e263b0872906593dbe7b7875a996f32dc3af4e499c921d6a934d2690eb53c467888764a62b185c98a4f619a963d827adc2650d5a371a6a5cd4b1eb54d6e6a5935a9dbf3b7c3ad5025a04a1d6a997d32f0ebd3cee3b38209067a3cfa69dc5b50b720cf411f4e398d4238e2667cccf1a7533fe67f875ca6bb1ad49ae53058c264c12688cd110eb1487690e8762a66b097c99a50378c2e40da974d2e90ec949d693a87649ea73d4c3b2513d98aa44f293cc61524f138563b38e151e7d3f567ea875a9c271d847098f3aa17f345485f4ec19d821d8a82cc1f720b13b2e30b8eca9f8b185c7e24f51a1c63d426a2cd4515c1378e19e81ef1bc54e1e5f58be7214d38b671687649803375c60085f2a15b1c94856538599ce3af29c1c5b926c14bc67e091a6a0330a0480c4c9399264bc29c0c4cb1c7d4dfe129824d233d38e635686ab1c72480a9bec1dd25a14dee8888f289a8b2b8c8b18d449bff3f046ff5371a6e21d7a9bcc75b08f643ba9bbc3ff1a8e0dd462153758eca09540368f28a6e71f6c2ea5371876e3a8268dc14d1a354dbe39283c923354db66818d20a6d70b5c14082c4a6d31d8483284cd1fc14d9e56d8f9720fe3e7c7b88deb1ee639b49b2cb5b169645048bd93639ace2bba731ce630ebd4d8616d82c49e33404491d4f479e8e35fc78c8dad21c63ca27a4cc1f1b3a3d2466b535f8cce19bc3b94d899b123cfa9aec5991e4d40f6051903ca6b73d6c94d53598d42322a89bd1371a61308e5759164983b30746118ddea6af38dc2f6535580de3bca9a9cc1f19ad4d4616c8d68a69f01b4779534d8ec215ec873534b8ece0d0c91d4d238b6a471a914d2290c16348a981c75f1e6e4c0c6ab52479eee1d744b3896f248d4d264d4910b138a423a930c75f0ada498296ac23f1d16463c3ab4fd585b23f527adcd5b1eee25bc95c89ab1eb64b543af534785220a3c80450e196b639b48704d6b85b235aa712c37f0e0612fa8b7c25522dd4c1e173828d1d55379673b9258a1130ed473b51838bfe460a748c75b0eba254c88e8f792132259c4b792b9135e1d7c4cf89a9138a3a4495e91e313c24cac8a992b3211235445ed8bdd0072494c46f4cb79ebe32da88dc9b7223549269248b52a52f1d6403b92969dd73bac3ad4d1d84d2098c8cf525399a63f048eb525583ba3f32739c75911c2435c7494ddd8eae1a546ee4d3b8a323efa8c2c27b05ce0b2a7e1c6ad1b7e10cc3ac809b01ea387a7b4ca691ae943867ba90e11ee60d1c6b04fbd8eca18747de50e384b6438a853c97912f61d748538f68a17f36fc21f8ed29a37055c71f4f5985021d9a8e2c6ab0bd9415e91685eca1470b848515229a0ca18346915093a1261d9a70dc7570d2a0dfc78d53058b6a4c12849c33d23954d1634d9234a08f0cf482352cb856a0ae488f4c25984a0a846118c1d028d30966128c21028d4b6683392d89bb312048814ee98d5a4a2284ecd1521393bc604b8ef09a1f071c6874cf58e4633d2615c2951871398e1da8e62a123426c8e08cd8a5df1c946c092ef25c140fe0d9903e9f673fec6354f6f8cba3dba724ce490ebd30fe6088cd69bab1c9487c52698eae0fd42b48c9f24d1476e1e8876098e341d40cf4edf8ebe120476f8ca51e893e3e240932e9fdf123477350f1a1e23352934c7570ad249a2954c69506fe37ba7b4c15319ad4a8e84d91c11efd3dbe32c8d8106fa3dba96cd2d91da532d68048257049533fe0e28daa9d03105474052fd9b7e4bf292ec757077a37128bfc4d522fd3c466978d811e2149f66bb927ca13b340c6904e658ec207147325247a14a3ec673392b89edf374c71f4f2f9e5e3ce43fd8760a08f07d4823505f879a192a732c761064e04647324ee59352454494d50a59aca42949214d118af6344261cc2eb05853b5e76b8b52a657267c4d4932b0ebd46263ac80ed231148762b184031e293fb64ea91e2a5b735446ad88e125b6232a79ac6e50fea1b8a820d041067a1d9a72ec7610e4a3972990d11926414c963ab83ff26493f867f087609b6315dc79d50418eb60b648204cb999721d7a820cb630eba0bac7478b8d0ec21d7c74e89b512a644747bc899f135a270c4ec8f7b1f021c3482084cd14fa0b9c3b390850eb6426414082c5230236c43ae82eb0ece0a048c082c516c62e343b0875f208242141738f35234235ac0fe8fed1196) (ReplayFast.packedGroup 6 0x457e3ae804d22bd501610b8ed099eb1c2c2bf873119e943868a090e0a4631d948429111191d3e764cf93489dab1d7c38b90c4a2a707140de9152a6af38dc1018dc6a8031d64a0093571da93e2e788875ea70b4e146a24e959d2a2b827c4cf891f164584544540ba816237c6a88f9d256648c2a05d40b11c235447ce92b324613efe4cf93489a0f39443af540b9aba48c4959940b1a0e1d6c7df8d5d280a1d7c4cf89a927f23f027dfc75f1f7e0b64162540ba8161d7c6ae8ee524de1d840ae89e125361d7c4cf816102c62fcc3ad875d1aba4acc0e28ee51352356c8a888c91ba205740b181610eba267c4d481c5009a0bac8054dd19ba245b402485b92016377c386814d240e0e1c8e24dd18ec205846e886a70ec21d7c3ae8d5d1dca341c6e48e37008a481ca0485b90bfe17caa04d40927f937263ad8bf30ec205740b181610ebe1d744f0929b133e35744d491511dca07148058ddf029a481c1c394089ba3361480087610eba35747728dd11b92341c04d93fd067a48d4704825922b1502e6ae9230a8131c342da91c49ed7356c7b54bf397e61d7aa03c3d10d56113a5f9cbf3067a38a43ae4bf397e640043b04bf397e63efc3ae8e291aba500a7dfc3430f664b6a5f9cf9d256648c2667c5fd0bf6333c5f98fbea80b2f745f291a8a51f143c728928ea80707ec0fe91a8a80301341328ed4a7ff16e49c7512f8e4e44ba9fec33d058542e66cb928fa51e42e2683c75b1836341c5ed875d1aba48c49598d511ab6237c4648fc122d944963ae81192249451688c8f8d1512381c8a24d439cba388a772c761136e05744cf89e11dc9341e1498d5d23514ebe3b189e3275e4a6a8d4cd0523523f44683531192de4ae2805cd2113c24a6c8a88c1f1a42402c68f93111a8605b28a8c761136e05bc8a853fba57a478c9d789e0a2a3272c8a853f982ce058c8a9d153235148c63af899f26564a6c918815d13c14df638682c297e32fbc5f88beb06264df2653cc9b194e1b829fbcf2d26bd4fd64e189d8a58329f474792c0a03f1d9c0ae901e9fe70edc7f98e4ea7e738cc80953f18d124fbe1de842ca7db1c9c7ff4e3d9c7a4f5a9f5cfdd1e693a0e78f8e82a51b0e1c94653e9a0223b426f6cded0c994f5e2b193d6a25f340c0bf912ea7cf16649b9522fa45e1d6a9f2cc670be94f8617293e09c5f07d471753e38d4642b29f0c1f505854f7e2b19106a7bb336482183c90a1532763b0857b07a232729edcdad1e65417e38682eb0d6e1a8482f8feb241a366282fc62120bd48de6cc8feaa16b15ec85a501f8ece0c9c70a51bda37a1d9a78fc151098a1d6a6fdccd51bf63c7a8bbce370e1a34829b6d36d22ed3a569af8ae29bbb02bc6ee80b11d5d481e9038e95229136ce34a8db29bbb028c6ee80af0326064480f92190eca3f043af932519be35da80fc0ab0eb245540c881930146377411c87571da24864808875f0eca158c9928695077a407c75b8c8f246e4f662cb91eca7af0edc83553d58e1a0b2a934c75b1ff64a86381848521dd41b6836909b2542429a7b0c3b11e393c163b2831904563c126eec1931bba1d940c89218a6f31d6c2529378a45f0dfc76e50a5a1da267c6b18d5b214a4cac3af922f1ec249bc8a48ce9214d45fe8bf875e9bbb028c0c980ab0eb20b149b090bd05ae1d5c3ad856906fe377434a92a91b6a16747fd926898eb041c63a53d38ebe15847314c47988a311c90686a10bd93f4e3938fd30ecd4f463ff85d2a79f1a2c83253cd890a4e6a9e5ca8525bb4adc96e8a929abf267c3af89bf1abe26dc96d92b2a77b49bc9de50e196963e8487053c98fee3b82660c5ed198217ca9e3c75d009233fa9e2c7590d5634429e1c72723dd3f2e1048fcaa783028c0599014a77f1d5c80a856d077a1fb470d53bd9d3a45243b08ce3240e335a932d34d24ca439a9ddcebb20253bf62408efca7731d9c39387251e8205743b04ecd8792197c32b4c779fc63ffc63b8ecca76f1d8492b857b1ffd4ed675d82c2a7671c9436f53b184d2447a9d7c15d1a0f1d7c4cf8d069b17437c6c553ad867a0a540f782c4a7573af46718d44a7530b6c38682ca9857360430993589f574e943ae4f0da05a365a78fce2326b948c63b089b51d3a48c2606c3450ece082470851138ebe33e472187170e02444a708c7671a0a3842813d02d20a54d5612a935498b7481463cc1fd22d9485e0f79216986f16e4714505985b64c1a8c6c7ff0bad3f2616c9184a74b45543b3833f274a06dc0ae819f1f92069c0d0875707ea46343ac905903fa3f3c7e08d8500ee30dc16c828121820b2c8acc2e305d21dc261bc75904c6480c61b9158a0b31d9c19f82812179441e3af83b7220d4e963b3854722aa1d8439293a5081e0fd42058407225e39741e8875719aa41643558c79274a1d9c3b085470e4a44bc681829502ca3c1a63ccc7919c21d5c0d2876109161c9419f85b91f8207f40b39205033e06fc62d87651aee49e432b86d10cbe3fd262dc21502ce1d5c12a8c5b00da409c6068f1f1e1a30d47d54c79a74a45543b38761081e0fd43ab86ab067e469463c8764a0b30cfc0fa9059207a1d9463c86ad25aa30ac6c253a58ece4e940b381652751383e75d8d48a51b17fc2f953a985020b6419f8fc105894e963b087250a8e14fc8aa8767067e1d640de875f1ffe40b4966875707fe)) (q (ReplayFast.packedGroup 6 0x1adc9b6528f8a224a3a6cdcdcb1b3549165509244a0ab2a8482a4f89953e41528c8d1911f11305e8c88a8aa23344647c451e393ae478a94dc9d72535343668689aca0cf34344d74f7b9a1a3dea7bccf79135938767bc89ae9ac73de47bd50eda1da358a6b2d0ed1355356e6ad8d649eef356c7bb4d519aa23592847c2db0e1a0b32923c703248d42ce3e090b2a1c719d487152ed8a1e4bb29a7cbe3269d32de3e48e289a97352c65b4d198f82346298ac5b5262933b63488ceca8130b5ca044e479c8e1d925f0c16717c144fe89f875ca7af4f5c3ab4edb8e2e3b6a615cc571855476e0de91da9bf3185c6fc4f1387923c4a9abc70d26ad4e36386938ca06f134481b5109989e4422923c4851fba168c38d86c4a3c316ec9aec61f26b943ae2da90eaa5b735e46974ec583de0cf476253cd8eb615849e64e0393c2259c6868761136a380c96d91e1248e423a614d11d2621433e86789e3185226bc8f092bd133e4d2262ed2bd23c1423e84792bc9b9735447bb4c07851a431a903c761136a3a749fa526fa4de4e1c8e0920698533dec4d78f82a11f26bc4e1908e9b771d6447090d71b35380e4da87611ef63e047c18e9d134226b29e4d3c90eb53d3e08a8f4e9ebf3d7c701512194fa2a148904ced8bf6117467651738eb20714a0051b9a3721d6a900c1f52401473e96891cf22e546c66eb87730e1217d2925cc61249542ce80090b29dd7095c0f78242a2371c348a74c81a7ca320289bcd290d5a44da701ce03223540f61a0903c994b1d7c3ad856109023d146528f2a9b0f07bc6c352558aee4da26b4c75b021235a492a8eea990b0cec129824498f731ec6428f30a407119470f518d9b2e463485c540985b60b648e78deea16306d40e390b0a25b119422f9072a22f3edc88b532b808a382a920c56b1e594ace4b38d0d1ef635744d78f831196356c95989ab244e4af47c28f8d24822a7c544919126564a6a723c71b1c8d3b6676c87ef1d85453e16c8eaa99630b6c16b85d8a4b7496c3b352e595723edc972534f8eae40249a752598d6a4964658908aa7cb4f942f64f138776144432f8f129ba31d5c1bf8c829fc71d84266857b1fc5301684c875ca63317fc98c4bfd97fa30146994dc98eba467c77751798eba0134177912497c32f8c5f0834122f1439634a9182a1c7438c34a90e50ead35c636093729dc71c0c8264db18b7207d40f78d970f8236c413d8ee31ae24f549d48e9b1b921d6a6b8cd970be93b8e3b287c104f63b8c86f92189dc73b8c5f081fd0eca35c413d85b903ea365c6e885f31c6e1f048a7912d03fa1d940fd8c0d2812480c3b0514f8ec6453c8d887611b760e1c7fa8cd90db64f5474d875b185236b40368c070ebe1d5c6e0837f0ada34546e58e8c985330a412a8c5c985337d46dc83d10c9936ee3ae876317c2453c0fe87651ae209ec17385b903ea17cc71b87c10eb206f49358dbb180e30246148e1d20ce30d411882691bea0b2c60b90b1044e3d22896c5b903ea1d741738d970be638dc8928759070e0e248968cd8a4071d743e092030b7207d46cb85f3225a33646328c6119c63b8c8a885f517c207f43b28d7119ba09ec0f787c10b724ea474d85d30baa438c888875f1fde33542cc916d2101480e3ad82d9230944b67718be103fa1d946b8827b0b7207d40f78d9722a236c43e08c511fea1b6c9d48e9b0eb644b466e859519aa3b9c3af512da6e63c8c3ab8db900da43da62ed0e323a21d5aa04cee30b7207d46cb85f30f820e1466c8ff5281207d42dc85f319d20e243ac80a718b2317c62e8be103fa1d946b8827b0eba0b9c71b81ef0f8216e49ea93a91d360b4416a85d30baa438c888875f0ac244b471f8ec30cf234549018e2121b2307c131826902aa335c3b8806b1e09502674d875a9dc709ec2dc81f503de365c3ae85f31c6e1f047e090ff1a2a3b8c62e838918be31643ac8ff5037a4ea43b18e9b20721d6c3b294091d8615843af4ee38b7207d40f7827b1b2e36c43e08ee327aa4ea474d875b2176437c6e492190ec942ee77187c10b7207d40f78e9b0eb609ec9d48d971b6242ec6c88cd91e4636040fa8ee303de365c2dc8db121761f0474d875b04f64ea46c88cd91e4617cc71b8fc10db643fc66f8dd122a238d43b287c124e138d668a8e8d1c6a33543238f26a813437c90c4dc99b2e42dc8e38cd90ffa360479150bb9dc61f042dc81f503de09ec6cb85f31c6e3f049d486db21fe337c6e890bb0b9a31847428cd90eca165466a92711c6942ee3e0827b03ea16e40f78ee31b2e17cc71b8fc127521b6c87f8d1519be374485d81ef0f8216e413d8ee32752365c81c87651b9207bc3e085b903ea09ec77193a91b2e174c87190390eca444474d85f31c6e3f0436d90ff19be3744a0483cf19aa16646f98ce318ca45b484082090ecd50263b28d150f82364c8fb8e8c9b9349c43b050bb8ec646c485d87611d1a37cc1e78cd49c6b34543b083cf1d1942063ad8c15210238d47709147054145b618987669dc716e40fa8d970be94f269e48ee2a017365c2f9838518b23fd49d4904c9ba31b642fa51518da617d26d8c6cd0be939968008e64999f1d846678db11bad433e7bc8d0d223a3ddc4b290cf12a137163ab83b71b892fce19e9342988b1d5c2018cf698931d6c6248c450e060ddc9cd53f98e4e3852884cc572211) (ReplayFast.packedGroup 6 0x3afc56c8aed25ce45ec95b9141150a41245388b5316aa479415e86fb27795086999923b0626360a836d2ab20da3592789cdbd1b3e3c4aa0fd32b1aad50761568d20a8370e2493e541998ca318471f4f03a5563c0aa0bcdb90c9943c63ad8ffb21e135b67e78d6ca82b1c947999132a5eb41ec97a4d7f98c635faa09cc6518c23b82a08c8e10882237a986cb45157229f454292b726ca4c345a98b551ed21bf437d8e5f23b1461e98990ff1f81305e60b9186a81f12048dc53ef8d2a4fba7b0cf611ced42ae17390ff1f8231028dbcb5316aa3b5c8db86f9215550369698e92a017165c8724e8d936e26fc3b08fed23c649bc9fec99f25494d9655c93649caf31943ad8ffb1cad46de9248dbd076e11749c85183a04a31948c182db237244448db522fa45e1d6a96bc563133e441c4d4907d264e4b5a646c4fd09f23aa2799c4fb09ee3aa2744c28d1d11415e7119056a7e30dfc9f8522f890a48ba622c28121794fc634484030ac64fc462253d798c631849f75205a13223846e5896f25721d6495e8fed13c226fc19f920525562324749515ba2b64f5a712c4851c4935fe6308d7ea247448c7994bff98c64882610cc211bbd300e354869f26d14cae2be857724fd2fa63ac807501da34c25f5cbeb17d21d646bd809b265544868908ac097f72fec6018d3297f32fe45ff8d32a5cf1d9455b8e9715824b9a922c33d24e14fc607a93f09f171d9466c859d1f1546b68d68dbd08c6492274fcebf1d3e4912781c9bf1c694386191831f0ee1445e7db911715de34f47cd90e09abf27843ae875b213235749558d5f1c693bfe77f91311e061d5c6d6869b0ac63c72683c2810ecd4e4e3ad82d9272545e690389a12691311e17582c2a7df158c9f74cff862648ea9efd3df0ebd4b7e2b08c2722fe33526e0c763068237028aec2db23094eee8aa82409c632f747e88f549c7b38f43ab50ad8d5642b26e8cdd11c61415e34690eaa22f445c97251a38af6468a921c3450502490a916cd850ecd4a060f792809b37435c6cd8e65257a3fb49fd89e1137e4b344a88d64a4b70cf473f51879d7e49148b0d16115093cbe5a29048a13b45b43ad4f319e624274797522f8eb61c0c9174e7f9f8238a2921cfc12179356e6ad924312ce3daa7a5c6ad1e961f241214dc18ec602ac0de8dc09c6b267c3af91e525363a744db92a4a5f74bec56a520da762382a93bc6a119013c3e3768fdd1b020eec78752739dbe403466c8fdd24e54e061be93809b33482485392a49f4b2b647cb907f26c62b549b3917b16a62d547d286fd1c5f45949d58ae8983f1d7402681bd183d4d363ac88df21ea3a4a732d2b91cce35427d2cd4d1f4948de9528e6721d935561e38d54a0f31c0c83c4f0f8eca1c6c787501f879e3faa8afd15f0da6407c2dc81f5246e407c73287630ece07ec0fe8d05067a49ac3ae52378eb20f3491b4e65a03e457c3b386b5050e1d741738e651fd61d7c8a793cd8eb61c0c9e64e659b7e0f3c1e687611cca1d6280fc767067a0a1c81a875c9e0b38748854f259e4a19b43348cd8a2bf1d9c19e915f0eb23c143b386d70daa1b4c35a8287203e4d343b2915f0eb21b54355919aa03f1d8c3af910f0eca407c3b082c31c5e16e46a08d991ca249dc79c510f8d56466a9a6d15f0eb21d9c36b86d504121d7c9a68d8d20020a1c78282c2a2bf1d9c19e8f05050e0b0c3b3833d1e0a0a1c0fd81fd0596457c1938fd1221e46f28afc767067a0a1c78282cb05b6457c3b186d70daa1b4c90686d722be1d8c36a8f2f0ec21d9c71a833d050e3c1416582db03f607bc2dc86d304121d7c87385110a1e39fc6d88eb90d5a3d4498490b90ead48363b285a30ebe3cbc3b081ef03fa07ec2dc833d21ce14442878e511cfe36c42ec8d851d723d428afc75f0ece0a1c36a8f0522be07f40fd8d05241a16e419e86d70da6461c92d82cb245a0c9c887522d8ec23cbc73f90e6a4b71d9c0fe81fb1a0a07d42dc833d1b0a46f492d87611e5e0ab4728922d0be1443e887829b1e85457e3b3833d206a1d72906c767067a07ec0fe8d0524d61d7271ac7671c6a1d8c19f86d70daa1adc3698287226642ec35086131c4648343af8765203e1d848af90df02ce059467d8f390a22415c1c2875d20864eec8ae50578d42365c2fb515f9c6a1d8c3b3833f050e1b5489986d70ebe461c35b90bb241a188c3508f050da63cfc156915f20ad457686a915c9c6b1d7435b86d5226642ec309920d0eca38d468a81c525be1d7a71ac7670da61adc36a8e3519fe3c1435086d7050e44cc7118c471c6e3484156833d1c29311e62385f722f2341c7974cff8ec233fc8bc91331c6e311c7114e358ebe1b5c86f86d51c6a3ce48fe8c8d0d421adc9fe920d1fd63a343b0876719f60cf468a857b0eba3c1436982871cfe39f4161900b1d7607fc026940ca79b0ddc9e6540d9812302c7694e7f9a2a43fc73f8e371ca217c29fec6d521753c9e381848506fa31949e44e358eba071408c8f050da638d436a90ba9c6b3fac69091791c6e311a85dc62122653c16173875ca1b30b7c1625081879e44ca8b6c37f0d1a174a944c24f25113fbe4df8fec9bcb379466a4ef798163bda6a8cd512486259c9915151a02e1d92602cd65255630144a850178b461c6c8fc901698bb358c70e8f83240e31727a4cd631c3a3e0c8858c5ca6db))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c86989b51b6e2cd45c690991d1e2b342b18b45223638d457a8de314d244645f191fb197a2d8c8a78c4505d207f4a018c0d14e2267c4f08a85256e415456c8f9720fe509c29e9049198a330c8f993711b7a2f949b25049968a41243ac8d031832347c75c8fc11bee30241978ed327121ab46788ccf0be941266ef814d1a8a2bb48bd91412092492472c869f27c9509e56c8f9720fe3a742b194271f4a2b045618ab91ed23a5c9048aed254a45ec991914112a641246798c0f19c63c4a5f2d339249935260fa8d4897c71d9c1048db705b20c4c140927117c62f940fd81db1e16383c16792d1187630b469a82e91cd538d693887610af61d643b3828104120c4c869942b0ac638dc2018d6b188a07f4a148c0d1d8139ae9c48e6b066138563b382091c2a3b4418f831126fe38d28f9cc6318ce0dec9f292210d5a47cc7a34c1d983a05246108dce981f396494893e50d5a303a910d11103be4dcaa15cd151c6e1d6c1bf942b0eca1a5491085390a6e317c2528cf3202a4fbc6bb8cab086a1d6404d80f51a6234a46df86ad1eb2312c7f28e771bce466c3298ccd1cf54886a1587650d2a1d6c2b18767244231949eb91b907f611ec8d091151cee402a910d42b0eca1d9c1408695077a1d6c1bf856324423a543ad837f19493a5674a8cdf08f64de48d082db058a16e40fe92c91b0a45fc9978e3ea44350ac3b2876705021a541de875b06fe345471b901527de10d43ac809b01ea34c46948dbf0d5a312c910875b06fe3292910cd8124420b6c37f82c5234216e4119907319da3224730932b1c7d488668a84351c6e1d6404d80f51a521ab46988dbf28561d943b38695077a1d6c1bf856326f239dc8d092c9255248843294e9587fe1d9434a9115245f35dc2cb8f109c7f4ccc3b052218c5a4882a15d42b0ecd34b634885fb0ba5374634d82551ba150ae8e58a7d12ce50446e5896f1cca419c1048b8d28564554201853d0a7e14dc6968af513c229a418991f7242a36dc3b089b5240e4fec8fd8e3f1d1e472c53e89671ef650446e5896f1cca419c7c18a691ab23e3465e857d0aee3a742b1922f05022cd45b1895126461d6c1bf8acd1a2a38dc16d86ff0e0a0b1474a85b928063e44538907f150a4adc82a8ad915da310c8bd914121d22ce48b28ae915aa2b0455c83bd0d2a39ec964919d230637a466c4e3f9d1e472c53e942b0a7e27844b38f7b2822372c4b78e6520ce3e0c104840322aa34b45348d591f1a158c29b922f23ee481c90a93fb23f632f46db87270ec20c4c1408b3515ea0fec5c68b630eb60dfc5668d151c6e4de4a0c90ef1c7e327c88a8e77228e3af46d98df31f222ae467283c90a2241fc75f8f3915b2340c5768ddf22f6346c0a991411cb244347974de98d3e33b2a15d42b0a72317c3ad84a520ae2bd429d89e1171a2d8c10491cb14fa259ca08895126463a3c5668dcb12de399483391a123ee48546f48a690ec226d49038e0327f61c0c2578ddb22ba3a747c691fb166a25eca018b45197a29c44cf8a85254a4adc90490551ed22b0c9414de99a2a1d6c1bf820928560a0418991a123ee1d842bd87591ec238dc2b18db70e4e37a460a857d0aee14ec4f08b8d16c6472c4b394111b9625bc73290671ef650745a28e9d14d2082453e837f1d1e2b342b18ebd282e1a3434a8699133e2bd455c91b71352349c8f58b34a5074d9c9418fa4982b1d6c2b18e37189a338c6338d91282649348b685d32222451c242869b1dfe3054150829f246a30c41609352a83b0b9ca0e542b971a2d8c10491cb14fa259ca08895126461d6c1bf8e8f159a3dec6e5896f1cca419c7c18d150ac638dc9178b3505020c4c8d091f7242a36dc5348761136a481c9fd87271d3a15ec2bb857d1f0e47ec88c8759197a3d84a1582db0dfe1c141628e9503f607f4a018f91181a29c44f08ec1150a4adc82a8ad915da3e6c6219429239e2bd4632918322f646e43489141228e49248248dcf05562d128e7c1fb0eb21c9c59a8d150ac646dca148af522f645048248b4521fe0aac7e08eb9239e373c60481dd183a3b4c69886ad285950ae1048563245e0a048fb87610af61d647b08e8f12ce3deca088dcb12de39948338f83234229a49038f87242a4fec88c91cb14fa47ec65e857d0aee36dc3938313166a2e345b1875b06fe345471b9419193e50aca018a71150a4adc82a941719a2383405390ab168933461bf94170d321a447a88e0d23622d146688db1079237b2a16cd7b22b636c2a14c67d047a08dc85f91329887267c59a875b189e314c240909b194a36f479592a515723c7c9048ac11bbe3da488b82ad1689505e2e985d10bbe365c88883c926de505c77f4e0d8d1a1a5434c8af5236e4d92a15c2090ac650ac1bf85631b9a383462185d11ba232048299111209e184c1e494291dfd50ae1bf879d013633f46e84f618eb60dfc2b185b90b6a0b1491a82db0d3609549bc8f609b3b172c7a885f49bd31d6c2408de91c023b8478f8e211b3a1c3436f54299b7247f28f5d10720994f463468c5927a247aaa13d1551bba3c5271acd1d0489478e6df9238a7fb26dc4df93fd23c5343e19182691a1d3a7e99f8e9ea4df47949378e34a84b1d6421d910ea8470ef42b19333277b0e1c1c4933922fe36046bb8652982f29c460b503b8626267c81d92e7968a2adc59a8acd23f6) (q (ReplayFast.packedGroup 6 0x4adc9534d499b2e1d841408765062608247478af50eb625448e6837f1ff62e3490a8d491b2e1d942b1870b0e1217ac9d4922126e6174c6f98d2d1dfe32b434c8c6318ca41949fb8c8a9a9348f42fa88e10d5a3544833920727f64c343ac93091191393672691baa17b1d6c2b185b31cee11ec72b52a79f2e2b049b2907f26c62b548dd917b22c64a9a986d3231aa22ae453e8a690ec23a744da8f7b1f0235647c68e07166a2d14836932714e2305c54292b726ca36f48dd91c122c64c326afd42b0ec21c947ff902d0502357c6b590bd03fa30326afcd97050208248e6921502ce05947e08c41232a42728e6ce7727064de2956cb451d7a36f49564d078eca341c3b384cd248a1d8284ec70d05d617d2683c765285616d435087670412468468392451b6e472c393902d1ffe365c2fa911b275242728a2c9e12289504607b8e1e9e0726dc78152e79aca399c9554f5582123d527a4cb35159a2adc7bb8d5b1e0a4af47a491191c0e3e4483f89b7168a45149738e59137e4b4c6b24dab9b963c149fe90990eb625446b28e8ca28b3c147a492bd2289334e7e7929719a537760db8ddd033d35b61408d6ca7fb4aac9fe542b9c6e3454a1584cd0ec236aca15853513c250446e5896712de39942668f05257a3d248e6853312a64c8c4db875b21324aac4df8d5f232214c46a4930515ea3a5c5668767067a3a3c5c690df242a47dc80c8ab7202e29a453e8e07166a3e4483f8b6325cd4736a15876709aa135c29985311a920cf434a83bd1cee437c68a85631c6e424c8e6939119e632ac21a82810eb203d404d8d311a5236fc3569239233636848f78ccd1bae08cc7204d49a85613343b08767248a1d9280cc1f5067a40628fbd1a10ecd499e6669266a30b3af4574542b8ece0cf43b3942b230a0b9c146914ea30b461462f8537285647dc2bd87251a921a549eb8ecb1a6e3e9c25582d905024d0c34a9181192e3354254859706fe4d9a6a4c2811a914d9e25885d09a932ae43b291f70e4a2d148c2853b13c250ac62f85370a723a3c56689672822372c4b78e6520ce345471b82d92236352453e8b63268649c46228a69240e317495e8f8d23f6381c75f8ad91f2e2e3490c940314e22a1495b8ac126c62b5464b905715ea45ec680922b22ca2ba45708ae322c608a43388fcd2376377c9b38d03263a2cd264bcc97091a4e9a8fbd1850a76278429b8539285650444b38dcb12de39943b089b71e0a3d2495e91f7260a2bd41408e971d1e2b349a1918714d229f488c91fb197a3e448c38a7d268629a474b8b631d1e311493881fd2002405c8b88ed1166a2e3483f903aa3ef1d949388760a30b1d9ca1582d9230a50ac8fb876505b20a046a491810d2a259ca088dcb12de39948338f7b1c6e446c65c942b23ee1d9480b828122360b641de85631f9e31146b581fd1f8240048b88fd323de3b4468593331e6e0c3c8fc8f67284a345471b844121963ae403b92971bbe34c477d86ad1a06304c91c86df18fe44aa65cc7610af63b2c3928759268631148a78d6b03fa32e410b8d85047208cc66f90bf0c9e33ec6c08385204638ea65ccacd0eca3a5c55b8e8f14fa3e0c9038a691f0e3e347038f910ec22d8c2be85771d3a26d45c69017166a267c4d489bf1fda47ec75f8ad915da3e6c65c84030a7e2bd44f092e699731d9480b8a690ec21c9474e8b8d168a29f459a8e970d2a2adc747856327ae32e48fc90110e2a1c647688dd71e2634142fa89e11d8219ec6934cb98ec20ef42b18f671972410494390fe9a4f2bd469350ff8a2241ca865ce370882347475c9296a3f31d9434a911123f2432a8fbd42b1a2a38dc3b3820923ee0b9c87f8dab051a38843b0814b0af61d646878c071a2a38dc8fb8dab0ec215ec3ac82e70ece307482c8c37051a43fc104868d1c2a07bc11b823d1f824a3c85f8ed31e6230246c44e158ece0a347134c07980e07ec7e08eb91c2a30246988ed3186a475479e831f1c2e0b2a603c2e70ece343c0a7814b051a0824603923505ba093487091d51e7947de3b3828123ee15ec3ac87251d3a3074a158b8d0ece42647478acd12ce3deca088dcb12de39948338f831a2a158c71b8f3b23ee15ec3ac8c1d25161c943b3942b0ac638dc20185b5282a07bc0fa8237047a50a485f9057220e3c6467d8d9727a150568fb85b50d1a1a8460e928b0e4a15f4a158d150ac638dc8808ea91e665054681848b23fa19f4711913f18b20e142fa934326c2321c8894f3b95ea378c5348f3b03ea07ec0fe8a7d133e26a49a48f871f1a2d8c64689b5137e3fb48fd8cbd22363aa468184f30916377c67c814902a20ef49d58e2515723e444a98ebf2646303456c92a513c22bb490492d722f63da46a74f3b988a1d9a646c7671a2a3234800917702fe3cea8fbc767041247dc3b04f199e3234542b186a10b6a48742da868d0e1a4ea49bb910126da3ac47118fc119ba3fa290ec5f527ca17e490e8ccb0e5e390c7f98cf8a43b100c2b1921d24be3ff49fc922519323aa28c3c1f5188d3076a1587670412345471b921524e20a0416c8db70ec215ec3ac8c1d05ce461c7108d25064634846058c0926fe0aa47698dcf1a3a04b48514c1da8561d9c14082d91a9229f44b394111b9625bc732906724e2481c7bd8f83242a4fec7c287610af61d642be85771c6e345460e91810412) (ReplayFast.packedGroup 6 0xba4774909ca02f3cd42018af507ea23843ac8b8d07fe45546838695077a50ac2b18e37038a3a5c8e58a7d1d1e2d8c8d08281248a29a480b93a50502341c1de856324f2411466f828103fa36148bf5045858a0b6c16c9378a4f33cd41fd8e371a0e0a04877837f248a46841fa91550eb207141ff8695077a44546bb859724f2323c96794090bae4ccc82285df0466400476991e31e814e963ad8953274a0b6488d914f27da27848c082e9042a058c03b92971df6368c91d93332182382c356826301720c3c918919f0bea232430a8d771bbe17e48f693e51e9245d49ee517fa66645fa877c5b90b6639dc1628ffb08f60b6c16c90eea39345c48f74f35a8563cd43b091c9068e4aec19f8766a3933cd43b084cd1d3a26d4683869527ae50ac6af8725205a33643b391c914fa45ac61588e115ea4ab634a8d9725c233642ce940916c62cd46e58d631f0241f474b8acd23420a04534918120e6254c6a8899f1c3a26a49a489bf1f0e3fb47c691fb197a3e4483f8b8d255a2b6475f8f89156e4adc90c8a85281629c279acf3522b61d9a650ce331f823f5a8adcd0722b63f143ef83890d2a0ef41408ca121be13548f68d771cee165c93c92cf2812411491d8f4303fa48e48b8843127221d6a650c28122b6472468383bd2856158c65082811a0e456c7e287df23921a541de85632722115c22a843123363684a118723042a4ef49f68719239a46c2650c75b05b2446c9f69181042a368c6a09333221e17e421e8ca12035456e3ac8d070d2a4f5c71b828122b6437c26a84d71a92342c97f809b19a61d6404d82810d2a0ef49c880f51a66382c3568dbf00ee48e47a08d7923de085c11992cf1a5e4fb49b08597090243c2669c75b1e4235ac63c914f27da334c171807724194bfe26a82810d2a0ef42b19325202a4bfc6bb875b0b2e3f3c8eb92cf2675456e14087592392341c71b915b0136414c71b8d070d2a4f5c3ac91c922b6026c2b183bd18960a043ac81c50d2a0ef42b186132842085411a93ed1a524fc43ad4c4b95ea491480b8b35156e2e348d08a69050223846e58a7d1d2e2b345b18e8f168a0dfc9c880f51a66382c3568dbf00ee466c62593ed0e4a1c8c8e68951259235445ff90110e324ee46cf9144a0a71d6c7e78f21188a35ac63c93ed229e40046c28cd300ee0b8c860920ca2b70a043ac83bd0ac640543ad82d91f9e35ac8eb93ed2236460475c8d8500ee4a5c70593330d5a456c99c90529e6b0cf43b351c983ea4722683c767067a1d9ca158d0709ae3cd46af87610e4a40b46cb93e707f60f3c7f08c950b3e0ec42b182812342439c86486bd0d7639127f0cf350ec250ac68384d7079e3f84289850d1abe1c948168d9707f640a48ab876527ce0ec466e85631ec21ab432293091a5635fa7b0d42b1abe1d84392902d1b2e0a0490a91cb1ec20b6488d91810be93d866f18d97041250ac2b1875b1ec20dfc6318ee2a1cf179c9d493729aff35fc66c4f35a4e21d928ebc1fd18f2475c05483811b9a3c729f3c767166a3a3c68384d715721d94a1593e70ec226d46af8e9d22ae1c944b38af5205a2e347bd8f81242a472c53e8b63234229a479a942b1a0e135c1fd876527ce1d8490a91572396468453482811abe1c948168d9720520c4c59a83b119ba158c87382d9223631148c085f51f821ab4322935102124c248888dcf1afe363a873d42b1a0e135c1fd876504122d8c53e89b50ec23a744b38f7b1f021c941e790e71a063f84289850d1abe40b46cb8b8d22ae2bd474783b119ba2ae42b1875b12a23d8488e8c631e2e35446ad88e1119231dc98480df22ed3cd63ac88df070e372c78b896f1cc93c5e75e8acd1c3a3efc7c393fb1f1a47ec7038ebf1f222b6483f92ac98c708246318d7f2722026c97886990d223d440b291b10bea332478b53e7a48a1d929f6cfcf1f823112683c7671a0e4fb43b24d5f8ec21c947ff53eda856158c1408d4927da1ad435b8feb24e2445462f8d5f1d854fb6a1582811a92468410493ed24e236dc3b08727205a365c9f387030d7e1d6c88d8f34a7cf4f9c88d82d91e6a46046b853e7a4d247349f353ed85023524104927127da36da998c1bd041247fc63c81fb2661352686f92189a0f1d9468390df242938f662a8e3c9a0f341c3b352eba0ca384a6efce371a06377a64dcc9b25d5341ea15876523963a3c53e8b63166a341c57a8acd15722d1471b820906260a048d08a691a9245541fa8b8d0eb2238491d92151b6e372c3b089b50e4e358c74e8fff205a3e046cb90bd21320b648a78c451f564604174909d13c21ab44cf8d59048a32147bc8f8d12ce09349038e0712de4af495c91fb28063afc5388a85256e39349b250bd9b2e1d941898281041248ec3b08e9d136a0fd44708dcb1ac63e0490a8b8d14d23a3c53e8b351572158c3ad895106fe354470e920727f63e1c88c91fb1c0e3afc56c8f9720fe4ab44b390bd261a4554140854d02ce05946ff9182a61b278498688c9083e09548c190710ba638e47fd8caf195a4ea47d64d49a34229a4140942b0eca472c7478a7d16c62cd46838af5159a2ae45a285631a9249143b24d498ec226d474e87251ffe40b46af89e11d86259c7bd8f811ab23e347038d4921320b6488d8c45230248f44708b8d242a372c4cf896f1ef24ae4903940327f629c460b8a8515b2))) (q (ReplayFast.packedGroup 6 0x4d74711908119a93a263ab902f0eca09743ac92f325ea1d8471b82df1d121c9477b93ad17e647a40f78209025e0a1c1498ca10e1a32d436e934f01aa377a817d2f30ac21d8497a90df0e36184c81787611d02184c35092f31d1238147ec8cd5070a0b5c7ee828703de0b12817c7030b6a1a1c2d19021205e431474252f394fa232c7bb88e10eae36ec7328e1d240e358c7c192f527f63e143b08e9d136a1d6486b8b6321be38dc3ad8953281642648c8933f0d4216d47478cbd25e61d9455c8ebf013609545c6896727b629cc54292b715822b6c9b18f971df21d843928e2905ce08dc79892b51b613be656691a11ed24b947da8d3d1a0248ac140911b1c324f9477952b59abe42fc67d52f3a5ea4bcc3ad876121be1c6c2d182812236431430992b4a5e729f497a88e111961d5c7bb8dbb1cca387490393fb28164cfc6b18f831f0a46443ad909912a61d8474e89b50eb2435c5b18e3723163a3c65e809b1dee29a49798a710eca2ae45428ef91d7e4adc5608adb26c63e5c5c6896727b63da49728d3d1a023f543ad82d927313f569158fd51a8a2b3499b52f38d4216d43b090df0e36168c34386131d0240bc9ae92f3251644ec982852b1abe365c62c8cd4a5e714bc29686829def1d5c01f82df04ae4eb45f98ef719413f6e86f93d29db71a2c76d53db933e3d8a7dfce1d1f7e4fea77ad2091ed13bce3ab93851d7a03bc241850f1de63bd49ed5027993a409a949d17b171a4a4a977c75b090a158497781ef1c6e3f6c12b809b25023d2c10b8cb71d921c94880936119163aa4a0992f2a5df45ac3ac52518e4a185c1e791c31baa33ec2ef92e09fbb1c947668fdd24a21b842f0848b25dd34fe6c28d3ea347468c3ac52c38eca486418992c3052e4dd297ace3725ea3ccc9398c6718c2424c1c38f270eae1d642d18fcf0d4230ca7e7cfd701360a0416c8fcf22e2446c8c08d87263236742eb5273a5ea496493991030eae4bd47998fbd212638dc7eb828105b245c479093c32182446c8c08ea91a06348492c83890fbe3f14a0d8feb25f23fd41e3910e9a431d640e2809b1bbe3484704814b22b149ce3ad8561090a31248f693d30eb612142b08c4923da1c0c38d8ffb1fd649ca7ded2f522063f643438f330b461c6c3ab8613205e3ef4799820927293ef67de8f070c261a8471b8fd705020b648b88fcf27da35ac6228eab2786402482f8237252d3c1e3ad93cd248f3fac9234d438502446a799d2f5220638dc92c8f330eb2350c6338c611e0e1a846194f07a1263c9c3b0875701363f5c14082d90b46446c8c0931d0bea340c3568f071dd648b48718e3a9a87232c3ab91030ec2259c97a92591e6639cc47087591a861c6c78790931e120a0474b8ab71d1e29f44658f770ec2259c4b78e651c3a1d5c86b92e7244e358c4da8e9d1f02366c7c28f8d1c0e4b344f09327267e3afc7c9909915ea026c5c6911b263a340c7838ec514d2267c53892a524124f2c7b48ac11f6e2b6c577917b1a022d8c9584f098eb615842428e0518923c2466a4f338ec2133472e941a9e1f1d8439284cd0b461c6c34386131d021a847878d2f1abe33ec2458f330dc217847f58c5998b230ca6a1c281243130ce2d186870b6a176c2eb909d0e0647a43ad4f279e4e1d6a798c761099a0f242888f30a5eb48543b2505f8e1a417c97a50bb8e4a0f3c85d4ff19fe23b6c619512194e2448267accf5081e1d846a1857b07a21c9487593b70d161a1438493689e5b157c2bb850d1e594f5e16d9398a207440c9eb92630eb615843818485282646fc93191030eb6121438185611892504c9eb871b1e12457c6f284a5251546fe3b0828d1a2e3d4c8af9246a14b232c3ab90d7136a4292931c28d05ce453a9ebd103051a1d5c9eb828d05ce453a9ebc75b0ac21c0c242941327ae09541048e39090a158493191bf265d4f5e3b083271f9546fe31891bea2070a3490c87649e130ed4784865b22053c261da86171e1145be0fa916e9faf07f47eb4dd9989e315c6ec4f359e6a468434a93d707f6341c14682e7229e1d6c877837f259238dc89285631cae0dfc8ae8db29caf445423d8e57265d43968728597222944963b082e707ea44943ac51f3a6de365a9ebcf352856341c744869527ae47cc683828d05ce42cc80082c2a167341c193828d2166362c7a182150426496c9cc829b1c6142ce683828d1e6a345c1938d790d2a4f5c1de85632166360a8f9c761099a1c946af902d1c524e642dc82db1d093cd63b28d072856082479a8761099a1c946af902d23e645541fa840307f61d646f18c911b9a3d446d84c919b2e0a341738209229e32443ad82ab06fe43bc2e99071231a0b6c88891dea3e73cd4a158761099a1c948168d5f0eca341c173828d1d564f8471485b91b621f7c3ac86a90d4217ac16d84cd0412158c18991f319b2474434c8f5124663e6462f8d371f4e1cdc9c54f358eca42ce683820905ce0a3416183132165341e3b3833d0ece341c79a8403239629f414091a1202e1d842668e9d136a2bd41fa88e12856357c392902d258a1d6c16c914f255a4604820911121c94b16a1590170ec213346af8d071e6a100c392902d1b2e0a048d083f50eb20fec8aa8695077a158c71b837f21de471c96285d720e60b6c888859724960b1488a81fd19be11ec6c28e57187638248a78f2105c6) (q (ReplayFast.packedGroup 6 0x1d843928d5f1e19445e140914ea3831d6c2428e4e999f1c4c38b91b09e733ce43b34e138ec21c946af902d1b613ce69f183470eca0954900809b0ec21c9426682092612469497a91971c723d6c2f98cc90db6394479c8e13079214ac6d88ed589061d8472884cd1daa393c3898ccea7c31d9c14693e0a0631d643b086ab0af613348188dae9fd307bc65b53e3868e19ec398867d0e5e1a0484987610ece4bd439284cd27c63fa42f98dc7198217ec8e08e4b222e0a1c370848b271e0f2492a93a2a22f1d9c97a9005229d3fa63b0875b0ac212146248fe89deb2e3455c8ac1133e2b6c5f38ef5222d392e2f987611982392c802828d1a1e389c9cc823705a60b743b08725099a17cc6e392290db6333c7098f3919e234546df90fca5eb3cd497a53e3a7c61d62975c761099a4baa9cdca7125822b02966c68d2171502e993940b259a27828e0c6e90d96333a9c7c6a10b6a4e3a778c04d03f23bc2806c9510eb640348e08f6324f53b86266875b0e0612142b08d9106fa1664770939b0992374c1e79328a0071d6c1be90029ec71d6486b88e1133e3d8a724c6a3273d392e39284cd0af60f447f18c9d1c964da27aac1611ea94e7e3ac840f1a214c1e14082d9067a4c1c80c8eab188a341c38685b9238946b668390049fb317c42fe85fb0ec2133438c932b1fb1495692a8760a80f0e1c22994069fdf1d844da8e9d1fdd47268e48766a73b4e7422e91ac9fb317c42fe8dc70ec2357c60183c9248d33fe3b3820919fd429e16882e3059531de2bd8c76a597077496582a698e3445480a4d2385ae0b6c691503fa07e31c29e9cd07258d3ece7318fb327a54d567bd8f83133e343294fd2c1253d38c614a8e30a64329a453e8e8f26414ede38682eb276d348e3438d2297cf1d6486b88e11ce648da5f6ca7125813b6e3978edaa66b0b7499a50558afa375a8d9d09b238246ca71ec75707ea314c71e51619f12458482a4bef97de2fb45f3875701364d5286ac8f708ca23d2872c69521ca31a29a0c9cb139a44242949340a48f365c2f84f8f8ac2313c62b8f8e9d7f29f499f8ebe9cf334540de8e78a213273488489caa01b3134627907ca58f4bd43b34ebf9d1e3afa7c2c2e704f6453a97ad2f51f0a4b1c1c38389201a49143b2500da1be4f4c3ad816327d94f4e38d8561090a4f4c8069246a58f3e143b092f50fbe0e1c2bd90df0eae0f443928d5f258e43548b58760a1ab1d94104864d21aa36e46db82f905ea44c414e8eab230242727d8cfb11ab546ce8d990a6a5e71d8474e89b5255626fc911899f25493e163ab87591f0a026c97992f5200246943b2871b21be3f6497992f5200231127ecc75b0ac212149e98703201a3124a0992469f0b4bcc7c292450ec93e1697a92f321be3e143ad84850ac205840b1871b27a63f648068ffb273e1a1c3818e491a453e1697a92f302c64fb2979c75925ea1d5c9798f8505d6411c0fa82fb05853e164658f7711c21d5c6dd8e651c3a481c6b18f8325ea4fec7c287590ec24bcc6f18a6922322bd474e89b521ae2d8c53e8e8f23f632f45f092e517c21d5c97a87590ec24bcc6f18e8f11963ddc4708dbb1cca38749038d631f064fec7c28a69223229f48fd8cbd01362bd44da909924a238dc3ab92f31fae42645f092f50eb21d846f18e8f11963ddc4708dbb1cca38749038d631f064fec7c28a69223229f48fd8cbd01362bd474e89b521ae3a5c4b38e7325ce35bc5388a85256e41545c692b1156e4cc498491a713c21ab42dc9185133e3f6c56152518eca2ae49989309234e3afc4f086ad0b72500c4b3899f14e239cc9528a8525ba2b048c252e58eb625442b084850e063814624941312ce42945388a85256e4154972876121be494492c8cd4a5cb2ae45608acd15b64d8c56a92e51f2e45ec8b28b8d25294ac67478a7d14d247ec65e8a71150a4adc82a8f9321322d8c5608adb15da35ac8bd8d051a02267c4f092b11fb74a9477a4be18eae4bd43ac876125e6378c74788cb1eee23846dd8e651c3a481c6b18f8327f63e14534911914fa47ec65e8af51d3a26d486b8b6317c227847ed82e7051a453a7edc75b12a2158424287031aca3124a09932712ce29c454292b720aa3f6c55c8ac1159a2b6c9b18ad525ca267c7cb917b22ca43b46808d4d24123da47da8b8d1caa2cec7dc91ab270e4e127edcfdb22be38146f24de381363b146f181ef18361d9490d92eea5e7424c97953f382ce4fca979c76125e61584242908111c2232c3ab8f771b7639943ac90d70ec24f6c4b38e7325ce2e348178ab914fa4bd470e920727f63a2453491fb1d1e3afc6b18f831f0a446465e876525e638dc6b78a71150a4adc5608adb26c63e5c12a8fd7159a3fa456a83850eae026c84c87611d3a26d45b190df133e3bcc9528ae91a7a34049158e191ad63ed4682935ca10331247f4535d93c23bd28c2cadb1f2e4d8c5c6876116c645ec14082d91a0248ac9ea8acd22ca4c749f28ad5091646126b7d099136a26fc3b08e9d2446267c95253dba5e612142b0876127b60b9c146902f0eca4bcc3ac8e372732389c09a813102663bbc08a8d6ea7b731247f4c6a11fd12f860b2818d037a2f8492d4fe99c0a1c94711864b079e3fa2972cae925ca4e147b4938727b535be3ab82551fae07ec6b74e89a5e612142b087611d12381439285b51892) (ReplayFast.packedGroup 6 0x39b47b98d6119de3e8c8a08df116894afe3ac809b20f6322c7328db1045208bc95f4c5d9b96354462e8faf1c0e3e5483f81fb0ece48548d4899f14e24b045608ad51f0245ec71787611d3a26d46f891411ee2259c6b093231ee639b45ad90f71672459c8d98c229c5f2d149078fa31ee235847b98e6d16b642a45a98b5516721bf415f8e2e9aeb11ec73b4faf94fa3a3c7c65211a64248426ecc3bd1d9643bc6ec924ca7034e0466c51b395c6458c7da867123663ebc6ba5077a0a2360435690770c9d3b7e3ad8edf0fba329270ccae91c313eee7dd8b589a9b35345a65141a2823e8287bd14116994d3e56d8aee9f2b2b647ca4f8195b22bba6b1cd631f013dee7bd8f809f07358c7c14f7d9efa3e0a7b8cb8d1ee13dd65c68f749ee72e347b94dd184a23742944c799251143968728756a5874b0c3b352dfa5be1d7a9f9c7b327e541b66a8906c9bb315846ec4d6985021d9a9c0d3810eb54cd619c93349f1f3e3c3af5245a48a1d9a76cced90ec52fde0fc8bf69d3f3a7c75f4d659ab635925f3d11d133e3de296ec16702ca39fa93acfc5077649d430a92dea80f15ec1fa94069ccb1d640778045226d36ee4708dcb1b7639944d4932714e22a144da92dd12ce2f9a5f7c481193646e2984d39305b20a04790809b04aa0c4c8d2930917de35a46bd82691f824b2c9a752b58ec21c9495a50c785b23f048634c118eb2026c3b280ed00de387c60890f69c171d647058e1f1c6e3d6a63bc761099a1c9463b4d7b85b209545f78d7b1ad24d3c7e053d3a1324bca938c6ad0d424c22624cdad1d312fb65348beca30f461c19e8766a30f461c1408766a30f461c62492710eb23f2488d93d3273d4eee20793baa73f1aac6e34c49a4e21d643ad8561090a31249cf871b1f8a424c3558feb24b241e46f292691dce4b1c3658dc6a73f4e7c67f8764a5eb1aac2f952718ece0a049cf927125ea3ab463c809b1eaa44046c28f5b1d1634ec3508c470bd93ab6938939f18f2071404d81f525ea3d547e08d8500ee3d34756911b1b8d3ab635686ab1c7202dc7565271a4e249643ad84850ac231248f687031f653d2e3508f4aa4e31d94938939e999317cc8bb85f4a73f4e7c19e8766a73f424c3b0939f0ece332404d939f0ec23ce497685b918894bb6976865f077647747a98e470c323d449b752ed8ec24bd479c92ed1a864c742459246a3bb09541048e3926dd4bb6173828d229d3ce69cf871b1e721d84266875b0ac2121470292590e0633cc6248cd51aee0f3c1da84f10a264bb48e1837d0d521a7c8ee539f8ec21d949cf81f5272e1d642bd8e4927c24e7a724d3d30ece3924689539783ea4e5c3b3539f8eca09543b084cd0e4a1d9c97a82091c724e7c3b282550ece082471c93e31daa4a0479c87610ece4bd42f985fb1b8e1c2c2668f0d0aee333c72885ff0e4a3b6c7f88e4b20aa3c949578ca7050e446a940c761099a1d9c9f192f50eca082412a8e392502371c76a85f30bfe3c3474d8ab91c9e254c88e8d5d1c3a481c84c89670af6238499192ab1fde4c84534940b14e24b045608adb26c6180498793851d1e29f474e89b51ef63e047c38f8d1c0e3e4c5b18af522f62b346808ad515d245945c6922aa73f1d649cf93c51fc632748aa93ff234d4a060f7928105be401c2da85eca7c71d9412a876704124bd43ad8e4f1dab16e42da92349c9f38e46e3870b090a15843b084cd0be617ec7288f0d0aee333c7274f398ec23ce476a87611e721d642bd93e3068e465c0fa93e127a6344c3b3519784aa1d8439284cd1e721d6464e83471b26465c3b08f390eb21aac6c98725099a32747f193e3068e0b9c6d8904f268e0b0a8cbd3d3278a45548cb90309dab1d94664d16b0eb1344e12a8209234a09248aa8d129e73424c1a38761099a3ce43b392f50e36026c39293e319923b549c185a324b2331c9708f390ec24f8c3b3834725ea332476a938322a2232c55b90d715ea14e429e928b206e39dc5b18fb0a5c3357c8168f0d25c23314140937d0d5a3d2c2f28d09263a3a942469088998b1d842668f0d0be617c435686a90d3e1c2475a8cc4998f4f8c79c83470ec213343b392f519923b549c19151119649642d18ab70136435c3928af50b7207f45b18fb11abe40b478692e10be617c4354869f0e1233146638f511dc23b2488d4cc58ec217642eb8cc506e24da497583cf1b513ec67478a7d0ec23a744da89671ef63e045348f7712de3ec470e92071f0e3e3470392590ece4bd474b85390a8215ec29e928b13c22384739903719aa4af497393cd1ff24c84993909912a63e4c53891d9171a4b047b492e2a7071d9c97a809b0e4a095c0f78fc725023d2c30c8ec922024c742f685ef09164e0c82890d918e631b43ad848527913b569f18f39068e1d9c97a828d1daa0d1c7f492809dab3b5492c876122be14e429e928b206e37947c293cc9dab3b543b084cd0e4a40b46af8f0d25c2168c2dc8e130be21aa434f87090db64bac380869320413b569be86ad196e3a2a9bed37d1b8d33263b084cd0ece026c392834704aa082498491971c723d6c2f9919b26de332478684f71b5e14ac76a4f398ece1d849f183470eca09549008f3927a6026c26682092612465c71c938d1eb617cc6648f0d068e4f4c12a82091c72026c8cb85f31ca217ec266852b0aee333c88b91c09e1b)))) (q (q (ReplayFast.packedGroup 6 0x1d843b391a119e647cc76b91dd156e07ec7478a6914fa3a5c4da8e9d11c2372c6b1875916c62bd459a90a512a242647c28c5b168a27846ac89671f1a4c447038e1d1f22481c83f92bd1f3e4c848fa50a5a30e48048e591f30d522d8c74b91dd156e4c3c3b08767234233cc2b085b911c21d642668af5214a4a741de8f351fb217c42ff9302a3eb3dc483191f51bd5412e8258f729daf1a7c35487611dae15dc924529d966a29f47478a69136a1d8474e88e11b96358c6a88e1d240e3e1c7c68e071f2241fc3ac90d71196354c6cd8c05264226fc831917b21ee2ce48b38ad515824b045389223133e43b2852cb3514fa3a3c53489b50ec23a746e58d631aa238749038f871f1a381c7c8907f050217749ea93a912ce42dc81c837f119642946cd8a7126424a728f9d20123964c3c3b08767234233cc2b085b9050213347c7936f0e4a47cc82893e50e161c2431386290d1e419479b51dda402472c3ac91dd0ec148063ac876504aa480462e530fa30e4c3c62082e70e1a300c74b91cb14fa26d43b08e9d11c2372c6b1875921ae026c3928b6315ea2cd43b3828123424694622936114d22adc566875b12a23a3c2b08d511c3a481c7c38f8d1c0e3e4483f932b210e16cc7e194190d5a1aa47a58d09047e375410a821312ce4c8c938864f1d6636047b792ab0e323fbc4df8dd92642232c8318f651ec640348bd922314e64c5c5618fb7232550663b08c03261e461c3b38c450eb646848e587590136310438682e705024d8484385b31f862bd459a8e97159a469455b8a7d1d1e29a44da8e9d11c2372c6b189511aa238749038f871f1a381c7c8907f0ac22d145b191c31b8e4dbc87794191b7a232c7cf8d9b1ee24c845f75193a32643da938c759013636fc1e78e1f1cee02f466f925297df35848e3d06323eb47d47b950878ec21c94995875b210e1ab46848eb51baa471a843c75b0ac21d84392908717de47ca995c75b0ac21d8426684811ffe326c29c91b8a61f472c987875b0ece0a0488d8f850b72300c3b084cd159a4cac57a9187166a300c74b91cb03de3a3c53e8a69136a1d8474e88e11b96358c98789531aa238749038f871f1a1d6c3ac81fb0ece316c4f092bd23f632f47c8907f16c649c455b896726424c8c83193d3253d4cae2fa91f30bf617f4786848b0a564cac65493b2a53f45ec538929f21ed47ce8f985f4a61f4c3c8c38c8b0d5215840f785b918061d6404d87610e4a133430c86491ea233ec61d8ea3205a18b438c87151bad4c3e56691870ece0a049878ab7239607bc7478a6903fa07ec2dc8c031d2e29f44da87611d3a23846e58d630eb2435c5b18af5166a375482e90991f0a446c62d8b4513c2259c6ac93111f1a387470392071f22481483f932120c645ec87b920f16723e8c8b38f7115aa35845608f73258239b45388b5b27a636f473985ff11963cd42f8505d98061d846ea8acd19161a7c35481ef0b721d6404d8725099a254482e854b0a7240dc6af8f0d1ff6454c2cb91c72072364434984ad19b2360483b8f2301ea3cb45fa505d98061d847c789511806461c3b08dd5159a322c3b381ef03fa16e46cb8c3b1b0a337c8a991c70d261d846ea8d970d3e1aa42b087251ede471c81c905d0ffa0df48458cd91e461bc45fa86c72511454e57a9187166a300c74b930f156e472c53e81ef1d1e29a44da87611d3a23846e58d631aa238749038f871f1a381c7c8907f0ece0a042dc875921ae026c3928b6322ba4ea45a285f11c6e3cd44658d9b1aca4c84831917b21ee483c59c8fa322ce3dc456a8d6115823dcc9608e6d14e22d6c8a98e65181d4a262bb92ea987707bc8e58d970d5a1d9c14090a70b721d6404d8e391ea209648e3907105b64ea488882cb0be230ec1748e372511322e3b3828103de16e460191cb0ec24dbc8438c8b223617d47c78d969917300c3b091cb26de1d9c140856103de16e42668c8b1f1e365c2fa85f30e161c249d494191ca6471c31386291cc1322e57a9187166a300c74b8acd261e2adc8e58a7d03de3a3c53489b50ec23a744708dcb1ac625446a88e1d240e3e1c7c68e071f2241fc9b78767050215842dc8725099a2d8c9518c8b0cba196482884811ffe46e42a08ccb0aee259c26189e123624c8c93f92bd0e0a4aac9908dd9264e418c4658a7122f63d8c96090f71ed24c2a6ebc5771bae41c29f2d1c720e64ea49f250878ec21c9426684a5094e14e46bb8d5f20a34dbc6cb8c8120a2421c9ea530f9806472c3ac91dd0ec13f0e2a590371ff541766cb8f6f2072193c1bb905ca3bb07bc2dc87250ece0a048ee92711f1e365c2fa93d5275242dc742862b20a1300e8e58c5c9daf1a7c3b084cd0e4a40b476b8dbd2492300c2638fc31e5931763ac8765159a2ae44708dcb01362d8c57a91870ece468410491a514d207ec0fe899f1c223de44f09207257a4c8462e87590eca2b3455c8a7d230e1d9c74791a114d226d43b08e9d11c2372c6b1809b234a07f410481fb1c2227846ac8f8d1c0e267c7bc9207257a4c847ca82551daa49c41408b63166a3e1488d914f168a17d49f291ad0c02232c9878dbb1cb2259c77a4c5d8eb6254459a8a7d1d1e26d43b08e9d1b96358c0fe8767041207ec70889e11ab23e347038f9520fe48546a88c5d28062b84538929da0c64b048bd8ac1253a43de59a90f72152) (q (ReplayFast.packedGroup 6 0xa048498fc51d2e0b1416d829916a63a3446583bd06fe43bc6d992dea06b3a9c6da8ffb21a13bee8048efa9d1b1d9c14082c505b225446868f7d1d1e29a453e8b63166a356c7b5934913523e1c7468f8d2642381c7c9906320fe45ec8a08f711ac23dcc7368b5b241e40d45a24c2992a230a2815ce5d248a1d928e1d09323861d9a640cc81205642dc9ea51c394fa461c8d08e8f14d223846e58e5d1e4225446a88e1d1f061d6c8e18f051f0e3e344db833d05021d6404d8b6315ea2cd467f8765156e2b3474b8e071f2241fc79f82c505a20b547458cb718820ba45f486ad1e96093c699914b02c2342c81f899f13c226a495e89bf21812fa679f918716c639743ac91a11e421d6c8e188e112a235446e58f0505020cf467f87651d2e2bd459a809b159a29f47478a691c3a3e0c7c38f8d156e381c7c8907f058a3a2c65b8b451882440430c89b7038a435c6e393571e6a2fa44658d531aca36ac4df932120c645ec87b920f16723e8c8b38f7115aa35845608f73258239b45388b5b24de2d4c8dd89e105324ee483d4e8b85aa0b4404d833d159a0a0467f8ab7136e29a457a8b351d16382491d82690532452c4cf8b53135226fc7f6932120c645ec87b914116723dc48b38d6115aa3dcc5608e6d25822d6c538920f1dca36345a24f3fa30e1d6404d833d1cba2b341408cff0eca3a5c8d088e11e4225446a8875b23862adc0e28b6315ea46f45a28f3f0d5a46244cf89a926462ff45fd8bf901de3bb279fd1871cba46f45a281fd0b722bd459a8759067a2b341408cff0eca3a5c53e91a11d1e29a44708dcb1e4225446a88e1d1f061d6c8e18f051f0e3e3455b8e071f2241fc4db81c521ae2d8c79f8d850226267c66489a90bfe17e44df91491fda4c848318f5d22f62b0490792c11f4629c47b892231ac243b47b988cb1cda46b45ad91271cb13cfe8c38e5d237a2d1419e82812002342c0fe81fb15ea2cd43ac809b159a33fc3b28e9714fa46847478a6911c2372c79089511aa238747c1875b23863c147c38f8d156e381c7c8907f16c63f4c91d8f3f2336267c1928dbf13522fac7058f4d20c24a447cf8f711ac23dcc7368b5b241e45ec8319321257a3a344f08d5301823772991cb3514fa3a3c5348dcb1aa238747c18f051f0e3e347038f9120fe4a447cf8f711ac23dcc7368b5b241e45ec83193211d1a259c99150c1a64247949cdd39b1eb9382e18781fb067a0a043ac809b1f8238c4853829b223e4f547054f21867a0a043ac809b27da3c8488d914f214e01dc10a81631c160ba4860911ea3871c9426691a1067a0a043ac809b1cba33fc3b291c31cba0a0419e8cff0eca1d6404d85610e4a13348d081c50b7207ec0fe900126de1ab4354869f231230ec30c8d851baa39947188c751f1e451c66b8d971e8a33a4821837d20721c148324c3b9cba461c140833d19fe1d942b084cd26663a8c7c78c3aa6df16e472e8281067a33fc3b2872523424dbc30c8f8f20a14dbe8cd84f526de13349998f8f1cc2414431493e4a3870b1416d91c30d5a3d2c684823f1d6a08541098f8f1efe49c43278d8106fa37bc69986330c6a44d471851c385020cf41628e5d19fe1d943ac809b0e4a46848cd91c309ea1d942b084cd1f1e3d146ba8f7e9a67084c10a8759013636149298049017a34ca832c6ff20c946f680081fd067a0a0417391bd064e3fdc7a1829b0595397672e833d0ecd39768e58e5d0eb641f43b08725099a480472e875b0d5615ec2dc902722360a043b3507d988a1d9a72ec761240245ac72e92010d5629f43b08e9d136a259c7bd8fe30e4a133464e907d16c62bd48c38b350eca2ae412a8d93209e4eec91a90db013e02848d188df1a2227847578ebd1b7a31046e582c51fca0b9c16c8a69168a341c4a88d591196356c7c68e1d1c0e481c95e93211f2641fc7cf8f711ac22b348e34e5da4021aac3b08e9d136a259c7bd8fe30e4a133464e907d1cba0f442bd8b6315ea461c2dc8db1168a309c7868ff5251a4bd475e8dbd1a0e232c8258d7720d1412e55c87651eee07bc53481fd03f629f459a8767242a303414089e1223635644a88f8d1ab6381c7df9403264229c47c992c120fe2b047cf931b1ee245ec8258d60a61f45347b9520195ea461c59a92011d2e4c3c3b087670eb2026c8f98acd234e2adc8e58a7d23423a3c53489b51d3a23846e58d6305020b1416c89511aa238749038f871f1a381c7c8907f0eb633cc3928b631fb23dfc77386ad1e963b5c684823f042a084c65b9271168a193c7cf89671d663dc49918deb25563dcc7f792109dcf461c987876124021d9c8d091cb0eb2026c8f991a705020b1416c875b1fb23dfc2d9880115ea2cd474b8acd156e29f47478a69136a3a744708dcb1ac625446a88e1d240e3e1c7c68e071f2241fc2b082db16c6470c9b78e7721de3fec246847b1dce232c76e8c6b1b3617146c08dbd19b24c8479190630d9245ec5a2914125313a165ad8deb1d0f39b47b94f7f85b642dc7bf86ad1e96342475a8e871baa40727bfd36f0e4a3dfc742861926113f6690087610ece47cc14082c505b23e3c3ad53098d2e09028f9d1872402472c3b391a10eb247cc3ad89530502453c2dc8e9716c62bd49848f350e1a17c42fc85ff0ec213342b183bd1fb2355a984d309156e2b3494e51f3959a461c90091cb261e) (ReplayFast.packedGroup 6 0x46c46d3851f265a46e2716ce2d0b2e47b47fd52678af2499c9809096a343424c14086a30ec2133419e857b0b6a46843438fe31abe4f92766c7671d9a38c491d8d690502468419e875901363b3479086872126158498a923b0d4235a414091a1067a16d434390930ac21d643f7872f0e6233845ed8cdb17ba2f7c0fe92532202376c1628ea70bea36d472191ed1e8a11ec2408cd51bf2348a670d23b1ad20a0430991a1067a3b3479085b50d0e33846858f4124761cc439786a11ad20a0430991a1067a3b3479085b5212615843939239064a3d5c83d8dbf0cba19648d88da722e64d2c2a1940f1c714d2e91d8d6905020cf4766934b26664234187923b05020cf47668759038a08dc85390fca11b0b148468d22a62b4c146799315216e100c20b8d390c263e3c6ea8e389a7316d42b086a10c261c9c91c8f5720f634e432e86591c720f641ed8c4f090239a47d4920b1a6e17cc6e38cc10e1630047218da719d614c47a250b7a16e2f6c5ee8bdf03fa01249298ddb206942de1408613067a16d43438ce11e8138c6790875a9e8347bc7a0821304763614162829b1c6145ce19e8235047644048b9508d8a3e4232670d245067a158414090df200205847e882c51b0a338485b9333284234bc1da8ffb9ff63b7a766c28124761a843ac8d690c261d8426687251d9a4cd43ad85b501360cf48e5911b229e31142fa9357046e4ad46cb5335a47635a43b086130d421c9476682812126468434385b5067a3e3c9f24e398b6a1a1c35093e4a60349fc98087729ad335a471c875b266a0b641758eaaa66b1d9492287610e4a133499a8e390eb648ec9db914ea66b38e43ad87671e421d9c71c875b0eca4cd48c383130eb24e4c16c923b0d42453c88d833d01360ba49ab8dc70b6a0b1479a909d1af608dc9c092cb1a514e063b084cd1a2a3c3284ad0952701451e8a38e30a6234af49904e679cce4c4287bcb3515aa4d3c8bd90f7241e2ce47d191671ee22b8c6b0867123773dcc8dd914c9e7b43347114deb9ee637aa743cf711d0d35267b98d60a1f71d9c140833f21f6384271cc7650ece0c4c2b0923b041238e420792450502485419e87611fc6352479e87250af644bc64e93b71cfa472c92b938f22ee0e240c78cf520e23b0a71cc7650ece082412a83130ac248ec9228281067a1d846a487251c72304416290b10c42187c7fd87670eb21d94104833d22de095471c8c112476158418991a1248a1d841408d490e4a0b1404d824b1cf20b6c2da876504aa19e433e912920f64ec41168df5226236b48888e991d8d39e6858867f18824d5c30f86210cee09a416d82d905aa0b442da8f3d1cf23c5481290d1181a076c89891fd187a447a858c75901361d9412a824b22de16d489493b1045a37d46d68e99220249da9d8c75904c60b54168809b0eca09549d890b11c3d30463b391870eb21d94104833d22de3a3c12a8e3914fa49143b08e9d11c2372c4da8d630e4a0c4c1408d49234229a45b18561157248ec59a823703f607f46088c0d133e27847bc8d5912ce481c7c692bd1c0e4c8476c84a5094e388c8389057119636ec77a923b0ac21d9c3b2833d0502352476c84a7094a388c12a82091c7249143b087251c2634543b38765248a1d84104825520f64afc6d88c491be93bd65a28acd20f63e548dd8ef4a0af100c82b5071894e129471185b50eca095471c87610e4a19e429c8d5f1e1a17d483893a92222174c898837d1b7244a276cc1fb0eca07f46068767041208dc6088759067a45bc2da82551c7249143b0872501360c4c76c857d0aee3b04397867d1a2a1d6404d8e65182216d4894913320f636fc85f94011c6e1c249c7935f19ce44e466b4ec19d8219fc9ac4e1f8eca195483d91371cca387c81551fda2623ca46d68e991b7247f46df83c91a6238dc6d752d9967243da70fc76500de08bc6fa53598eb21d949ac864b20f636fc70f92d901de40ae71b85f31b2e339c66b8229227148ee91d875b1f0a42644a9902b1d2e470c72e8b6315ea1d9c922833d203246847fe9307156e35ac53e8a6913c2232c7478d5b12ce4acc566916b1d223dac7c893211e0644847ae523ba05648ec30c91c321261aac74b8e5d15ea461c59a8767248a0cf48d08215156e2b348b58d5512ce49f48458cb3251a36f465b90930d5635543b391a1251a36f48b5896726aa0cf49f68951223a26dc7478acd14d2491455b828114fa3a5c5b191bd168a267c68692a30d9e4e7c7fa93411a0e426c9fa88cb26223e1c7b589a91f1a370c95293fd1c0e488c9908f9127354a8e6868e8f159a29a453e92a319024c44884934913523e1c4df8f8d1fda402265bccb7188246b4465899f1d194026703932125273e44831907f25253a1e7438d60a4fb309c1098215067a1aac2b08fc524fa3fec66f8d851f8240246208ddb26ae434291dd1c32056424c8c387672342259c72e8281067a4ccc922923b24ea309c55b86ab1f8a2bd459a8acd22d643bc0fd81fd20023df47e986151aee466c96f8cdf1b7e36b477d8fc09efb45ac4db8acd0ece46844b38281067a267c6868f7d1d1e29a49228ab70d5629f474b8b630b7207ec0fe91bd251a3f4c5a28dbd254649b488493f51f0e3e347038f9120fe3e7c7b88d611ee639b45ad920f22f6418c99092bd1fda27844df8ffd185226a2877c767133e))) (q (q (ReplayFast.packedGroup 6 0x313c9898f4f1aae07f48088d3ea03f3e3c3ad4cfb8ec21c9467d901f249d4d363ae88c91eee259c733899f13513a16742875f0eb61d8c1a092150eca4efc9e0875920b61d72742d34f0eae1d7c3ae8e850ec60cfc7e44e8585021d8c19f82d927aa2d1453e8e8f13c629a44648f7712ce399c70e8f831ab23e3484c91811d0a2cd490a8dc10eca2adc3ac88df269a3a5c70390f5277e4aac4cf8953244e352c7af9341257a29c45f68ebf1ed22b047c9931b1f6e3e6c86e920f1f462b348b58761136e42bc738930515e93d7653e8f5c9d0b48548a84df195ea09f46f89219159a2adc8318ac122f63a12857d18f07ea42ba9a7c33d23961d72950d2a10eb53a1656a8e84a7433edc9d04d679ace4d3a7cacacd1f293a167c9916720fe3a129a2d3452171493e376924e98f71d5c2288c7aa3a70b548e94c7b98f641aa7aecbed1d3d3a1e59a8f9520fe2d145608e86a2c72cd483f8ac122c63d728e9c25323a54ade7bc8f829d0f2b548b1931b1d0d484e5a28b3522c23e54949907f22c539c65a28b351ce2484c5a28b3511921d5c73892b715822b548b38b39169242a473a8b571f762d547dc86fd0df639bc7da5213a56e2d4c9095163968a2b848b18e97210643da9a6c8c9269a1d5a737ce5f1cdd3a7e59a8765156e3a7c5608f9515aa41fc9a7917b25b2483c8b38fa315c22b8c8b18f710ce646ec6b04d4d967235348a08f711ac238ac9874f91966a3e4483f8a6914fa47945388bed150a3e2494992fb281a39629c2c5a30e064aa2969d2d321aa4e128a0ce2b2281419e833910a9d0f45ec9078f9322ce41fc59c8fa316922d747434e85a2822ce47b88d4d1d09386659a8ac115aa437496c920f1c323e8c7da8f7124f635849048f73254a39b49c3931ea5f72cd494990631cb245ec9c38e8f25b24a9495b92faa14345ec99392d917da4282909cb5b1582484c73a4e679cce356a8d0d1a10ec643ec0ae90f2a1f743ec85d916b0ec143ee87d91a11e7a42ec3b1833f215a1d9481e820d041e40cc61c8763067e07e4682905b1ef530e661c82fb20b63dea87dd1a1215a0bac3b1833f0eca31040f990faa06742ec8d08763013242b481e86a3041a40ca7bdc6a320671d8439290329ceb39d47ba50ada17646843b1833f1e7a1d841e890ad0e4a3dec76790bb23423cf43b090ad1ef61c9435583d10c9a45ac3b2820d0ec60cfc86f8cfb050216d4189928d1b7244c488881db1c22336c7288e23213a350486682cb0e161c248218cb10cc64f3a767cecf24ca476c2468e229ef7468479e87611d3a26d485d89671ef61c9435583d122d61d94856820d15721d8c19f8b6314fa2b344f18af5242e47fc68c81fb03fa29a42dc899f12a22f9c6828e8f251a3564903926b24ca3e3495e88df0916381c9908d511d7a3e544d49063264e45ec5f68d0115822b548b392c325b13cf63b1815d21e539463b083d1215a1c947288f3c9eeb3dd46a451db8d5610341c491daa17742ec8d087590ec606f404c8d95067e416c175816705024ed285dd1a10ec60cfc85d52fba4124bec8b350bba3421d8c3ac8099037a42ec65d875b1b2a416c6d28de121be059c8c58761250a1c9476282811b96184c35085b51901372e85d8e97159a23848d08759197625446a887630132416c9d789e31b9638740de899f26924af453e933f1b2a059c6f087610eb636948c590df250a3b145f68f8920c60a048678faf1d763e4457a92f11f8245ec55b91011a022b0456a916716c638a41628f7f0b6e16cc96c8e631b524c72762c7251d8a3f1c6be86131c6644042da9276a50b143c9424f899d1e3e2275dce8f197942ee8d08763067e42ec3ac809920b6059c0de8d951d760bac6d2901327e60bdc17d8ef117ee02fc05d80c31e523c048b48c1f185e30fa85dd1a10eb21d8c04c833f20b606f46ca8167050242ec7e09360a17742ec59a88e123421d6465d89511aa21d8c04c833f20b64ebc55c8dcb1c3a3e749fd8ebf219e46447038acd1f2a06f46ca816722fa29a453892c115822b549a78f9b0502429c5b1876525e216d41898de10ec23a744da90df1b4a267c3ad90d713c64dec5708ae322c641d4732867104520ba46278ce31b224e3c66b91111c6e30929bdc76506262ae486e92d91c323ed41048f6926f643b2732c7610e4a46843b18759037a02645718ebd270a399467d50bb8eb21d948d08cbb0ec6026419f905b037a36540b392f10d4237843b0872521761d6c6d285b523c241bc8d087630eb206f404c8d95067e416c0b3925aa0df41bc945870d23421d8c3ac81bd01320cfc82d81671b2a3f04620528b8bda324c754506f8e0641bc94583771bf543b690488cb21d939963238e64a0eb2b845718225045a41d29bdc0c501824dec72d52d9966a4b62611cab90eca459c6118ae115c6458c7da82291b323da28d0c767067a46843ad82d905023b3491d8d690c2616d434391cb229e35ac162870d210a08f40fe823b18ee44447e88d6d26664f0c9f68c8f25fa443a8d0c33d247635a476686a30b6a424c8d0928d081e4c149228c270d0e3f143098cbf1f1638b414085b5234249143519093251a1a1c3098cbf1f16103c98287310e5e3f24622911b1ad607f411d91c51a823f4c2fe85fb1c86443c64d9267260210c49204e2d8e621cbc2b086131c5a12042b0865d0cb2) (ReplayFast.packedGroup 6 0x3af48e58e8f14fa278c53488c91eee267c95b8d591f1a1d7c0ae8f79240e4af48fd8cbd1a9a25446ad93af17da29c48b08f930eae437c3b0875b0ada441459a8b631d3a26d43d98ab91582359c7cd875d12ce38a47b58b45159a38626a6c7670ec63a140b2816724854e866b3917b1f2a3e6c9d08d4ca20b0edc88252cd8b6a4b328a1cac11f3e4c6c8a18f709a9b353496c51cb8ece0cf48e5875c9ee33dc47368f75068e37aaa03c7030eae15a41bf8e8521be0fd42bd940718f632748264e858ece1d7c74290f5269a1d5c34683430cfa48543b283bd24ba4fa43ad534da69a1d741408d5f168a1d5c3af8e85068633dc87a91cb1d1e29f45b188c91eee259c7338e1d1f062bd46278c531b7a158c53492190eca2adc8a8899f159a3a5c59a93491f0e3e34703931125264c8495e91f120223b7c10a93eca69b1d741408d5f168a3a141a18cf723962bd46278c531b7a48649a64d5f8eae1d7c742834319ee43d46af83271f961d94992901e9abf0d0c3b084cd1abe14e429e942b1a8e407a808d0111da142d6266850f091642d275bc2810eae1a342b18765077a4c9480a8eb70c2631a43ad901d245e3c4416c8c8922223f7a861d0c3190533de67b90f50ebe48543b293250eae1a541de8e850502158c1a1875d247e3a1487a855113c21d744648f7712ce399c3af83430eae158c67b92150eca424c8c7854507ea152c34a87591a2e47bc83392bd136e2d1455b8a7d1d1e38747c18a691ab23e3470388e108062bd45669405133e26a44df8d8121aa3a4c91b929b16c63d726c0c75f1d0a0d0c3ab90f50ac633dc3ae8281242a1d94849918f0a8a0fd42a586950eb2345c8f789b711923ddc4b38e67133e26a44df8a6914fa15444f09067257a47ec5a28ab71d1e38747c18d591f1a381c470840315ea2b3474b94051b0231548a48b631f2148fe80a923f18d241ac3ad92db245e360464482d91a0e38f489193d505964fb43ac8f5b02764bda8f7c759038a1d5c90a87650d2a0ef4140872523de085c10990f91b020dec78d91b518de44dc02491711b0a451c79551ef8eae1d9434a83bd23de4ccc0c08ea31e6e360427a837b24723c6c35692029a2f1d7490a876505020c9c96d8d1702324f1c17391c91af23f9c6288eef22ba425267bc76121ea1d7c90a8765264a1d5c34a83bd1d0a0a042b183430eba424c67b9215156e29a44da88c91eee1d7c3b08e9d1ac61d744b38e671c3a481c7c38e85068643d414090931d1e29f47c68e07099a1d5ca0284030a7a15441fa8af513c2238495e9321180a1d5c87a840315ea501459a9215156e29a44da88c91eee1d7c3b08e9d1ac61d744b38e671c3a481c7c38e8506861d948498e8f14fa3e347038e970aa2278495e93211f2641fc1fa88e11f922d8c3ad8951159a3dac831906d21413016392902d1b0243547498c05264e2fb45b18acd1d0d33de80a8cf718d241ac3ad8d8105b2322463e9181219a3a141a18fc8a19b341c392911b219a17c46bb85c925d150163ab875f242a454290fc28722014c462a78b6313c24c449494d818eca360434a83bd203a336490f94049907320c8078cd8a1eb43d43af875b0ec63a141a192150eca4efc9e0875920b61d72909cacd242543d63ae90f51d0a0d0c93550f58eae43d43468e8506861d7c3ac867d242a1d941de93bf27d3485416c8281188a0b2c11d93e9246143d687a8dc10eb943d657a876313c63a141a1875f14d223247bb87570eb2237c87a8b63242a37f43b28ab714fa4efc747915112a6356c6b28e1d244e3e0c7c392bd1f1a381c3ae896721323e149ad8b45159a3d7296dc76504fa0c9c68b92daa023404499c4e85867a3a12917c76509aa48bc8f6521fa022487a742c757242a1d9434a875f077a0a047428563225a16e42d982c505b60b648f3512d8eae1d7c3ae8e85225a2d144648f7712ce399c70e8f83269e48543b2930515ea454459a8e97156e0a042b18e8f14fa29a47f78c4f18a6315c8848dbd159a2d8c4cf89a926923e1c7c68e0725264c847f689bf136e122c7c7932f0eb6328c88d93b29fdf1d5c3af875d1d0a44b468388c91eee259c7338e1d1f064d3c90a8765260a2bd474b9151156e0a047478a7d14d23fbc5b18df1159a267c91183bd0502158c26692c91d42375410b9332a447313462a8e3d13524d244db91491cbe23847c389bf1fda3a4c91b8f8d2642488c7038f9317da458a7f7d34f225a1d5c3af875d1d0a341c90a8765264a0a043b08725242a1d949648511079243346bb8dd4a3cf50249bc911523cd4d364648f770eba259c7338e1d1f061d5c3af9151166a1d9474b8ab71d1e29f453492071f0e3e347038acd16c64a4c990934d1fdd4c1620193049be31d5c6cb924d275217c2964cd97249a4ea42f8512d8eba3a143af92150eca4c94140875705ce407c89685b9058544b69a78e8511923ddc3ae89671cce38747c187570ebe48548a88b350eca3a5c34a83bd156e0a042b18e8f14fa29a45b18fc90eb625441bf925d202a4efc70d912d1ed64b2447088f520da489c7c38f8d1c0e37c41938d171af244f48ae924c9be31d844da8fef1d3a133439289bf264237c45f69327244627847b2853f205a424280fd2150eca1a541de8281203e1d841938d171e8635e496793d92671407e90a8765077a158c266901f18ae)) (q (ReplayFast.packedGroup 6 0x46843b3833d1d0a07bc9b551a18eba46843b34e859d0a0cf43b34e858eae3a143af8d4d23961d9c1408cff20021d94162869505b60b64a04875b26f2165c63851cb8eae1d7c6a6856323963a1486f87610ece36dc3b28eb70eba3f24942875a9d6f3adc57a87670eae1d7c6db91510502472c6a6833d16c62cd43b087651d963a5c1de8ab71d3a23247bb89b51ac6158c7428a690eba259c7338e1d22f23efc7c391192642381c7c9907f1f921d6c4a890151c364efc7b588e120da4b745a28e77205a15f429f853d13c233cc993939d17da450a816c75f0ec21c9474290df205a472c78687571a9a1d7496e8d070ece36dc3b28fc90eb60dfc1de86950ac6379c83985f1207243948d7870b0e0a12349754e778b7239dc16282db26f14b763ab8e850ebe472c6a687671b6e1d948a8875d1f9225443ad93bf11c223244b38f6b20da2cd475b8af51d2e2adc7bb87611d3a399c7df932114d226d46b18e1d22f23e1c88c8e071f2641fc19e8b6325ba27849938bed15824c6c8bd92d922ce2b3456a4fc985020cf41de87610ac6437c7e482d92236341c8c08dc70be21a7c2ff85f90bfa507c7864eb78eae1d7c6db87671a9a100c75b4db78ece0cf43ab8d4d0ebe1d746db8d070ece0a0410487610ac631dc3ad837f254216e42d985b7058a0b6c9bc8cd5222a0ec49e28ed51e394a863ab8c770eb60dfc4a8875d1b6e4a8459a8b450ece0a043b087251a9a1d7c5b18dc5189e314c85a84811b7a1d64470936123963a3c534875f0ec23a744648f77136a358c3ae89671cce38748bc8f871d0a1d9c7df911914fa47ec65e8f6b21364bcc5f68a7122c23e543ab8d4d0ac6437c0fe81fb133e4a1468292a5157227849048ac11ed2359c7db8f9b1f3e3dc45ad920f21ba4cf49698f6c9b8b1d5c6a6875f0eba36dc6838c770eb6371457a8b6312ce23244a88f6b06fe4a8459a91cb0ece08241408e8f14d21d8474e8f77136a358c7338e1d22f23e1c7428fbf223229f48fd8cbd200a500c0fe81fb133e29c45f68d0522c227847ca8c551b2e17c49d4937918453b5634d8ed4a6c34d848808c9b279131564cf87610e4a472c7478a690ebe3a744648f77136a358c7338e1d22f23e1c74287671f7e446453e91fb197a1d5c6a6856321be315471e902d26e2397c47085770afa48dc74992090be617c47b4869f0e122b0c93f8ab9274137166a691cb0ebe37149c750058eae0dfc3af8d4d0ac60b0c9b09005271a430c8cc92d51ba131de3ae8db725422cd43ab8d4d0ebe341c3b382810ec2472c7478a691d3a23247bb89b51ac6259c7338e1d22f23e1c7428fbf223229f48fd8cbd21be0b6488d918118ee17c46e388e10bfe3c3435086a90aee2bd45b18c452486500c4f08a7117da45847498c531b7a484a749c99f239617f42fc85fb1d1e29a43af87611d3a23247bb89b51ac6399c70e91791f0e3a143b38fbf223229f48fd8cbd0eae35342b190df1b2e397c9b88e93246e49fc9048ab91ed22b049d052a18eae35343af8d070ece0a0410487610ac63a1486f92a10ece0a048e587571a9a1d8416c911b23024c742f8848b27be365a950c75b25420dfc70284a719f64e142dc85b31cee0b0c88a83b1271a33f478e53858eae1d6c9c287030ebe12141bf8d4d0ece0c4c10487610ac63a1486f91051dc642e46cb900324423d1a6dbc75d05ce36dc2dc8c409b6f472c7478a690ebe1d8474e88c91eee26d46b1875d12ce399c70e91791f0e3a143b38fbf223229f48fd8cbd1a9a1d5c86f8281041236dc15682ab27ae3494191931325ba27844cf89a9264e2fb453891611f2a2d8c4a88f6b0eb60dfc17387250ac645749bc8c231ffe122c7008d151d063bf2611cacd23961d7c3b08e9d136a35343ab90c315ea308c992924d1aee3752611cb3515722b046b38ad51f3645ec61192d8a1871d5c3af8d4d0ac61a3420190c2a6271d74173828105b24c4c88d8bf12302373c0fd8c7702121d648638eb91dde30247e6812d23a6372468e9410a7af1d5c6a68767041236dc156875d05ce1d84392875f0ac63a1486f8fc927ae30dc3ad940706fe12143ac93c91dde441478f84cb1dc542e61fa87590412158c86f8d9721724b349b9869b083644442cc911519be11fc7e08d73213d4b369669344a487059c0b292429a9b1d7c74287630ece05743b08d4d02ca059c3d987570eba39fc74287630ece05940b392429cff1d6c1bf856d09161c943ad8fc11cfe376c70086df243e1b826a6c75d0eae472c3b18e850ece1ecc1408d4d1b2e059c0b28fc124861d6c3af815d13c623247bb899f1ef2481c95e8e8f14fa29a495b8d591f1a25446ad93af22da2bd45f68b6323f632f47148b45213a46541048acd22a23a7a84ec7631d0a1d9c3d987570ebe472c0ae876113c623247bb899f1ef2481c95e8e8f14fa29a495b8d591f1a0a046a6816502ce490c7e089511ab64ebc88082c505b638a41618d970eb645b457a872523f62fb453891610ada2d8c65e909d0bde16cc743875b0ada3aa495084851926504c1d893eb0d764982743ce870d2a0ef4954859d24963362743cab9159a3a1a8b6c6a10b6a45b484785f49a9b1d8c74287670ebe05746a6875b21be1d5c1db87610a223984140816502ce1ecc7e08c4d0d2a0b14a04862d1ba9313674287630ece059c0b28fc1189a) (ReplayFast.packedGroup 0 0xebe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404800080a040000040000000000000000820084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404800080a040000040000000000000000820084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404800080a040000040000000000000000820084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 101, 107, 174, 198, 205, 207, 215, 231, 234, 242] 0x404800080a040000040000000000000000820084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 99 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 34) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
