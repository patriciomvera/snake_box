import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344668c9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xca18c22825) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd65a5348)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb6d66234)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b826)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619c31843) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10d197) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xced96242)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x116a2b)) (.fork (leaf 0x1d21c434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac728e3)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e27c4781f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbfd782ee)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7)) (.fork (leaf 0x10d18f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf75e725a)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c619c32863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe5dc4250)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xea1b432825) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1be2844f88f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12589a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x126645274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbbd702de)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744680d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219431845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1722844c889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d439865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12a824)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce19c31847) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b924c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6604c)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234466851)) (.fork (leaf 0xd619c32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x105133) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21a433865) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c124e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1a432825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4b88f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd85a9248)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b435865) (leaf 0x124e42274))) (.fork (.fork (leaf 0x103145) (leaf 0xb8d6a236)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xf15db256)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31823) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd0d9a244)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc3686b) (leaf 0x138840))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e80c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5602c)) (.fork (leaf 0x12223c46889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf95eb25a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469893)) (.fork (leaf 0x1c61ac32863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744a815) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x121892)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc6a8d3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe6dc638a)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ca1d432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbdd742e6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf55e3258)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1b432863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd4da2246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4d62234)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c436831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f80e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234466851)) (.fork (leaf 0x1021842e851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a8a5)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124898)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744688b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf05d9256)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c69893)) (.fork (leaf 0x1c61ac33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x115197) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122814)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac738e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b23542c855)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e42c839) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x107147) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4e01c)) (.fork (leaf 0x11318f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf85e925a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431843) (leaf 0x1308b0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19222424809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcbd9031e)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5388)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b859)) (.fork (leaf 0xda19422825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2844f81f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b846))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbcd722e2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc78881)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1b432863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xda19416825)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d632c5586b)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce39471863)) (.fork (leaf 0x1d61b43582b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11a804)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x108a0f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x72064)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10114b) (leaf 0xc9d8c240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0xd219c32829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10817b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128820)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ca1a432845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2844f897) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x125643484))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf25dd256)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422644a889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61b435863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3945a875)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeadce252)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1cc32863)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc2d7e23c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12e8ac)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619431823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcdd94242)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe75c738c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb215c2a853)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d88a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d82a)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63857)) (.fork (leaf 0xea19431825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102139) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0x106151) (leaf 0xd5da4246)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639471863)) (.fork (leaf 0x1d61ec35863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee5d53a8)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x610a212422843084)) (.fork (leaf 0x12e25449883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2781f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a625c49883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394568a5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf24e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ca19431845) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x124818)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x10ea1b)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12b8a6)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619c31823) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe15c0f817)) (.fork (leaf 0x114197) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239464869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcf597242)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x129822)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c6985b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be27c4781f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12681c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13c848))) (.fork (.fork (leaf 0x104147) (leaf 0xc05792f0)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x87)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf7de825a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac32863) (leaf 0x130830))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcb58f240)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c668cb)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1ca1d436865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xea1942a845)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbc5712e0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x19a2b44680d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf3de0258)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35462895)) (.fork (leaf 0xd219431825) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22844c889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12a8a4)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6704e)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233448851)) (.fork (leaf 0xe619c32863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x120890)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3546689d)) (.fork (leaf 0xd219c32849) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xd219422825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd8daa248)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21b43582d) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb956b236)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x19a2744888d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61cc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b22644b889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ce1a433847) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xde19c2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e82c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635469853)) (.fork (leaf 0xe619431843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2644b893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xcd593242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe75c7250)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca19422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d80a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf5de4258)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b857)) (.fork (leaf 0xea19431845) (leaf 0x132834))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd55a3246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5563234)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d5254)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021c428831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11f88e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x11620c05803)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2ec568ab)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc037e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1a432845) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd7da8248)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb8569236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2744688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf0dda256)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c69853)) (.fork (leaf 0xe619c31843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee15c1b817)) (.fork (leaf 0x1422644b889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x122894)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738e3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc157b2f4)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4f01e)) (.fork (leaf 0x11518f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf8dea25a)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd619431823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x121812)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe6dc6250)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ca1b432845) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21bc3584f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc70881)) (.fork (leaf 0x10e18d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf4de2258)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xda19431845) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d439855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd45a1246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4561234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021c436869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x73066)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf03de)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xce19431823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x12222408809)) (.fork (leaf 0x16a25449815) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a433865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394668c5)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1288a0)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xea1b432845) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2844f88f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xba56d236)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12c828)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd259d338)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61b43582b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb836e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac33863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x13a2540e815)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xce595242)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1141df)) (.fork (leaf 0x1d21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728e3)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da394668ad)) (.fork (leaf 0x106a0b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d8aa)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd5da4346)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6565234)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1d439863) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f82e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a43b486df0a2d146e3d287f28a33279443f863c8a2f27a42e789550dd914564f5816509be0fb2289c34b0e161a9c3514511933a260a287c34b0d4e1b6c351450d87360e5c196450b8732151c1c5450983a227aa283c99712c22722282c9f9132626bc27f45038ede1ddc5024501933a267c1b844ff931227e227ec8cb119a0c7227dc64113c913e632289e48233045c08c832c89ef0d341a4830889eb01ec07b44e79ce23a02201c4031985138e2018cc089af100c65f44c9880632f2262c40319750d8e1b18bda89730d8c5ec44af86c62f5a254c36317a912861b18bd2874b0e945e6449b874a2f2a24cc3a5179112561d28bc688f30e945e243ad875a2eba23bc3ad175911d61d68baa88d30eb45d44461875a2e9a22dc00b173d0ec61d88b4c889f0ec45a5444d87622d22225c3b1168d0e861d08b2c87530ea458e444387522c6a1d5c3ab161d0e061d58b0c86db2bfc1b6838115e110be1b68aec885b278c2ee442b93c6176a214c9e7011e109e1fd8108883f0d5c184441d93e6137420dc2dd063d104e34086831409102e1a1860d10321812203c10d13cd101666a8cd705bf0b7c4f94403996e000465c43f597621ad45d943ed839a27aa1f3c9e7021200bc08743e593d601444f943db919e234418e43d5964a2c9c1e2c61913d90eb65d1834b17490e965e08bc302cf059c4f543a3976228dc5d9439f97ba2f7c1bdc19913d50d8e5e7835117a10d865c78b8d16c628c45b2400b96a2002c1d783b117120d8459e8b4d16ba002c1d883a117120d845c58b7116e62d8c5b28b5916960f1459d436196f62de45998a251669002e1ea83db07622d3c1d78b41075a2cc41d48b23074a0d8c1bd839f07460d840058e7f1cfa2aca005c00b15810d861b08ace87470e8c56c439f873e2b9a1bdc37b15ed0d8e1b18b06874b0e9458a43db96a22d821eac3b1075e0e845ba8b7716c62d945a88b5d169a2cfc1e2cb2d164a287c593436d86da2b6c19a8adc86db0db456f43b196860d3c5a243af87420eb459743a1875e0ec41d0838106da2c045818afb15de2bc45758adf04022b721d8c3ab16210ebe1d48b1e875b0eb41d583a516250eb61d48b2087572c240018b0a87532c5c1a18b18874b0d8c1d08b0486c70dec1b18af486f70e7c1bd8ae4873f0e8c1cf8ad687470e8c1d28e7d1cf62ac21d2c00b157d0e8e1b08acc87430d8c1c08af286c70dec1b18ae286f70e7c1bd8ad4873f0e7c1d08e7b1cf22aba1d0c00b15790e7e1b08aca87030d8c1b68ae086c70dec1b18ad286f70dec1c08e791cee2ab21c0c00b15750dee1b08ac886db0d8c568836d06f639d47398aa886f7002c55b436d86c22b121b1c36306da39dc73a8aaa86db002c55c4363958e0d864f08ac28017277455a4009801229e4005435f801229dc005435d801229d4005435b801229cc00543558012299c0054007801229440054005800a28540034351800a284c003434f800a28440034003800a283c003400180022834001434b8002282c00143438002282400143358002281c001433193c6277c500432d93c227744ff431d93be278c4fe430993ba27844fd4307939e002a17cc9cd00150bde4e5800a85eb271c00542f3937a002a178c96b00150bbe454800a85db229c00542eb9146002a174c7c7000d0b9e3e1800685cb1f0400342e38f36000a170c79900050b663cb800285971e4400542c98f1e002a163c6d5000d0af63698006856f1b3c00342b58d9a001a159c6cb000d0ac63628006855f1b0c00342ad8d3a000a155c69b00050aa63188006854b18bc00342a38c5a001a150c627000d0a7e2fe8002853b17ec00342998bf2001a14bc5f7000d0a462fa800684eb17cc003424f8be2001a126c5ef000d087e2f58006840b17a400342038b76000a100c5b7000507fe00385b5000907ee00385b3000907c600385b10009072e00385af0009072600385ad0009071e00385ab0009071600185a90001070600185a5000106be00185a30001069e00185a100010696001859f0001068e2ca800882f7163c00441798aca00220bbc563001105d627d800882e713dc0044171880a00220b7c2f9000905b617b800482d70bd4002416985e600120acc2ed00090556175800482870ba40024141856e000209fc2b5000104f6159800082770ac40004139855e000209bc2ad000104d61558000825f0aa40004125854a002208ec2a30011046e0bd8004820f05e4002410382ee0012074c1710009034e0b78004819705b400240a582d60012051c169000902860a18000813f0504000409d827e000204dc13d0001026609d8000812f04e40004095826a0002049c0a500090226051800480ef02840024073813e0012038c09d000901be04d800480db0264002406b812e0012033c09500090196049800480c701cc000406180e2000202fc06f00010176036800080b7019c002405980ca001202bc063000901560308004808f017c002404580ba001201cc05b000900c602c8004805f015c002402d80aa0012015c031000100a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a8647089f48d3f1bac4f4469d8de627a234dc7f113e11a6637689e88d2f238c4fa46838fe627c2340c35f139119f63fb89f086530ca44f9431f863e27ca33dc98913f119be4c089f88cdb1d544f7466b8e4e27b2334c8d913e9199e4c589f88cb7261c4fc4659930627e2085c10b13cd042608489e684d709ac4f7426d84da27ba32bc66b13cd192e1a186048c9319bc4f346458cce279a321c66d13cd174e33489e68b371d444f744978e9a27ba248c0090b3511d624884971405113654987f6807f00fc4f885d313d10eae23a844d172e2e645c78b8d06c2190c2268b9706c22e345c78b990cf22dec5bf8b6916a20eaa321c9e5023e2de45bf8b6916a20eaa226c44d0c8619142268b5107562dac5a9844b0bce0f5422183810bee10bc5748a1915d519162268b6516d22d441d5464396c62da45a883aa836f06dc4f4464185fe0c14184463b93ee15644fb816508b518de06080bd061118d64f287630c2e13ea319c9eb0326057c1f6454d93ca173c2a6463190ce2a4c436462f93d6056c0ed81d68c5b279c149804b021118ae20b8308821f043c4f34629927e2a5449b45f78bee2bf2298c5311c89189e2988e42889b11345c243d587aa2ca22f3c5e7166d18963fa89f08c47387c4b38e2088030a3420086650215188643f803710d21f4c18e461f800a0cb230ccc9d051a326a30acc71189e315a307c00106821782306c559010e0882301c2290442120c03585b283ab07544f5460182c227aa2ffc997132628122fec08f0bf7156411045f989ca061426345c38faa17243f9429b8db61b8c18e428d851a170c14d89ea8b871e1c4f3428d851a27ba2c1c9ef04ee160a192c32513e516fe37286e7063911fe23f89f688b713ac2e143af866a16fa1d6c0a1027e0c221d2c819102a0c72089c9e7080e288c08943a387320e5450143a19a520ce4695436390d62a5c433400b874617e41b183a507522efc1d6800b16a20e845ac845b06c22db2005c45b06c20ebc5b88b8700162e822fcc39f17d10e8e5fe8bfb0bf22fac1d18bec8bf30ea45dd849b097211de1cf8be6875311dc2fc844d170e0ea41d78b728bf32e742268b8316f22dec5cd8b8f14662e32226c3a916de2d441d5c36d16a90ea61b683a116b50db622685f90bf60ea41d585f706d917ee1ea8b2a8bf3179c59c45f793e627ac57d805315f117d66548007195517ce671800519c917c667887db19e517be6d683fd1b5d17b670a85a71c2d14c62988e410b7638fa298c53113e9113e730835f1cc50ec673480091cd50ebe1d08b5f0762179c1d78b3c8743113c2f683d5074117b62f38b3a87ab2c9459383d500fe27921cfcbdd073e27bc3748bde8bd727b44cd86b30e4d17a60ae81db03a9179e5998091166907464f887d310fe171c3f941cd93d6073405281d08bc70d3c19645e185aa0bfc15c45df8e5a27b22eec9f505d20b9446e45db82ce024411045d9810e0cb22ebcc6118c61cf44f645d593f2260454c8988883f0d4c20f45c593f226e4461898082ab0e1c0aa838c884f279c1f2842713e5170e16e847a8b7b1bbc4f4437b86f61b844f745bb935a27b22dcc673066116de32189e48b6b058c11045b38916123419645b1816202d418445af8996134450145ad93e60ff419441799006202c1984177800a05e40bb82fa8543279c33482a10ccd099e1338271149e1d622d5c8db13e916a66fa89111bed104649b85a90b56104449b45ab926e23244fb45a9917a27d22d3c95713e116964fb82d30916168e2428a3b08fd168641788668473318411c8c628b3f1bf43808a048b3b27ac4f9856709ca14d418f81cd0286149e052832c8a3f20bc28f4035806a27e228ec7cd063900de41680368647391c2ae8e48806f1f344344035806e008c0138055006a16744f489f112aa27ac4f9851d064627dc27987d10a4d16764f5803500aa009c01185668b3320bc434457f8ed21d3a01ac9f1006a27942bf89f28b2b28e40e94593922624645024591918e231418e458f8f9e1fca2c6c32313e5162e60c8c2e8b0f19d433b8560822304444f342e393e20b6417187f28b07099c4f7458193d6075c51d85088aff0ff41f7887f0a5515e636c86a90d450d6e714835b1c5515de52482668aeb35e41ce8d7a8ae737d46fb891f12420cc22b6c9e70526044a086c9e7144204322b5cd4d1ac115966dc83551b7515467258564856314fc15885508ad31d4c4f7456793e61394191435d86ba39522b2c35d1ca5158e485890914090ff61fe89f28ac326d44d78a048aab1f443f94551920627da2a7c9f105ce0ba43f8454d93ca1da431f454993d21da42a642c5858a15222a6c6df0565152e4da878513a115263d889f4856727a437782b30dd914fe29f89e88a8727dc47f8aa71205150636f893e85630ac44f4453f857a0adc375453786ea294c1bb453593d6139428445339bea123c6fb45319c7e14f4720435d9c9e0d7472842b1855e0ac4375452f90fe2264295452d8e221c3c18e452b8fa221aa15ac82b056914a631e89e48a4f230c4a042b590520c720ebc1d713d50aa615482b5066114963ba89ec8a4726c44db8a0488c7118c5298464846331841188c628a4327943b4851884d309a44f7426584ca27ba240c48114b2120a28fc82d063914764f9832714ae0c8a193c32713e509be13789ee8a2f) (ReplayFast.packedGroup 6 0x1ff60b086c08ff727943b186710c2221fc27d47a38c6e1e8a3fcc9f50d2e1a843d686b106610b9e35082e70b551fde439887d0ac51fd63d386d68fe71d8436f87588fe302e42dd41eb8aba19ba0f2c1e503d614323f7c1f702891fb6486890f0661106620c840913ea1fa64cd86588fbb0f144f247cb851a0a1c365422b8452289c115459593d6165428447c98a7a19623e3c6df129e250a315c4150c551f16142829514051f0e3d987a900fa14da3e0c0910c3a0e2a3dfc03b016e060c01947bd82a206f23ddc2bf05711ede1468287092d1ed63c1875b0d951ece0ed81df0a191ec613b82810d951eae0af86c0836b06d451e81b68f53076c0ef832c8f470fcc1e845bb850e09dc0c082708b47168c4fb453d8b7614f44fa47a193f2266445b86588f3f22fc460831c8eef22044f845078aea361a1afc87d06be1ddc28340ff93ca03fc50e80f88f3b37546f5473d9baa379a264cdc91b4a1322396cd7f1b211cae6aa8d6e8e5335546b447279a5e3512202c4051a311c966828d188beb341468f45f18bea17c2391cc6718f51c866338c808e3330fc6294717987e3162250c4a1185d0e7e1cf8c0a8e2b2fc460546b7873e301230ccbf1180918162f9872d1b2517ce2f9872b1b0117ce26287291ad5131626287271aad131624a87251a8d125622186191a61110e20285f31a3510162028443092a13146664405880a341a221c5ed08861c8c64945ed8bca1c8463e45e58b121c6463445898b121c5c62a45898b121c54620458989421adc61844a188f2128460d4479873e11e4603439f88c20e7c5f9457987fa227203ac343016201ec0fc80748abf20ac30483430e1a1874302453186962304387857889cf25a42f242098abe082211ec58904790db61b6873c87ab0db45bf83d50bda2e52230c36d08c2139c5c0435b86b614c239ac35b0e691cbe39787348f3737cc70247999be238123cbcdf31c051e566f88e028f27373c6f047919b9e377a3c7cd9d09c51e366bb8d8c8f1335d46c647879aee362a3c0cd751b151dfe6a68d628eaf353c6b047559a4a34ea3a9cd271a751d466938d3c8e9f12bc6884403990e100a3a6cc8908051d1662f8c728e8330dc625400b8016309a39fc00b18491cf65bf846086db1cf41b68b568e7b2d4c5b543b19cb20ec225cce570761126e72c8e5c88ef395c72e43a98752303a217c3a91819002e1d4800b18210eae2178bf487531cf423b84b909360eac1d48bbc8e7b10bc5fc4739885e2fda1d8ce5b07610d76726835c8a6338f429847359c7614c2313ce390c4d1cc671b862686b7384c1ad472f9c220d6a2fbce0f0bed17be70685f68bcf38242f344e39b56138a26bcda909ad15966d385650bde36ca2b2c5651b7d1cb66be872b9ace1ca66a987279a861c9669686199a2e17ce2028d02895f334c25744a999a212a224ccccf093117c66658494880b13142f885f31992101466c45f38be6339a2f8c5f119e9100e64c840288d3325c234444b992a112a2facc910885131639184c50bea323c30c8c9e8beb17d4656472398f21c86632871998a21c5e61e8715985a1ade60b84a1980611e61cf8bee88c32e4c1ea439f8bda0e7c2508479176a2e44230439f873e2f822f6cb7d09cf2d4c5b3438195d60e02227cae907010ec627383b1089e399a1d8c3b11cdd139e27385ed089e39922f6c3b11cd90d6e1ad8e270bda38721adc35b1c6117de2fb8e250bda386a2fbc35b1c5d179e2f38e230bda38622f3c35b1c59138e27185ef1b6d138e2b28dc289af135c2f78db489af15946e044c9899217bc6d844c98aca36f2257c4af0992101467044c98be633ba257c5f119f912a625484af080a337a257c5f319d912a62f88cfa89331264254840519b912a62f98cea893317c467c4495892a12642028cda893317cc67444958be233da201c403092a186465344958bea32d2234c4e308d2186465244698bea32ca225c4d708961864651444b8bea32c2221c4c90886186465044438bea32ba217c42f095e0eac5dc8498885f0e7c5f243d587aa12a424a8469176d0f561cf8be28703112c2f383d508860e0421785f6884b1adc4f64419884a27dc20c88b513e905161a5819302be0512389c35f139113b649f84ed13e5178600085e08e030d2c207814b02891bf63a689ee8df70d0c04680748deb0d0c03d834500e91bce1a5819102c20512004c00913a1152e004854a8a9f0a343c4444d85ce27c4174844d0a9d1bc61c68a59071d05f60338089071504461a8848d02ba076c0a8817c821b0434088446388c627d2053c34f014d11ee23d89f68ddf1cac4f646ed8e5e27b2375c0070f251b8637a89e88daf00043cf46d591ba27d2369c90713ed1b4648089f68b2f0d7c2cb40fb81f62792367c63d13c91b3631f89e48d971d4c4f746c98e9e27ba15cc00105711b1e1aa88aa8d8b1fec4f846c38ff227c222fc45f13e91b061a581448d7f0d0c03a40f581ea279207fc0ff13c903de07b89e481f303e44f240fd81fa2792019c3350065074e0e989ea85f7001417d446788ce27d222ec45d13e9119623289f48d7711f44fb4485890a27da241c48313ed1ae61a8817c839f073c4f541bf837e27a20dcc1b913d101a60018068836b06d44f441bb837627a20dec1bd13d11a8e1a586a2854f001c1534321864227ca354c8df13e9))) (q (ReplayFast.packedGroup 6 0x1fd63e687f4922727d418e879f1225025604a814493ff0a4c1f649fb8b5a18c2290c9e50b9e1482022c057008a06ea3b3c6cb051a075a0a6c9ed029a052c4fd40f993ca1d843b389e9007a03e24fec03103a927ee335899b13e91096047810a880f101c033810882a7054c21289f4821f043c1f381550659278e2ae867a8a4b14942f5410f93ce045c042810e93c303dc03780f893bf0cfc05c83ef123127761fd808f070d16e633885b881d306dc07481b893b721fc43549d982de0cb24ebc9e90d66253c34c46f5811a1bd2029c05313e5220e1b0846112622de2424c36f14ba0dc23c7c9eb02ba076c0e943ab87ea30044f589e917da22941d58c091839113e22788488c47220c3c744c98c46220c26445e7889e179a2b2c8830ac91ce61fa87388be322142f84499910a12622f2c3f50702179464044a9910a12a23a7c8850e9d10be1fa842e93ab0fd41d5439f87020fd41cf43a987ea0ea2262c381110a0fd42628d6888870fd44428381088510161c083f5110a10122c4c3f50702162224ac38107ea221424a8d448d6f0e041fa86b68bdb0fd41c085ec93a70e041fa85e518f512861fa8381094111e61fa838108f111861fa838108c10d861fa838106c11d0600587408e5f113c397435b889e0d6a39ac44f0e6917de22785f68bdf113c2f747938c461e4a3c8c6230f21135e44184d689c7220c6cf84e293a3188c6e549cf8c4637324e6c88d0d01272e0b186c0939306dc02381bc938f06440ca8308938b0314063862a938727bc1368a2f04dd067e0cf81a10611252e30a8c3b188525164a2894b1409217642e86668e6f1cec39b8330938327a413b818d036d207e07e8a1701f5207640e881f063926fe26f816107d926f619f89bb8a1a14da4dbc3d90a6d26ce5c7867917190f566a8857507a926c62ac8165044526b645787ed0d4126a64f78197134b0a1c13649a38eea1a624d0c38107ea3004250499f8fa6264643b8868931727ac143898982ca07524c3c70703fa0a1c13749859a2a34e44c1cd1d19fe34224c0c6231106374c4fa8d151a16347469c8d4b1aba35c46c38d9909ae37346ed897d1bae372c2b28d951b0635b46ac8d4912ff34d467f872492fb113c6f788c10f361cd42f7897b86ba25c6398855112e125e64aa8850893f244424f89f692eb0ff418f496f89ca13cc3e888b1929a250239fc76113d9002e1fa873f11622ffc425896f001522c6217800a909722945f546239b8a1ffc6e343f59762188c5d88bb310960fd44f6484b82a627a2311c9f5084a2eca227c62313ee212c4f5438193e20e0445889e50ba2113a442c88513e1220e6d18da1110625ce44789e492e3397c1d8496f87560ea24b6c18d12d71374263496993ca02d413b803b01ed24964fb82dd0087137423d4035808600d4019445b88b627da491c92512460cc2277c4ef09be24ea4b3c3df07c2280a4b0c197033224e23dec1db0f79255e3bb83d910d1254e453881b065925261fe8895072124f627784df128124c65c7811f171924b602789f292330f641e849138f4e16aa483c0b910d1241616e83ef0721240e45b898c920300ec01948ff93ea27c419887f90f5a0ba436243c5878a185c1bb483d93ca19cc2e5883d11fb2a0436648eb8cea19dc50248e993e220044a386c4907b20f44f248e3878a185c29b48e1806a010401948df93ca1dd42e7852891bb24cc337471392a21c4a46dc2bf11ad0b9631282e50d05062e2e885cf0066062c4f448d993d6013c4f584eb02ca06541f648d785ae0ae246ac94d13e9234e4fa82c10b5625344f8488f911e27c2465c47b09060b4c464c10706590cbe197832c90b327bc1438858918337fc70085331bc637a245ecde91bf507be60981ef182912364fb815d091a120245acc010c3122ce29d859687ab35641b6cd6d1b050d861b6836107a922c6227803f07011be660986f9182922ae4f48181114522a607d804501ed229e03e839b0a6d229660981e318290e9e6bc83a71af5228e4f4832d0f5200f441348a193ce023c084489d88ee12e244dc9551271226616d847a912713bc4f5488986060bf4184488783ee07e41844885998a0b1466348839b420f8c6d1413198c21cdc631412d971e2e34096813106592206351831c90f30adc2ef487593ce0a3c084486f9aba216e6b88d8690b3065c1324857809e1efa42ac6ab063909d634c82750d39214e4a489531409214614d8938909f376c426cded1bfd212e70f84ef1c41212639785ef06ba1cc423b85510971122624489f689b325544f4448989121364241469f93ca27c42e586250d3e0a6454085b68b9b182432545bd8b560adc34b426b93de099451f826a853b1734312829d0b7921164f8894d0f5e0a4634182910d8920f62e586730b6d20ee4fa894d115a02da41cc4cf0bf1187630e864a906f279444585cf13ca185c3ba86ce9067279c061828902111a7e14c82910d990a9633582a50bbd0a5e4f286710c2213ea05bc9f50fda1fe2059c0b3016e0c22038c087044601dc03880fc849f27d435087ed049e0a5c34f4225844a28e411348318f8a0752415c843070d20a64a38940904f27a40dc8a35037d206e161839706f1206624b8a870d9520562e383ae8313062418448138122023c322480f8dba1b6418e480b8b920eba401c40f081a0c223ffc8d313f1) (q (ReplayFast.packedGroup 6 0x2c162ff865896072a34333498f931e23aa580c87f10e12bfe4fa830902962bf64fa88030b66118a052c04f13e5028e05280a3037909964f7828704c92bee4f2803d01fd2be61fe894900da292a57bc165090d2bd60ae89ea95e7014c1f6406d872201b41c3455b8ab619ea578c51f069626b23abcd091a462bbc3a88d4b0eae35743c08d7114f6361c3ca8aa3109e113a577cd23130914464fc88170a2129fe4f3805110e928ae3b18758935322ec543492193ce0144089476b933627b224ec49d093e0cb239bc73713d91bfe4f789a91456216234ecc130dfe3052098c13113d90af66368c3b0e3109d613a82bd0d39123e6fd8dfd0b52374c39e43a19bea37dc490848e865f34a469583a1065d1b863708a7f0d39054e0a989ec8ebb1d743b58a0495db0a2411380cb044120c6418861895d713742434ae985120882021c04313ed28964fb81651449144e0b3851295cf1f4443b886895cb1c2c386831c82f334a40bc8d2a95c727cc2758051063d2b863e8899095bf13ac4f94add868e19ba56dc53d0cf51a464f58287032e1452345c68b0d2215ca56ccc8d0502322a1d4c3a91802302254fcd41068e34fa247cdf5091e37da279c4f313e522063cf88808cd319a454f85aa933314f44cc83748d0b27cc167839102d60c9a33fc67f0d0a0cc256bc53d0cf52b560188ad3805a06fa50ac3d9142913d64f28309016613d236ac9f50daa2a3c3504ad193d606141f647098e1227b2567c1e103ba280a566c8b70a5a2632305c60b0c952a264a08a89126d2b2e4fb845b09d60b7453486ba8f4b00bc02b81ce8aef27bc05c827704d327bc2bb8268874b1e941d286d6959300044434ac78a3e219a562c81513e12a4e1f283ec83db0a8c54941e783ce07b42864ac3904622544334851929e21423a2c745189e316a560c9f5133616aa55fc347067e18c255ec877102e21c255dc7d912712a5e4f6899b05490a8e36682a30d9d273e0088015083e0b541f7838690632de45a883608f2734a4695880913e10a6614c824d0c851e464f58399072a1ecc41846038c0627da133c2670d91188e311879289c7138c3c9449989c61e42225c44b093110be2178c2087530ea46114793939e1e4a508c9cf1bb918162b28d7f1b2d12be264888507020fd430244a9895222142578d1293a312a4687477d895234322b2c56513a1135e6cd84d68ef3031454b44f389e627aa140c77913da1df414089e48ef327a43bc89ec9197232c4fb459d94221672548c1c9152126b632083090c5628d246dc9ad13e90d2617e834911b5293e40b8a0a937f031c05a8a4e81f31d8c07c4095813602523dec7bd13d123560c989be858327c416082bf11aa1b12469c2bf11a52ae638389f88f6b1ed44f74ab78e0e27b23ddc40d05b61eea2e1c5c313e102ae02580aa904b209430e47f5905a1fd2247c4a7091d290620a8341057e178240cca4113dd1ff621187fc86af07e406283570df511f640c89ee828727dc0a1816d08f91b6638186a70db21a8a38ac7390e29241619f8904956b1f643eb831c956726e43334a5f93ce0a3c52f4ab192aa0b92557c7af129a1a0a556c99d0cb52aae210842306112aa638386589547366426b4a91952227d20cac1951533013c0194a97818e0c22549c2e506612a463f686b10da92a1e35586a2949b29344fa45c18b820eba541c0c50d7d2a0605d80bf061129ee311879092e31f444f840ab8156060c4804333866625c4501405380a627aa53ccd8314ef27446ca856494eb304c2cf8c1494e7048c33c89e694e3279427d8a7b0b6d296652c840094df21fc4f842bd857a0cc2536c01f003a2e3c5c6812d024627944d989e694cf14cc2b989f692e334a44b88d2a866734ac694833313e50cde1998337140525c619b89f28e5b1cb4264479d9bb237bc4be879b1ba21cbc3ce835d1c0225c2532ca0309b6078428449718bde25c2531c7d70b7d14763e9851c94c3374c6eb4a5f80a2042a52cc05113d5295e4f581971451295637288c7126d294608f868f13c9293e50489e49107220c5a8836116f62de44d980ad16c61182441c9e516ca2d44441481f903e2792526c6b3129e16aa525c16b0659268e4f485cf1345290e4f28b651105213e4e7884e8bd317a44f5448393ea266c34b4239847208c4501415988f6056424148219042209418e4a4184da28ac1324a3f83fa19ba51cc823112a18c251bc9f3064a29542c64a3585aa0d043dd4a3393ca1dd45174991902e2642518c3090b6200ca517c9e510fe173c366491f902e21ec43445b58ab216d245fcc610e6e318a35ac9e904ee06e20fac87f13e107ce0f981f51405054e0a986b513d102a605480ab0611123e24784a513ee0cb448f88be945b273c6ed4a2989ca0fb24aec76512ba1a024fec9eb09be27f44df4a2593ee137c23d449d893a24444fb4a2385862862510c1091452042a3fec1930ff9053e4f6814b029e27a43b0866a943f0e3452a838a858b0b144f84a1d837a27242934a1986f228741b949fb82da27ea506c1af034a28344f74a158eee21a2509c9e7011e0e32503c9eb140e28464f989eb009213942c6805b0a69283e3b189ec8fbb1d8c30b86ce80ff01fc3ee4a0d8ec2203c3644a0b8e0e26744c648bf80060cc23dcc7b90dad1fd645f87f4941321fc4344a0780a21672500c76313d9) (ReplayFast.packedGroup 6 0x1ff401f80ad13ce1c0415d894d0ab222dc4f987c104a2250c08382dd13d623540b0802d124a143447c8add1291041e1a58251160e224c1d7405793ce27c402b894d116e2b0c26e82dd12d60a6445b8ac309ba0b744ba85ad005a0adc57a810701a6075215bcaf9068e04dc4f6429990ce168455f882d0b7e114c4a187fd053200b40238580853327c44a688b705ba14341bb8a1f13320b14048837d0d2e19f415b88ed089a0a642428331069e127220ec16313f90d962ac80b9015a279c56189f30f82137438082dd05760944123825f01ae1ddc434886b13e20d1c417882d07fa25344a4806d0b7e0e5c1b287fd065a183c2d8834b0a3e107425986250642014c018880b037118964f8833900b618942e481b8883b0ff42d680390839235e0d481d4912727ac02988d48ffb13744f5815d15d6041c0ea47c1857627e445b86390f8224e43a586e70dca2d4a3e0c94d13e11e864a786df12711c862d381b88e030aec12d89f90e0227e43ff82bb0e4220bc09b89ec8e4300044fc8b49057616fc39087d113e11c8606589f08e0316c43b589f101321ff44f54639933627b2306c49d0d7518064fc88170f4116d622483e30696058446a831d03aa27f402983af007e18e407a807d0ab2232a2a9c559144915163558ac08893224c26f8936857727cc15d825f048e094412d80b9015a02c405a89f501ae11244f8447f967e2d4435b858b1096128210ac0930429112616e877713ce1f44434886b068e0f841ef89f9006e20bc23f81a711a22bc44bc89e9104e11244f5447f93ce200c1a389f9105e16fc16e851f08fe1f445a589ad13d605843808af3101627a223fc47f105e1f444bc88c30c7627aa23fc9e9104e27ac224c7b3129215142a98ace857727e415d80b1016a27d4401825b04a2097c22489f100fa27cc16e85b513d2052c37989ea889302e415d80d1016202d405689e704a2091c12f85b105b601fc4fa880313e22b8403e85b513d2209c4f589ed0e0e0d0416d80010f521ecc40d853d08921b9c37285bf0a3e15643004449891627b438387d10ab2059457b847f09be1122300c7c10c9516d63e886df12aa27ac277855902ca262c57b83ed006216ca15dc9f5057602c405a880304b6094412f82bf0b6227c42da89f28bd300fc1d745b593f21f444fa82dd0bd21b7c06489550b6a180446189390ab2021c57589fd0b6517a64fa89e902961bcc4f542bb857616c405c80b5016227cc00089f5100627e42f48347102e20bc46b85e106e216fc4f687db0a7a1c1c22480c88bd327d440185e913f22b844f845e9909227b455c88790191121e390844a8893230c0f388f9126d0aee4fc89f304be096c05c80b1016a27d440182bb15c227c215dc2dd13ea21244f58559139613ac2248af6819318ec4f5405795c227e2017c9f900ae0d1c15d89eb00ae0d042d8816113e613ac16e825f04a200bc05a80b104b6200c306855901910aee4fa88b7026e27b20bec5a7127104de4fc899b155103262d9848680af02e44fc805715c227c202bc0b913f2097c128802f13d6015c06780c9015a279c12d853706ee0dd44fa853d16aa27d445b8559058a27c43e88a39129a2c8c49e82db026e0aec0be832d093a17a25aac5b113e227e41be81530ffb1f444fc88b706961ff4065874b0dce2d4e28f86588bd30574243437d95c214dc1bb89f5058a22dc4a685aa842b0ff444a838882df0d1c40b83768197253445b893880af2d4c2f480b50162094412f86df01961ffc4018b4913ea253c276802f00ae1432065cb530ab2022412d825104be05bc1be821513d600bc065848709d627ca0b7c22102ca27aa065c16f02360cb202bc10301960752017c02f00ae16025a9c25b04a2115c4f54b4f87f212425a6c60f0b612d2e26f89ea88af0594115445388a6115c1b845e984a2097c2f4802f00ae16022f4c9e90bd214325a4c423084216c22f4c9eb0bd213ac4f94b47916e22c257acaf5090d2ab64fc881715592d1662e861491f70aa427c48f391f623cc27f41e793f2230c33d41e583ca079c1d1487993f214f43e48aa70cb513e627d8a7d09f10b1e16388789687061c4f542a98cd60aa43774b4182961eaa59fcc2903fa30aa4a5cc4f18b6252a59eca2d1bd92cee28683728ee727d44868696831f23ac3b98a2e8313063c0c44b398e4617c203ac08d068a01d2135c9ef05122a041354b378e521cb21c7c38f144e0e4259ac7db102a27c2599cc610466318a598c70713de02e40c08277130d2cbe4f78289018609aa596c9e914da04b43d48b2b82a206ea521cb8f171a1a243438a048e130c7441086d688c32d442308a42857b311462b82bc83fb07f438489ee95d3023c5744b298efa3482593c7cf0faa0c72592c309011a0e1a591c9f5129a1a5a590c7030e0a0c72230c46106c226cc5bd4afb93e2171c3e9887f0d8514b629682648fbf1f7c3f086ce8d471b94351405980b22bea58fc08f16252c762258c6b18fd2c6e1a083089633040c1964b17813a088258aca771bad2c4e1c38a5d07112c0e581866e96230f5453b4b0f82a606da586c14b08bd2c2e01681ba9613058c380456595b215941fa8885070217cc6cb444b95b2112a257cad9095d17c656c85f088d32b64234474d95b21d32201cad90805110e56c8442880b2b64202449595b21252583c0b9158d)))) (q (q (ReplayFast.packedGroup 6 0x1cac42642139bb237a470085ef06b60d741d882130bce37ec6fe85331ba21cf2392ccff0be9179630284d70bc917d62fa83651a2a1c921d2c7cd038a0e92352c8c70e061a92254c74d0951100e20184a88ad71d343a7449b88061d3a1aec35d093511de1ae847685830b042b54b7d8582357a217c2c11ab90ce6217833887530ea419c4469990a11a2192cc1f06491bce37989e491f723ec4f2452d83fa14b24dfc3350a3e26fa045c08b13cd0a0e14189e48aa7154c4fb4a9183e22a421c9c39b0ab20cfc1f7808705ba0e4a5b4c7ff0f910c2e3ed830a840f07f410344f989f227923e9c7d310290d262068348890312044fb4095813a02523ddc3410f7510b6029842c8857014c21545f196d217c25bbc5bf164e24ea426cd871b0621325abcb8f171a2d5c0964b758e2216fa31cc6391bed2dce4b5832296e30a0413b86c88b83087c2e04183830605fc1844485890a17c24b5c96b1be9245e48b8df692ff29ec6c3897e8107279c539808296df088403582288b13313c15e44c994221322225c58908951f763ee89e496db1b0c54a869a8f17139c3c5479d912a24722ebcc6118c6175c3ce444f9bc627dc4fa8dd10b52113a5b5c44d0e2d2da661d848496cf1f4444a887086fb17bc1be486f858221bc551436d86da135a5b0c1bd142e06ea391c281104d0eae1d5832486cb34d41b245e59bae28442f2466d851a19b211cc9f907b62272099c5f1090a1c8c099823896bf27ac60088a5020d2be657c8390939b25443bd89cc95531f4445b88b08c4f2e3c5c68aa902590df61ad85e706ba189c24d837d076107ce0f9832c968305fc5a04b5d971e2e3434386890ac12d6e2c8862896b319644ce89f895ab0d4419745e391d613e2253cad513cd12966fa8df70ae6129c25285e296af001433f4a21904e06fc0a985aa927b28844f34701927a279a119c2330e012886047829314412d5617783070ca615e25a9cc6118c622fc11b82330c3d2d465088dec922b24544754a9f97da27a44f58c01114a2a7a5a6c03b13c92d2e140876682672e3c0998b8c96932b3c4134b3f90ee1f444344b25990611a2583cdf5093a37da56fcadf13d52be60368a4b80b6292a57acc1d06492a8649d8aa1126d107e20f8b2495b334cc1b24ad5852610a2554c3510cfd104e20987ec953f18642264a7180d6024c50f496b92d637da512c44d1889282e226871893fb0cfc4ecc50d0bb1274e6948d2b0f26201450242138c4e0df2108c21104260e1a4e5c9cf0ef11c9e3938364934315844c645d987220e3416785d8933331fc2254981872201b44ec497f95461e545168ded1bfe17bc02b497d93f22b94288462d811e18b215cc2d5057125ee45688b0892b169c4a040bd892a17c2045c0bd01160422426c49909ae113e3ca8a2d109a113a4b5c4a5094e0cb23e3c8b70f8d1af66ad8d6d0aea360a352c6a50d7a1a8a49ec08f1441247643b87d110e1235e0a589f491ab230c4dc8a0a8b171c942c548d39442279a44ec9f9133a2aa2449c7d112852216630823718c51ff64f786df0e0e1b222f9cde31bb2123c6f485f28f83054c34c47418aa21d02159c9e90b9e255415945f39c0217ca3cec73314091dfe4f786df0d911d5e45687c68e831e0453d47318bee015a380c2370659036e06d87008e4f34546858d1d12fd1c0606c81b68d6327d40e481f10d62236a2e0c5bf0b820c72379ca710b6e1b062e881b684db09b44f746b78296270231cc917123a2812141c5c70d9d09b6139828304d918962ba872c8be717dc39a873106ba0df444e448f93ee378c6f4848e8bdb1cc41be45658ab2079c4fb4323953e0c8c3ab44c986461e72257ca9f167e2d442b243f5953e2d4459f84ae87032a7c5a88b3f15b21324442838107ea17cc6c845e5864625f22dac323153e26022d6cb3f16a22682227c323089d162e54f87268b132d4459f85e48ad72a7c3bf4551953e15aa1cfcb51073d131654f8b51167e2b64262444396a22cfc221440596a22cfc20244b396a22cfc2c444a196a21ada24acb51167e17b2242cb51167e274a23ccb51167e1282229cb5108f10d865a88360889b2cfc2c5441d967e1d02005cb3f001630dc626435d86460d721bec3230aa10d9654f8d4886732cfc61a4325967e30ca160ca9f1a950aee2df89428107020c08542b782961b0214cc0c30d95055e0ab86c0820f2cfc54f8b511a2a125202bc3230e6a25ea017c02f0fa227c2017c9f913e2041c15d80570c72156445b80b9015a279c4f987c10e020b74128825f129a01f44f6802f116e1b9c372851f026d00be3fe89430a1a0cb40178347026d00be4a4886b10ce20b405c89f305ba02b44f3850d1292168438382bb116e00bc47c84fe805f27ac4f984dd0e020b740178251048e097c24285b502d22d32083c9f30f820aec02b870104a2091c12f89ed0c72034445b84dd05ba02c420e85b10c82183c46981530d6606fc56a805b0649015e1b280570e0e27b202bc559017202b44f38ac313e61f0426e870105ba02c4128825f13e2015c504852f10fe0d1c417882d10d6252403685bf072e1ff419681070696147c4498814820f16c432085e10b5a0ce4160405793e215644f987c109ba1c0416e82bb005e02e405880ad04b60944131824704be03d401f80570c82041c36f89eb13d21bcc0b088d6820f) (q (ReplayFast.packedGroup 6 0x1cfe1f782dd00d91c163ed80cb13e1168e4c085a28cbb118439c8c0915ea162216dc9f705b610842a946399bfe015e2f780568c271c143254583929e24e225fc9e707ee030c53f43dd9116184a1dacc4f09090e0631c8df486b72d844f441e99ab607a2133c3dd12e507be4fc851f0cb107a6217878706b505566098c1513d607bc0f440f38122197408440d38236034c11140e78aba023c0aa40db86e60d1c1b9836f14de0ed443440ab868e0cfc43440a593f2208c2e24041895a130405589f1008227e420b841501b627e425e84bf015627c43e884ad098227b44f48041096e1ffc13380a50a2203ca052c4bd098227e405589e913da099c02084bf13e221fc3e880a5097a12fc19f8b9d13e502962cc8869123e00dc4f98347014a16fc5cc80e713d5036e05980d501b62b8406e8441087a2122079c0f312ae209c0db80e9068e110421e8a19073614345258031146d029626084ad13de27044f5843d0149099e0fe87070b0502ae4f98417082a02ac4f785b1097e02ac4f789eb09822a6403a862a815727e425e8415097e105c4f887d1008221fc133882f105a0a6c26089eb13f2039c0558bba84cf21a44ab80b3067e2e72086c87f10462d9a073c417082a16c403a8a990c5501064fc840913ee105c20a87ff13ca27c402083d907c61f441c089eb01ce099c4aa86df13e6250c4b18965021a14ac44889ed0e0e0d7c282873f0fe5099e4f5838113f2279402083d913e21f441f184c1095a1ffc4f489ed0e0e1444133828104ee255c364803708611cfe3c18a04821b27944f380a907f6279c028810c886320bc2df426793ca06dc0748b89088210f421840e793d60e044fc89e500820f6425f89f10fa2130420a84bd095a039c0678ae113e62a6439f80cf13f20f6455b87d112ae20bc07389ed13f20f8c01b85bf0ec22e6c44382668e7f06dc0748b89088210f421845f3868e0e5c50c443192ae0d1c2868a18870327ac20b841513ca27bc2d884bf09820e044f2807513dd0e063158a9913e504ce14d8942814b27a435a89c10f66110450c404193ca01044f584bf0982105c20a89ef00ea18ac0528a30808301044fc89e5068e20bc41685bf102e130425689eb0266279425f89f913e627ac26080ab070201ec39f862b0efe02d454c438193ca1b7c20b8415070216c4364876113d90e0625f89e513e6130454c88470c5601d43bf413393d227b43838b71036e03a45c3843d12a502ae38389ec8083279402089ed13f212fc4f984c1082e10543b087fd0b6201d43158a9913d501064fc89e5098212b43ff89e9178227e425f89e513e238cc20489f7098212dc25e84ad0ffe27b438381370cb219bc2e287c91ba6265c4c989b51aca227402089e913ca2afc4f580ab125a01f42ca892d0f522efc4ba40ab9aa22afc19f87d110d20bac1fe8d8f14ba1ffc0f58575189e2d9423087390752002c61d8c470e8a1f244f68bed0e2a27a44f28de312d231d442482c30862110467f8df5037606dc24d827f0f620a344f58c01153e124445280ab125a2cb40f087a90e322bd44f38b791202021c099894b0b121ed40668b251332281468a80a70efa342425c8793046e2bbc1ea875518c610bc16084af070235c43c3850714f62a8c2f9404193d6206c4f487c3037605444a980410b292f06315807b178222744f64bc193da1c1c32c87c9068a14041ba8bc113d52b0e56189e6978311043d981ba977f0b3c4f945f38f2a28b42f94bbd83be01242ca4ba793de1de44438264965727a428687b316551db63b689950e2525b626a88b290eb133c4b645fb82ca17ea402c805174d17ce6f685f28cdb21d43364bbb8ed21b225d6c28d175922d64b1894286a722bc4fb435186a60d42226cc4f057a22d42264bb982b60cb25dbcacf03a91be637c869d06610a7614e89f0976b0a4c3194b8b93f21c1c2884757956a1d5a5a7c557169d104e4fc8707133a043a150c5d30542104a041c9e701062e2a5d9c55905ba2bda5d7c197175d2ec60c98309009e14525d7c585098d07a60f4832c8b5727d44a788b70b5525fe6848aef1a4610bc3a88d7105821e344bf466d8cda0422299c8950c61066e4fb8de50a6622f20c9c19b03252eb60b383ec97572e845d4c84b15e91c064f3805105261c025d3c80914091abe35785b8882724244858412974b023450f484785021da407b444f889e1df44234ba38ec22c843644ba18e2a22d4192470193ce0fec3804917922e37d231bc08f139e18da0c9c19306112e7e4f885cf12aa2c9c3414b9d87de0f425cdc7070ec21b2215dc94d115a0aea087c65b154e1962057c9e7015e279c149808f07e6043a5ccc7630d912e5e6358468972b1f545adc5bf16b52e4e1fe886a908f34844234b9193ca172c33986cc9717049c1964b8980322e1e00b801b1145189669b82c0898b13143124b8593a6001c199435185fa0ae2188cd2902f20c3c1a8831087630cbc1a78178862334a4197831100d90d761ae83b097071f4449d4b818ec61d621d3c3a70e592dfe627844a95ab360c26b46bd8d7a135a4d2c9ef031a15da437c9d11a41211e69b886e906b2b540bc46138c26211c41a44b99a1633fc2fa447788ee12e233fcb8f0cfe2e32463c5c7063921360a986a28fbb279444585c70fb91d3e1b086188e9b34dc21745e793de06044d2435b9ae6) (ReplayFast.packedGroup 6 0x221c4f783c3079627e40698343079a0edc4f68c3b008a38cc08d83db113627a45c589bd03b614dc4528c0117da27546048af5002607f43da8c750486125c3db86c9173224dc49c80fb0f0a1d945b28c4f09e60bc42308a9f089a1c644cc81051122218c58241059aa2300419c8c4713aa302457a894b164a1df46848aef085e15d420e87450806348c3a882c10f0e27ac0ad81cf020a2de4627839d1c662e1c70383bf0fb606f441188611aca35c46c38499084e15d46a88339188e27546048af512962c943be8d0915de10bc6b88d8713261c6c2ff8c630d121b1c59c8b8f100a12e468a8d2907aa12bc1fa84d70991109e27f855d083e0c5c4f941bd90e206f432c44138b4e1ef21d7c9e70526023c21342f7926e24e427985a715e617a40db421983de265c28f89eb06361f2433785a709a613544a084f305ee1e441bc84470902258c4d081e9912207a2088c9f500fe230c1ed89f70b4a2094325855900e60244244832d15fa1bc424682190221082e1ed86e50b7e147c0f7866f03d6140416286d705be210c20f41e98a3e07bc43881bd90e617fa08dc9ef083a31d40fe8e07180227ac50686e713d22fb412184970f6e2e6462788a513aa03dc4f28b650672302401f8461188e2bd41d789f119fe1d144a5844d00a6197c330864f13e63454065849b164a266455e8b79171e27d46e9877d1a1235444de8537114e34845778d1d0f6625b4010815b12d61d440e782c109b613c42758de303d1034e44389ef008a27e45c389ed03fa27ac1db83cd0fb60c241d6809f01a6283437389e90486125c3db8b9901ee279401f83af13e2014c32f80cb0c5e2af44de89f481a7025c04f834b13de2e1c0fe89eb076e0f0c3ed851f17be27d420989eb01a6230c31d89f281a72e1c36f89e9078607f41a58bdf13ea147c04b809b013e27ac1df83b70fb62e2c0f7866f03d626f4280801d0042076c16280f90b7e083c069820b02362c6423184f30b4e2502069c9e903b61ae422381bd01a60a043e5441384861edc4c789e913e20c6c4de85370f662eec3c984f312750c6e209863b13e508b63d4835a843313a411684d50745083e04b809b013e07f4048820f0b9a1ae44f2844706b503e61a5851f013e27ac3ed86d705be210c1c38219177618bc18d89f2808b0f0c4fc8b87077e0edc1e6882b110e27b44f587db00ba0c241d6834b013e026c04b89f9008a230c31d89f2808b27bc0fe89eb008a07f460880cb13e101164fa847d151613cc4a08a890b4e27a402281df01f22c2c3b3482b910e27bc0fe89ed11521b2437386e50fb6147c60c8343011a0f6c2df81ef0cde07ac28082c50dae0b7c4154c19910e07f44f789ed11521b243bf89e9168627ac0ef8309013630643b3831b13e52e1e18089f291530a043b188a888fb006414687cb08fa0a043b18b8713c9306e4538953065a21e45b485a593ee15642d24c1993d61f2c5454c17933627b2608c6e717bd303e2ab8547159d2326286838e88cb119446481bc934317fc4d04c0d95ca17343048c0b8c9a13e2603c8c313ed00e61948039063d30163e889f097bf27e45ef88b703dd300e45b8136836b06d44f44bff93ea22bc4cd80b697fb22bc5594b1781422c5a4c7c9ef0ec22ae43644443932a263a118c31f07da04ec04e877883d315d41d1839b04620554221810706ca07a25fdc13b064d2c660ea8a8b16310c9e4f9832714360ca25fcc7d113e1043e08789f897ef37ec5face330e6126964f7858513492fce31588388a9327a44aa85cf0a911e2e6f18dd9091e37a470087308a9f153c3c5842a8d4f27a414d89550d4d2fc61eb83d3159d2726383899b0cf523264e488c897df012428446a78d4e268a203c9e707ee01442034ad387b201ec1b84a7d94fa19f240ac7a9065a2b4c28447d58faa16fc40a480d93d6065c272828717711e76406879c977316540ea804917712a2e0ea803107d9125e2cd8a8b092d2a96552893a97d328f40e74be787360dd25f2c3fd07de18c23d0c8b70f412e8e4f78707141a2e8a54bc9ed0e0e27b43598761152d2f8e4f383fb02152f86359899b0d41226e36f889a97bf266c4fc4bdd87fa0fcc4354aed95da0cb23dcc7a70f712f6e4f2887f10792f660fe84fe97af14540ea803111952f560af8b6e97a719744cc4bd180fe01f42904bcf9b0a29da5e6c15b03aa040c1154bcb912228125e4c817058617ca5e3c7d11411149e02d8526978b0e5c167894897871acc5604bc193ca076c3d4811900fa207a18ccbab09ca06145dd89d90a1a0c6450f8633011a1902423c185108d2eee0ed8bba977f074456086ab0a3d2eee0ad81d4976b27ac2728185175627ac5da850c961b2c344fa45a393ee076c0ef87a905a6168a5dbc1530d6606f25dac15b0f212eae4f5818509ca2ef21becde31bb237a42478e0106f90b1e15282c706612dc64f584e500a22ed252cca590d9515564f8894d0aa925b61f0896c954b2a9449c46b793d2133c35b4b6793ca01f41ef812b01e92d8614082770d9d01ce039806507192cb6044806707192afe4e38a9894ff27ac0c08bb694bb1ce44f58c0118122eaa4edc7d113b528c600e8017010a14341c6497593ca185c43d84fa84870a040fe82430d9125ce405831c925b065c0c0897913d1247e1cd8085022e029a423c4cf0f791e4e2d389550379))) (q (ReplayFast.packedGroup 6 0x27ca20fc9eb009227ca1e1c9e902a2076c1ad43bf93f20ad42e243af8c0e186c32540ef85ba03ba1d6c01d002e0d1c2868a1e874b13cc26e8a8886730ce460983a913aa2fb45f58a4718290e7640a89e887272efc4fa4389977227aa1c3c51d12e5020e33c808286fb2ec44f5436b88960da623c865c8023004455f431b902e17ca18bc47917a50a7614e89e8838b07143534315834a1f52181cbe113e9039e4dc80e685fb2ef44f542f7977627aa121c3010e090866446876c842713ac5d94211973627ba107cb9913dd06fe109837c837b204446a41bb93f219ec54e865882e7125c4f7414d80fa247a0a3c84713d103ce14680f282870c0c42b411b932e2732088c1af0749042655989f881f3006c00b815481df15641c440ed93de1c1c3b186c88027004c4f8409f93d606044c54097851a0882022c82f0b99004e4f583bf079a004c4f3808f0526042402889f2802727e404b804513d60f2c1e687db1186083c4f9809f170e1f6c04b88c3113627a402289eb077e0edc1e583c3079a0bf41818013061205cc17e830300260c2404f8b870fb6025c461889b13d227ac1df83b70786043407c811100fe03b4077807d13da1c1c3b1814d037e1ea43d9814682231f6c1e183b7077e2e1c0228097013e0c0c17e8013061203e408689eb02be0d2c461811110c6046c5c589ec82371f6c461889b13d6046c4fa80cb12f625344b78c170dce050c1bb838f058a0b7c34b87f511ce2b32088c89b13d227ac55e8b010a3e1b9c3e980cb126e014c4fa84f30222074a0b9c9e50fe206ec0b988230f3a26e408d89f501961ee460b8b75120505ce3ed88c3113627a44f281bb103e27ac0af817303460224596855d13da293c3838ad706e905ce461889b13d227ac4f2809b071e1ecc4f687070f6a06f40b9420f93de09944b0818109b1082e3fd8bdb107506f62d3894d11ae0d6a0ddc9eb02be1f6c461889b13d201f44f687070f6a068c05289ed1186226c4f4809b13d60e3c3d9836b06d205cc2d3894d06b6026458641a393d60c5c18a82cf0f52074a0b9c70713d6057c1a5810511862a944a086e709e6147c0ea81d303d60a343e58053070e1d9440988911341051e167838e828727a44f58bbd13ea057c3d9850d03aa074c0a3831706b6084435c849f02e62c8c3c882c503460dc208dc9e91682052c29b87b306b610d421b837082231ecc29b40f990fe0d2c07c88910cee2c0428f85c70d9a1d8c4f640f986960414461809b022203e4086887f0696230c44d89e913d619d43af86cd0b8e174428f811b09e62ef44f687070f9607ac5dd89d88237230c44d89e9155225044fa85a7029606ec0ef81db137a2e2c4f640f9823621fc1a581051186226c4f4809b13d613cc5de81bd1722050c33889ed0e0e03e42ff87cb10762eec28688e2823724dc373851f023627b20dec76313d9050e43f834b020a1b342e3851f13da046e46187070bfe27344d041119186026c1a5807f01f227b2082c89712ca152a07cc87f11861c1c3b184f9050619dc33a851f1602225c4d085ff0e25026e4b188288027027c5c387db012e230c44d89e9008a27ac1e583c3079a023435f807f013601141e6808d07861afc009830305fa027c5c387db012e230c44d89e913d60efc37286e70a3e2adc37a807903d627944f68b01021a1d8c5e2841f0f9603e204dcaa5126e026c178895112ca0a1c13885bb050227944f684f90e0e23ac28240f98f520c545dc40d389f60a04379409f970e1f6c04b88c3113627a402289eb079a06040bf8b4313e6222404dcab70dea1b2450089e4812f2e1c4f589f70ab2059404b89f9013627bc37489eb170e27dc2ac81650fb627e406589f5159627ca04dc7db0332032c4fa8acb13e5025e4fc809b13d627dc0b28559012e233c04f89f702ca156456589f2813f27d44a68adf0fea1e9c16f86bb13e601241c9849d090627b204bc3cd13d62e1c02283cb04ca027c4fb81650ab214b404b89f3159618044fa409793d60f2c1e68b87008a099404f852d13ee05942ac83b70fb6034c4f583cb079a2e1c0228265013e14b44fb81650ab20efc1db83c30fb6025c28f89f308b62b2c3ff89f5026e27b2069c9e90f421b7c44d895513ea1edc3ff84ef03aa2a2c24688cb17a226f204bc9eb13ee059446886e50892032c3db89f5012e075204fc9f702ca15643ed86e7019627d456589f281370f2c02289eb079a09945c383bf0fb627ac4fb81650ab227cc22d82dd09d61ffc19081d31136050c4f483930f510116022830313e5011602282fd13e5025e4fb855903be076c3d989bd012e1ea42d2881b05a60e3c4118b68812f229c039810d13c9017631689e6808b27ac1e683af008a0f0c4fc8b87110e27bc4f681fd13d60efc1db87db0f6a034c02e8309075a0d2c04f809b012e27c408280970136027c1a5805d075a01fc0fe89eb0fb61b7c3738c1113d2147c4fa831b022219bc3e4881b0432117c162836901f2210c412870881f30b141a586e70a3e07f40f5866f0dbe27a44f58073071a0cb43d480f9041e16fa082c2430f6e2e645cd80cb13ca041417b88c30c7627ca082c9f513d227ac28f831b1836044410c87bc81a727c444381fd13da2e1c4f787db07860edc1df83cb13f2034c0098343079a30ec0228e330236082c06589f51ba633fc4f58b870fb6) (q (ReplayFast.packedGroup 6 0x381c60084b90ce619c453386770cea354412f82510b622a045b18b79057a18ec4f584eb0b4e26d44d785fb128a236417e808d010e2bfa15ec339189226cc23f8c45168a002c3a28d8f13ee378c4dc89b5135e35946278853128a15d415e8bed1ba611a4254848713a238cc67f897e898b0d443bc44b993d6131425c825b06a22d043bc4351857e0d42263c33f1035131625c8263098a27dc26389f089931b9c372851f10da21a432685cd14c5131e43f87d1006e16642df89eb10722a92262c9f113b621fc3e88651006e166418a85bf07b621d449c44b9897227c225dc4f3098d12e64f487690dbe097c12d851702a612e438389ec89731d644f586530f56276c3bc82bf06a112be2e7869881a7034c4f844878b5a30ec38c8461174216244f6848706d6221445f800502a9128e2e38aae847327e411c870713d908e64fc84a313ca21ec40b8c0510e212bc4f389f1047227b2259c8c30c7627aa11cc9e50fba08e431a864d0c1512be4fc80c315c227c2251c4a3102e27e2251c0b9167e27c20abc7830eb105260a48156893f0a3414386fc892f13cc51b449193de1b7c2bf448d80fa2f9a244c32d0f5200f435a44838fa2032a0dfc79b037d120644c89f681eb1acc07a447d905a20bc4f7880f174511e61dc877710d111ae417882d101d118e6278c5688bf2b4410e89d885b737b43cb8638832727ac4fb816509be0b6c043819317ad116e28e886a889f27ac3d9841e889b02342fd444b817220da224c9f9115e04da091c9e5024629bc366412d834a14740964447940e27ca111c7d10445107e4f581d51436075a111c6df15490646111829b03221f645524223918a1f5c4a041918536164449f4077866a0c244f581910f55019e033807704450ffe416882f0a3e0a6c55d43f1904604221f5c7d70fb225f213dc27b0b2d0cee45b833a870b0f644de436f8f3e04da19ec469089d0cee4cd81ba8337257c0cd40e78aba039c5188aec85eb0c2431582b685e72b6c2ae8ae885d72e3c0418b8c85cf27cc1fd82dd15c509d65a184f305f908264fa86b3129e0b9a103ca970d6609d418141e1989e0af20cdcbc313e904264dc8109151a19ba0a6c6f5135904b636e880a823327a45a188270f6627aa07ec0d101ae0dc207bc68b070103d64f4880f0d3103be38387630f9503364f982cf064e05ac1c740a98c1213e204ac9eb09be2622038c9f114fa1b1202ec1eb0a3e27e2025c3f10921010602089ed0e0e27e2020c9eb088e0104052838500e227da020c447068e23742ae89330f920d1419f8341083e1b7c4f484cf126a300419c800b13d622945f689d518122bd4624874516861b9c3728041007618ac18489f119fe02545048b6508c22a7c6228c5d0c2a15ac02586df13d2010467f8c010672002c4f588a517da27546048af518921d14223833f126a0d1c4f88a0916ca118454f8c4518ba18542b588dd068a0d0401d8309012a18ac5a182b7007e359437289330dce07bc179855d1c66363c3e484cf0786107c28685751aa224ac434886713e6345417582f507fa225c5658c4f13da30ec2c4888716e204dc2348c750f6a2de46e98b0d0efa26644e98a0507020b141618d210ea634244c2867d065a04b42a88d1d085e201c40080870f022b646b888bf01de29ec1ea8d87098a378c3ca8a770895012e4f38b7b0b1211a43be804b05860174586404b92620cfc1a38a0916ca27a4267834506820c240a5835b0c560adc6b289f91b1e0f0c2ba8d51114a2fb41968a15178205340428ac704b60ff463a8b13133234245778d23085e1d446b885510f1a361c551862313da38cc19f8d8f068e15d46a88137046e374c2318c3b18c628b42598b390bea0f5453b8dd71bde1e6c4608731033611ac627804b091d01c6204855280bb04dc4f6404b820e2cda020c6e5088e0cfc49986e703de0d1c46e82f313f2363c3e483450682107c36f89eb13d22d0c2678935008227b409b89970892012c434886713e6139402e82c3059e27c458684670c8227ea02ec89705d627cc4f484cf0aba27ac1e188a518022fb44ea8c0915ea0cb403e8a6f16ca118454f858900ba27a426783c3065a01f467f89f116ca04b44f984e507fa27b409b8dd3187638cc2868bed00e215d46b28d51067222944ea8c0915ea31244a5800b0e8a15ac234877d1a2a34843a885510f0229ec03e83fd13e609dc3d880cd18ea1ed43328c4f1332274c5028b790c76021c07784851a12261448b80a71bc617d421782370f2a0f546b88c6314ee361c262844a80e306d40dc8b6701ea052c0f0806700ee0c2432085b100521ed42c68a0510120cec112833d0412081a02ec0f70f620a34038809506121904226404b93d61b7c4f48935099e2d0c1e1841f088e0d1c22489f9067e1b9c37289e701fa279c4f586df13d224d449984cf16860f0c20f8447068e1f2402089ed026e11241a283410a1a0b0c1b78b0d08ce0c2405484a30096240402e808f052615b426184bb07fe0fac28480df11662b3a07ec32d023201f404289f1141203f407a8ac7015a0a0452c89f2889b013c480444b95462cf43c54449868e2852223c6df13d627a45a184cf0786107c49989350dce1b94223851f13f1111e3e4895712a5109e29e81ee883f107c36f89eb13da27e438389e916862e244f581df084e0a343d844278a6a) (ReplayFast.packedGroup 6 0x4ec02d8139004200743ff8bf9151227ac0ad8238827304e43e889f082732a9420989ea80b71ffc1e383c1071e0f3409c850d00aa016c4f88223104d08e627981b7963208aa09cc9f1065213cc314407780ee279c00487ff04a2023c09c86e50dce017458b8a81028204ec4ee89f2827301dc4f380bf001202ec31589f307f6033c3e889f0819f02ec12f8251082213cc1f283ed013a2a04015813b063d01de4fc807713ee27ac2ac8165159627ca015c13f00560c2203bc9f1048e094412f8263001227b403b80b5016218ac09c8b650ffe2e2c2ba8d511c0e38cc0178de3015a2de444187390752002c61d8c470e8a363c6b2825b0fa2026c11189eb180229744f48bed153e2e244a588a50b1211a425482cb13d6088c4f488a517da30043e88e071b1e035c06783e3142a33fc5c68037105e1df45bf85bf09062a946e985a7064608e40db42cb85960d1c1a08add015611242d8855d10fa313c6e9809d04422d741b58cff010e27445b942f396662d5a165cb8913d20b2c068882703b6254c21a843d036d0b2e29b850d078610d421b8848847310cc6fa41398ec604e4417882d0b7e1d643c189f10fa2046c4ed889108c904e625989f080ef27b408280090ffe097c128824713ca1d8c4f589f10fa221fc08d847f17b61fec03b80370a5e276c25989f3015628cc36685bf112227a42e885c70eb2209c28f87830f66076c0ef86a5027217641c783310aba0b7c2828593140a258c369414b82ce1b6209cc46f08da11c423983ed0052200c031805f071504d6599861f117d01de4f28763105e18243098c0b0c6100264f88009079a01da08cc88b0a3501de03b89f281fb184427c40db8c220cc2064c9e9101e028e4af86b3134501de051807707fa00243ed89f9019221fc2cc80370b7d03264f280090fb61b9412d814b13f21b9c36f82470e960324461842713d2264425c85b1027204f409a838f01fa046203bc0a302960324004802b04be091c16580a30296032400487db04be09441798a5b06c627e406d89ed00120bcc17f85b1069602c412d89f9019201dc12d800905e60bfc25c85b081b7279443f8a090b3202ac4f6870717b61fec3b18a2b0cbe194c4f58b3509f228cc366851f09fa01fc4f485d1099e0af418c8b2b02361a942ae8ad701b612ec11c42cb93ce02b405d87db13ca28244f689f91186279443f89e70e0e1d8c5c0811b05961c1c4f28b810ec621fc57885c70fa61b3410f8b55113e139c21542cb954a088c49b809b0b4e13cc1f28bad059617442e381b7109a147a165c3070d9a0bbc1658a050a0912ee19882c511d112e65a089ea86c700243ed899113f10bce06480090fb62a944a8894713f20d8c00487db04b627e406488c3044627a45528951128e028c4488897005602c44f6870705e61d6c502850486c7279411c89ec81470324004802b0fb6096c128863110d60d8c1a3877710fe21cc43e89e5015a02c44f380a30c62088c4fc8af10dba1f6c31889f914b626b457882b91015028e4f489ed157227e42d0882d014616fc232875b05e5028e4f480b10056097c12d824705fe26b426782f50d6e028c068803d13751196461809b020a230c502850485e71d643c1878513d627e45a088c3135a141404d8a04857f1d844f6422392aa088a15cc0530c65052e15c80090fb602b40a589e48573279c51c89f882c71f9c3f28698829721fc2598a9b10d5048e28f8a08819303244f94009824627e44f687070012279c05d80bf04b6052c00489e704b609442fe87bb02c62a020a5c9f711860bcc0a5815f13d5052e1848a3513e5048e4f8800913ce030c4fc8123029602b44f2876913e6276c43f87d1096628bc01b859915360d1c15c89ed15021c1c3f9834b16aa147c2e0889f062a139c215414b818602b44f282c5057e27c4540887f096625541a585c30a3d048e4f989f90012279c06180ad13ca097c128824713d212e416282bf058627c4540887f09660d2c0a580370a3e171c18a81d10aaa014c2d3846513da02143b1812317c512e64f489f313f200244f380c3015a2794131825f09722a041a583fb13e221fc3e884b3006e166428f85bf062a014c25d85a7099e2e0c55284f3083627da25dc7d1161a253424188b70976250a25cca3513e512ce3e88a08801327e400489f2856b23441ed82b50c3907a629e81ba8013096c00489e5016a02c44f8802f13ee27b451a8309069612cc03bc707020a230c3e889e90dbe25541af87f312861e0c4b180770a0a07a2259cb4113d507a60f48a0480ef1b9c4f489550ec201dc2e487c0801327b400489f0890f07941c44009801227ac08d84b3098a27ac12d825f1682121a259c87f0fa200dc2cc82390b7e18ec25988b4890f145c0a987aa80131d8c00485a713e225544a38951152a08e405c89e904be091c1a8887f0ef21b340a586c0847327ac38389db1412225c448882f105a16fc515863b09661e0c2b085ff0cf5002625c800913d225544f8400993da0024461823904b627ac4f8847f16821de415f870715ba0ae223fc70713b621fc32984c9145500264fb89f1047212e433b8675128e27b438384870e92249c23f85ff112e0022243c25f04b628ac32989db16120d243bc447f925219ea15ec9eb03be2fba11cc239057e0d0415c42398472096c4f58b41098a220c52e82631072))))) (q (q (q (ReplayFast.packedGroup 6 0x11964f5816513fd110e4fa87ad121a08e221ecc0915e908e611c89f4886b266c2ac89f7115e104a219c2cf13e510c64f285b90c7d0cee33489f485d327c42e78ab0856727c43e889e913e2255408141ed98b631ba09bc94d13e1040e4f289f110fe173c159829d03d9024e4fb810313e613ac4f5406b80d6024c1c64103827227dc3ff805f07fa00244fa825f04b609444f982dd0ab227ac4c5845702ca040c54586bb13020d1c09b89ec85c327cc16e89eb064e13ac0b58039065a05764f5802102ba06da121c3e9072a0e3a04bc33f1191017e02f800913ea27e4457809713da11244e482e111ea20bc4fa824313e1082617489e480bf082412f825b04a227cc4fb89eb0c7627ac2fd805f086108264fc89f113ee00bc4f2809705be00244fa825f04b609444ed80c313ee2b7c4f584570bf615640b2808701221aec58c843302da1f6c4f983ef064d025e128825f0412025c4fb89eb04b617ec02f8431005e27e44f2800913ea0cec4f84433968e032c16587490c8910c655580290a290b9e3ed82e686b3014c3ed82dd07de13ac18f433b90fe1fd43e88483086221c20f0c7390752002c52e8c490e8a15ac68a89f31b1e27ac6e889e9153e104419782ff0e820782191c08707590aae4f589f309ca005c00d8049101a0a862938a36853f27ac4f983fb00a20c7c19d802a812f025c4fc42198fa225ea04bc00913ea086415588e7012e02e44f887d10fea168415d409785560864473855d001227d4486890f041227941ac89f3012e276c4f842318542279a04bc7db13ca1ffc12f825101860fbc4f385b9012e014c11884b713e21f3c5ca887f0c520c8c27d8749053d025e061813904b6025c321809d08650d664f282ab0432239c2ae820913e60d6406189db13e10d6600489f5121a243c3ff825b04a2279c2dc8359013a10f409c87490dca10d221ec943129a27c21acc221012e0244029865714ae0d6221ac6e70cae2b1c219c09113950d663a48aa08653253c2a042af8f52107a155c00913ea08243ff89c913d9090e3e882ba843327c415582090ffe00244fa832904121ffc15589eb0272031410c809d08e61de401585430da204ec279855d13e60fbc0ad82ae843300244fa80b913ca086410487ff0556097c128835909e6258c4b282cb063210d406189e70172279412d82430b0e025a1acc13904be096c128854308da11bc0ea8a8b045627cc08180cc8653276c29586310fa21fd44f2887310fa20bc056802f057616fc4f386d112c625dc2b087830eb21d6c4f642af80720332155c209001227d412f825b04a210f41948359086627c44ed80c30556266c4f642ab93ce27d44a681670ffe1a8434b82af05561eb43d385b9012e014c1f684b716ee18a44a083230e921f7c14fc29f0cad10ce1ac80b913b627c21acc209087a0ca43ff800913ea097c12d825113ca02b42ed84330e920d644f8443382ce27d4322805307da12dc55489f086b32534449432982ce00244fa825f04b6094402a88f705960ca4322809104410ca63a3876b03cd090e12d825104be1ffc09c800913ea02e44f28359086627cc1f781d50e92090c19e822b02062c642ec82cf065110ce32280910441025e2e986430122025a1acc7ff06b210ca21ec209001227d43ff855d139227b221ac55d139227b2194ca4b065110ce4f386670cde110c3a385d2841308244f5442b93ea22bc3d6876b0ee5082621589f0840f27d44f6899b13d2253c1048761040d10ae21589f3001227d44fc87f513da27e431d800913ea22bc3838631105e14144e489b50fa214ac4ed85bf057621cc43e89e512c61c0450281578eb6055a215c9f3001227d44f8894d0c7627e421989ed0d62002431d80c313ce02e44f289ed039616e421589e510fe20f44f6442b81fa10aa219c9f9001227d44cd89ec885727d445687ed06621eb459144138aba19ea208c15b03b6107a19ec087044227b42ae89c883c338cc0f0833c8357057c3d581ab03a90ba65ff867101f9076602481df03b1042608489f881fb1d8c07e407185d201c21e0c3c113d50f8e25789e8839707ec0e5883a879b01444f58161078313ac1f6439d93da1c1c2ef436b96e22a021b1c05302ce295a0bec7ff095a05f219dc09d07d90c8e3a18628863313cc54542ff93e634541978754827327b409c42cb80a613cc1f642398d2e2a14354422990d62a6c434413982721c1c4fc41f590fe116a09cc00913ea016a067c7d1129a2a9205fcc3b16fd01de110822900d61ea202dc33b13f101562798a92801327e402a80090162031405d89e513ce208c44a81f510d90026004805b018e200c4fb80550ffe0fc44f6405b80aa0024411805b00aa208c29989f080b7279c05f880313ee016c2e2405580aa27e438389ec80b71c44387874b001202fc3158ab513e60fec067405584be094402d86df13d227ac02a81db13e6056c20f405580ee016c36f86e70dca00244f983ef027227cc4f589e9018a002412f8251048e077c413841f00aa02743bc802b17f504e64f987ff00ba03361f789fc8133157456b405b80ee031c00480c5100627dc05c89e50c56097c12d8251048e016c1e083c7079a0d2c04c809d019a088c4f840cd819a1f444f840cd93f227cc3ff8411154a27ac27985a70f7a0fb40298ac50a3e19bc115855d14e203341ce405b8ef2) (q (ReplayFast.packedGroup 6 0x16964e88d228b431df4239446998da11a22cbcc6d13310ce619c8c468b270ce4624400b8672002a1d4c3a9188d16461d48c488b1f0ea4005458d8b5a1c5a276c5ad0e3112262d68c4488c3118438a436988c21ce21b0c3610e290cee276833a838f060424440bf86d202fa0c9c08d0325058651d89f3038e0584444413b827627ba14fc301053d04e609c89ea8357208c0d5458997fa27e208cc11913e10c8e41183228aff27244fc40fd81fa2792194c8b7065115b64d3895c8337066c4fa412d834e04b21f8c3f113f10eb641183ac898b300c4fc4433898a27ba18ac43313dd0a4658189f8827f04fc4f841c5852227920d7c1af062907060e081c484a307241284565912a208443840f593d21d8407a45538e0e14142a981051795154e502854d90e614aa296c3ab18020ce4296451b903a2d62201cc0106720eac28d8c75080614b459241238fa2048a2a5c7d110fe147c434417d8e8a05f22a2cb25080505f60be84028a8725542a0c7d1127114b6624894a8a4f0d8439c413582ca2b2a07cc88501f21a7409a451b801631243a24517885627da280c349016513a655a894286a7104c2ac835289b315742b244d5850209dc36444d3959e0d6a265cb8f0d122e32264c87f045113163b087fc87cb1b844f4405587ca13cc4f581cf147a015225dc89b13e112e65b689f085eb0e5c511418983120bd2253c9e700a2129a257c9f5150e1aac47786a0895b054c1ad44858ede1baa22bc9e5181a0c72040c07901020d340fc8a8288671b7c108442b93d613ac0b28391052601445f4441b98020ce400583ab18921d145b28461153e31145a28b2509521d541608d371a4227442c4899885e735941ea41319672121409882f2882327d44cd88af17fe0cc45478a90879b27e41ed8510854727942e782a2875f22944f5439193d601442758464868713ac0e3433d895a2c9a19dc9390fb6071a170c02517390b6e27984e506510abe4fc8b8b154e2ab2152c9f71556249214fc58513bd0a4647e85b684bf258c4a3894284b714341968433072109460ff8736848f2fa41f6421588e633fc3be41e1945a0b6a0e8c5b100230c24320803b0021071e4f983ef083506ae1a38397071d05f64a58b2482bb27ac0c0841082831d843b18b4d13d104fe4a687a70b1d04f62ae866e8277271c1324139830a28a206ec87f0b31036641783ae80db00b401881b8805f20f4104402593da00244fa802f13ee04ec01288ad13e2033c3a586e70dca07ba012c00913ea04ec4fc8025001200bc4fb806d13ea27c44a68139058a183c3d689eb0fa221fc27280d9001201b412f89f513e2253409c82c50f4e27ac3e8887f09ca094405c80d501ba241c2cc816f01920e6c3d983970711036634f8bff0e0e1d8c4f5800913ea097c12d824704a2071c54b8611054a27a447d815301b216c40d581b48277266c4fc4139805e27dc03689f10fa2002443f876313ea074419d82910d5627e43838bff0396184428f890711f501b64fc806d001227d44a7805f005e27dc4f280ad13ce22bc4488897027201b400489f5129e00bc4fb88af12160c0c4f64139827224243ae813b132a1a0442f885d11ce1f1a09dc9e5015a279c03686df00be224444b802f13ee00244fa89090eba158c3c187590e0e27b209cc06d001227d44a7802f13ee22bc18189ec81771f44434406d93d2279400489f5005e27dc05d80ad13ce02c402f825f04b6094409c8641182e27ac27288af02be27b409e87070892104c0364139817627944f584e5004a017c1fe825f04b6094409c82630bf206ac2d8834105aa13442658bb5071d02ee00489f5005e27dc45680bb0aba27e44e489ec81772d9423087390752279452e8c491296381c02f80b9015a279c01789f70272359412f800904b6094413189f913e233fc57082231aa227a42ba813b0176078209dc9eb001227d401789f7115a097c12d825105aa0b3c2d8815f067a0aba012c02513f102ee0438215044d0276043806b044d024e20889ea804b00944f8406385aa05041c74025804a00244fa84f3096e2aa2015c5bf126d009602f80250176279c05889e500c60d0c01789f7001227d41fe813904be096c12889eb005200ac00b801b15160af4024838913d2149c3b4832105be253c4f8887f0fea10ac407809280570ff44f68707086a2762014cbcd13d500964f8802b02760b7c09f802500560b3c004825f04b6094404e87ff027a27d2012c7ff001227d412f824704a21de418485b1004a00a44f287f50fa221fc1f68599137e059c2df85310d4605f4587413f8e0e27b209ec33d036d024e4f289e907c61abc2a6402b805615743ff800913ea27244f6402b84be094414f802a80db0d1c5e2402b805e27dc4f3805f04a200244fa813904be096c4f683fd08920d1c5e2806d13d606dc1c4809d0386056c57c802b065500be01784eb13d500be4f58559005e04e416e825f04b6017c128813f07fa0b742fd845702ca084c0438b19012605b409e8326827f096c09c805f07fa097c1288141027e01b41708390812701b40ae8a8b130100be4fc825104be0f344f38093005e279400489f5141e27c44f6887f129a2e4410443cd93d60f345404093812618ec4f544ad8a8a27d2239c7511a2a3482238c2c5058615544fa446f88c21862236c1650781045e08b80850229) (ReplayFast.packedGroup 6 0x1ea41c4403f93d22d044f5400f93d6008c025800d13da003c0628023004a012c2bd856f148a09744fc800d13da0b3c51c8249068e090c01f84170c56053404686fb13ca142c03f87630a4214644f483cb169100fe01182cf009627e40d583fd068e009412e800d13da111c38382af072e0b0c3e8845d10d627943bb814d05ea05bc3f7853d007d031622389f90e0e0e5c16182cf147221e45f28449071e0d14315846702da130c193403f80fe053a007c4b1009500364f68305001e00340118a41009627e412e8253049229142b7857b004a111c38382af018a043c43c814113d613940278a99002202742ca803f13d227c45f286311122225c2b3859d02ea021c03e80e510920b14113817501f604940958a0281f7264c4cb859f13e203ec053887f023a08dc19b869b12b617fc47587830909039603e80e5014e047411a89668283012c0118025060a29144f58a99028e27944fc847f13e10316223804b13f21c1c1578305066a29041298249148a15bc2bd8025068e20bc28f84fd018a0cd441784fd0a3e003c006802513d61394027801107da052c4f440c593ca1d8c4f584e5009e2a6404e83ed0b2a0f2c0b386d913d2133c0d489f10a3228dc03f88e302e22b3c2a3853906460dcc1618a1c809700940258a4903f207dc223802313da07f415789ad0206190401a89f904ae27ac272804f1532230c0e683ed02820294286821d0436287c1a3810f132e067c020875913e21e0c062419f93ca051c23f89f0828f27941e58a6f0389040e4f3804d0851012e012804b094e27aa025c04b00ea27e401283450df601fc4f889ed13ca1d8c011847f09f103a61fe81aa80972904012819f0096190418480e91482012c1848335033e111c01189ed13f21c1c4f584e5050e013c46186df07da1fcc0b387830a1e07bc4cb80c513e103a64f489eb09ca0a1c0278a99051609c2062c1050fa2097c2a9404b9482067c223802313da27e4383800f082e012c3b089eb09ca0a1c3f7815f168218cc0a981d513e2014c1af812d15e2043c31889931122225c2cf86df07c9012e20b89e9168227aa011c9ed00460a7c4f28301018a161419f82e113f2085c4f484471186063402581030ec60fc40a383d307ae099c4f2833f13d20fbc046835701020ac41b383cb071e0e3407481b9059e151c0f94147835a0c041f789f9018a009419f84470b0a085c46183f1004600d44f4818d13d61394143804f028e117c13841ad97e627aa011c301018a161419f82e107de27e4223821713d2230c4f683f100460d5c0408367071e0b3c4f587a91019008e18080c50b0a085c4f4823f031a0f442258023035a14d2225c025032a27aa1e8cbf313d503162c283d1018a21644f540c58b0a085c4f48301018e03145f989ea844f021c2a38235044d0f460fb81f907a2031c4d643d183f207dc10b89e90b0a06341808269135a27ac272804f15320a2e0d68594809716142ab828b09c2012a10bc9ed053e279419f8a4113f216141f783010eea118420b877907a227c413383d70b9e0ac4315819f006a112c2e68a2f00fe19e44f584e5050e013c5a7810d02d60fb40e6809d13b20cb45138217014d118608181a113d5112e1f789e7011e013441942b186ae01fc36741a1860213945d741038b0a133c53584cd13e227a408180c7017203144f2887f14820cfc4d6819f13da112c46f807f13d6139414387ef169e0274228845506e5040e08184a713d5040e2c2830102061ddc19f8b9c823327c428e81190639040e26789e913e227b40d089ed099e27a44f884cd0b4e27e42c283ef088e12d425588c30fa227ac1438b4f07e20cfc14f809d13ca0e3c3ba85cf05d2184416f82dd020620f4198892f0561068614f88de806b068401a445d90fe21aa223c9f70ab204d44f5436b86d6129a018c9eb032e262c018869087c727a44af83e2884f23c4306432b8f5206a4161816d08b905ae167832b02d60e3a203c7db09750f2e2e889f0864b11841928c0108dd091e12389ea863330ec2cb8c4f14150a864f383f705410b8e00d8585062a27b2150c9e713e627ac2038446813b121c4f5401b803627b2039c9e716f226cc250401b8b6e0dec03986df13de27ac14388c30dc62b943e78a8903fa1b6c546833f09e600a44f983ef13d6230c1e5851f07e2199c2ae809d019a006c024831905420e220f2c3ef00360b3c04b40738b6e1b7c4f7895513d60a1c2b8857d0db61b8c1bd89f311860efc28d83ef067e177c2ae8073067e25544f58287118601fc0f2807f067e27ac4aa83d904ce27942e78609164e0c745cf8a8905c60b142798879090e0dca0f2c5db0fa22502039c5cd0fa22a2427988e711ea176c18180730a3e109c263838903ca0e341bc8091058a1b5c325829a8bbf16dc36d86e31186147c14845db93d613cc47383030a6e121e1cd8397090d17361ec85cc8ba7178c4f245cd84ce237a2e2c89110e621c22e1c5ff0ac219ea2e0ca0b109613b22dbc8c30a8510964f38293084916b60ef81db0199010e21082d7008503d64f4895f01e910762c8894a81eb172407a4135826a27da1b0c361064a30043a743af891228941d78bea82fb10740be45458b1e16443a2894b0a89039e4dc80e68207040c4f4439f8a4e0e7a217cd39085d101669c8b7c858334e41604365880a0d92239c9d108e5))) (q (ReplayFast.packedGroup 6 0x8041e58097181e0c74019838d0696021c04687a9059a0c22057c28d114100264f887d1001227e2045ca5101f900264f880650f66015c447803701ba21ac32f83fd051a014c04588a1086a27d400485bf041d022e114886b07fa197c509406580ae223c146805313e2022c0d987d10a12160427989f714aa01941d983bb13f227dc1468053118624dc101851f10e2197c450406593e2022c029828d036616044fb850909e61f4402b888f00ca27e2045c053051a05c44f94065918621a449b8a550406147a02bc057040227c44fc808b01a6014c02b8201040a27c403280af0f6614f43b188e30dde0b243d981db03be14f406a828d00a613640708165078227ca070c9f703ce029417c89f30a9e16b429785d881a727d40ba84828117014c06a828d024e015c100820513e2019429e89f90ec6043c28f88cd038e014c02b8201079627c42e78065015e1ecc29e89f901aa21fc3b184cf0a6e238c070866b041e054c4e0808b01a5071e4fa86ab0daa243416341278a2a27da057c53d13f203544f8828d0a12160427989f7021e20b44178b5b02e227ca032c9f913e21d8c03280af0f661ea41bc881b058a27d44a684c5116e0e4a057c053051a03542c089f70a1213cc0eb876313e221fc03289f900ae0804317815f015e0a34029817113e502be10c87d1118602944fa8a551036147c02e8123065a21c4009812707fa197c00789e7015e0f3c3d180a900022d6a0dfc9f9115e15fa093c0530c9e279c5ee8127084901961cd837500fe0a34029848d00ca01bc27c864f17c627ca06ac18701a906ce5a180d58302083a02bc76313e2035402b87b3038e0dda02bc1b30406061c4f8887f13f2015c164828d0ec6014c2c089f7037e0a34029817113e506fe37288c30fa2046c28f809b03de19bc43885610e3e0bbc32341b38ec627c406a887f13f2015c146820f02261844304871d0e3e06cc3d9853706ee27d41628483037e27d4029824d0d2227dc20888af0bb906fe3618afb0f9a27cc1b18880836706044f889f9051a014c2c0850913ee13cc0d9828d00a605c44f941b3918618a2070c07f0a7a21e4070866a811701fc1468053011505d637281be82c30bcc0ba411f80262e72089c87f051a014c28c86470c9e279c08f80ad0225022e10f864f0552279c00287a900ca01bc200805f0225015e146876300a6015c4f880d513f2208c0d989f9104627cc5f2853706fe1f44052810d099227dc565808b02c106ce26289f482e3061429a4057851a1d8c02981b3030e080c4f880d513f2015c3b181cf0f66071c0b841cf8366061c14680530a6a27ca02bc6e50a3e13144fa85370f6616044fb887900ad0386156851e81ab21fc146805300fe146432380d501c2193c08940579ba635942ba8d510e921b7c2018cff18ea0eac60085931876252c59285a10aa21e046318c4308c62c7468485a5008e35c46c3849900a61d8c14685811bc627dc4fa89f10fa21b94703887f040614dc1b8839b058a12e4341824d0b4e073c30883a10f2a27cc68a842d106a34742738ad9113e0bcc26b8a2d1bda37fc02b8e350a3e21c432f830705da15e20e7c6ed095a14620dfc51f098906ce146876300a6083c0c081b313ee06fc2c08171038f27c443f82c50aaa11c44fa87c311c61b3a0d9c20f03020a343b1805303661ffc4f8887f038e06cc4f8887f13f21ffc1078181051a014c0e7820f001a27ca0e7c9f5089215fc417855d13e600941b1853508522a1c2d6865f08b5071e067862913e627d427981cd0a120af43d9817111c610ec4a986ce8367083c0c0828d0ec6014c0d989f9118627cc4f884830c5227d427981cd0a120af43d9817111c6294c4a985188367014c1078181051a06cc4fc89f1039e21fc10787d1038d073e4fa899b115e112427f882f0aba27cc01283630a6a16b42148a870cbe07d20e3c181051a014c31784cf00121d8c0f0805307360e5c0e381cf0c9e1b320f0c17111c60b0c3678b61114e22aa0eac1c903e207fc20841b3841e0604146876300a627cc0128535036606844f8887f0fa221ac32f81cf93ce2f74047866c837f27ac0c087b30b0105c63b18171078a14f437741b980121dfa0d6c7ff1686130449b41a9902e26320cfc68b14ce1a4c1c0419d930610ba0bccc57063105d626b849903c105c61bc8a1906e6279403f888f0ec61b3a0b6c9e9099e0f0a0aac36f13f1053e536815481531d8c054406983be0124034414d87a60f5c5f88a0309b614220a5c9e7051e24820a3c8a7008213544514141942237b40df412d9ab2356c2c58d5110ee3402095c345163504963f489f8823b137c57b40fb833a27aa072c17913e1031619789f280f300fc160404b85ba15641fd8b1e808f10bc01fcd151a3900b6023802d039d003e4f3808f07cd0036012800d094e27aa006c00d09ca27aa006c9f1001a008c02589f904ba094c522856f0af60094007803f00f20314072804b13f209740118025148a0034129800f007e15ec2b78079018a27b42238707021e264c318889711220afc1af89eb02be1fbc5a081d502a6167c36f83e481cb27a45a089ea818b05344f287d1141101e651c87ff0c5602341a28ab703d6027450f403f868e00fc20b862b029a01e437d403f868e03141a5851f007e0ae409640c5935a053437d807980fe01e429089e913d6) (q (ReplayFast.packedGroup 6 0x1962011c721144100260048707040227ca004c02b0dbe08444f280090046230c4f9840713be0b8c4f8402b8046230c00489e500a61c1c4f489f1005627cc1f780bf030e05fc26a862909e6004c24b831f05aa060c059807b019e1f4402c822713ea056c1c240bf801227cc4f2802b13d2008c46189f100a61c1c03489f513360d4c2d6896f0b2901a61ec833f13d2229c05f828104ee01a4019815b03b61d9a05fc33f07b2229c5c480330fa202fa034ca1704fe09f41f7833f05fa13c426d83a3136e0e3c06f830f00d102fe4f4815b03b60f0c07a81d280670794196402b80461c1c15740238012014c38389f700461d8436f821113e225540f9893909de1ffc3ac828d02ca15641f68481138e095c226402393ee0024029802313ea22dc019802313ea22dc38389f713d20024015828113e207cc45881650f96080a019c33b129a27c2015c00913d2061c01189f5116e1c1c4fb899b0ab600ac0298adf0f1e0cfc4f981f507de0b7439f83c904b60164190402381b627ca004c0090046088c4f840238e0e1fcc14686df042227dc0b2802313ee156409a89f2804727d4194802b04c20b2a004c009006602f40118707118604144f887d10a82026c4a8805f0b8502f6383815680bf22442a6403396ca0da45f683250b2227a44528c0108de28945a286e50dce147c01188c300123454082858f0e8a363c7038d65189e01942548215006635442ba89f10aa21f44318878110d2026c33188910ca221f45bc85d7171e02fc4378e33098a374c53d85b5187602f2019cae113e1008e4f480530e0e27dc011882d105e16fc3db80d513e5008e4f989f70ab204d4019400980461c1c416882f0b7e017c0048b8080bf279438089f28047279c029802307e6017c49e89e480bf279c1f980530e0e00243b18299038d008e4f9802313ce0b9c4f88a0900be2792011c0230e0227920b5c3d51629059e631825118c1007e010801f018904e60fd81ff01c903d6279849480bf1c044f9402b8056017c0c280fb13d227e40cb821080bf27e4262882d105e16fc24189f08057017c4fc89e5005627a407a89f30602277c23e84c481eb27e43d08865098900ae029805f13e603d44fc899b0e0e131445b823f09b20d1c1f7805300262194191882d105e1a1401587a909e6165207ac4e506020fbc4fc899b0e0e131411f84d9068e05ac19187a90b29017e4fc870700a6017c4f487610d661f2c4f9846d13ee22bc22482db105a20bc1f6880f02ce220407a89f080bf27944f9826709ca1c044fc8707086a266c02984c5116e08fc1a38323105a20bc33d85bf093e04e412389a913ee2ad45798bab0c5e14341968a1f178a086c43589f100be08d4439825f0f6a1582133c9f9098a20b441785bf090627c2126c9f90e0e112420c863a848f014c236423f93f21c1c02d423797520c9211ac87d0ad908be31384ec845300942dd42278f6e080c49b421f88b2134a02fc05f0b75085e3fb856d0ac5081649187f88407014c279824684031d8c3e5802302e21d8c02986cb1702066423641f5868627ca0f9c35913e507ae11782a682eb0bf404b402383d627cc0ba89f913e227dc0b8876303e621fc38386cb00460a7c3ac892b005d07ce4fc87070ec607ac0b886cb050e1d640cc80530fe627a431789f70406044c37289f302ea27c40f9824903c327a44fc811b11861c1c3b1887f0fa2141428f810500ba026c26288eb019a16b40f041f393f21c1c4fb811303321b944f988c30fa2026c03bc3ef004a1f444fc87070ec60a1c31781e50236230c19f80130a0a147c082805d1232174c58080cd00fe115c470835700022b2403b41eb93f21c1c0b8876313e6129c01286ca82eb27e438389f102e21d8c3ac820302ea048a0f3cb6b063104e602981670271078e4f383f3038d05864ea859112962c945948d651aa22d8c14b846f0ae60c44070874d1a1235c468e8d8715b205820f0c9f51712209c1e586cc82e706040c38172839f014c0f18594838f279c14988a081c3313c07041b38912212c51240a98a4e107403288a513d22fac24480a882f310d41914065944a01920bac7030dca2e020b8c0090e0e27e2093cc5701e501de184818302be01dc0eb41138dca0efa085c87f0fa2159207ec9f306020a82044c0890a6d01966278c5700ca11a207cc86f033903ce58e80f90631011e684804681c328940bc4085830e0604364406f93ce0fcc00e80850216005c03789bc81b727dc2ac813481ab0594275824681a729b406240af86022fca023c5a5008d002600487d113e102a66278c57172e11a407c80659876282a004c00913d21d8c3bf89e90dbe1d8c4f8887f0a92173c4aa82e902260a7406d405793d21acc1f1400993e21f444f8800910f6185c02980a900ae0d1c032886907fa197c1e389e701e6102c1e64057801227c402b865f157a27e202bc0d513e2002443d828d0ec6014c4f38bdd13f20abc5568b8b157a27dc2ae88410ffe015c2d1858081531d8c10185c70226083a032c34710e1015e4f3828d010a234c2008a7312e900ce26289f4801300244f88347067e1f44504400993e21f4402b888f00120eec1d9803313f2014c41188710cbe02ba019c05700120f6444789f107ae0eec1e983b7076601944fc8053015e1ecc51e81db03be1d8c029864f0cbe2c0405486cd105a) (ReplayFast.packedGroup 6 0x104019805d00f602544f98347133627a40c281650ab2137c16e863b05fa001c12186bb0ffe127436a81530d56147c19a82a5011a287c2858b130f6614341fc835b09261344048406d93d20cb43d4806d0b2902560198003049a27ca048c1850f8a2b3c04a4081808227d406d89f280f7036c4f9404193f20c544f889f3000601744fc8707006601ec04087b5008222bc4cd802b016608d4082894d00be085c11c87a7089220bc029408180ba1c044f9407b93d227cc001818513f20104457899b00661564383806b0f6e1b9c37281ee808302044fa807b000600cc04289f90e0e01744f880bf0122010205fc05d0e0227ca059c9e9030a05b4042840902ca156416e8aeb000e16cc45187a900922d2a048c9e9030a05b41ec833f028d0216204855905a6122c08e407b810a27e2029c7070fa216fc02f825f0b8500ce4fc83150065002e005874518760ce2019c09113f227dc03d89f113d21c1c3da8033046a22bc4f98053089206fc417882d136a017c3e882bb12c6170a029c00309ca27e44cd870713ee22bc02e808500560d4c11a8185016611240df8863136a01ac2ca828d05260a1414a80530f62204c1188a1f0daa0e541cc85af176d02464fc803313361c1c4fb88af00060174042802b06a627cc4f484cf030a05b4272800705fa0cb44ec82f507f20fa429c853b043d00ce001805d13f201ec4f889f513ee02144f9803300831c1c3da81050082017c3e888c30d92141412f8765140900ce4f4818502da0f6419f88a7175600ca045c41f07c20f7c56740858e0e0aba040c43313f101ee02e870113e501de0e786f680df0da46048237094206cc093406b867e0fbc5d5809313b101764f989e500ba27e4383800313ee083c03589f5049a20bc41685be80d7017422389f280bb01744f94069846626c2032c08b0821017602e843313f1017600184e513ca1d8c4f4818513f21c1c2b4828d057a27e438387630ad20a34107801300ba230c373851f0cde157404980cd14de21a202ec7d70fb224d4590820e8007000c4fc4055912221cc43540199aca006201fc5b3042500e6043806b0449009e22084370459006628380191ae1007e6b285750f01006601f840480271c0c372820e801304e400f822e800727cc00189e90012088c4f8400993d21b7c06d89f5090627c2003c0870736287a001c707000e1d8c04280550006001c0778013067e27cc1f780090ec61c1c049803913b200cc286809713ee157426c85470aae0b5446185d5037e265c4c989f5003203b451589f101021e143c1862909e6258c01385d30bfe013c471835506120f5c0af8a7e80ab000c00380ef00260cfc4f983ef0e0e1b943738093007227644fb88c300b9009e279896312ca165403d85d280330fbc4f3805100de1094090814c8007004c4f98019000601a401c8c06800700245b183690dbe0eac2c888a518022fb42378a25168a27cc00c8013007227dc461858f0e8a001c07781df0092075c0af8de305fa09d437386e500060cfc3b185751a2a1c1c7038d6513e2017443f82190fa2374c04d8e33055e35440328cff095208542a88781004e07840b08c75049201da013c9e70c6e129a009c00713e61c1c009820f1702009425380bd0f0a009c46189f1023618a402f805480d30bf4279862913e1009e4f9801301b627d424189f08027001c37286e7024627c2004c0070ec627cc38380850f96024c009803913ee230c0048707000e1d8c4f980850dbe1f2c0498013007227dc37386e5004e27c2004c00913ea112443280de80730fbc27582dd02e9004e383800713e61c040098a2b017a1e1401c88c313e2046c314805f00ab258c2e1403993e6004c06d89f5090627c2009c0070dca1b9c2a589f0801327c431484f305fa00243db809280130f6419f80cd006615742ea88a6800f22945b283690012230c4f289f300d227d44f88c0118122bd4003862912ca258c27980911c66374c0a183d9067e1c1c38084d50aea34547038d650026127c05e8541017e088c28289511aa2229c5f6852d13a6281423784cb019e05fc0c08c4f00ca31d420d80e10f0221bc0ce8d711b0e126401c803302b601545bc85f119fe1c9c2c583d50e521792067cb89012600ca01cc9e507b20fbc01e803905aa13d2048c9f313ca1c040048105000e02f4461870713e2150402f8951128e170a034c0070012033c4f8400993e6036c4fa8007090627c2003c9e513e2001c00486e70dca1b7c0c3802791860f6419f89f30e021c1c28f87d1020a017404d85ad0b8a0abc224810f13ea14f42ff84c700d2229c3ad8a1b0f960e22004c9f30dce1b9428f80f4800f27c40c386e70dbe1b944f989e50e020024383851f0fa22f9402f863110d2255c44b887d01ea230c04d805d13421d6c3c187b50f961ec4012815d026a2764224810f068227d429e8091026e27d41a0815d000e009c09588870616057c5b7830d0346107c11588a3047a06c439982c3065605dc11d4137807604ac443815f16822c5c5b7841f070606c419583268123279438080ff13c21a1c45182cf162602440478648826b0bf45c4896f13e903d606d89f50989037e4fa88c3026e24e205fc8c30c52258c383899d0352205c05e891d0a8222444a8856081670f6419f85ad03be076c04c848d006501ee5f888e280b31a540e2402b868e)))) (q (q (ReplayFast.packedGroup 6 0x1c0403a89f119fe25541af87d110d2300443f887300162d9453a849b064a11bc20e80e1164a11cc0238d090aa21e1c42d8aa309c6345468e815909ca29040ad808514da221400489f9135e26d44f48963125e05842818a791ada356456c8d2b02720ec2004c9430db605b44df88d90082378c61d8b790012041c6ac872b0e5229e43968b511bb2123c3cc816282db290414389ad110e2f52036c82d105e2bc44d681a702be01b20b1c8c117e904e63568162810b00b44f789f911860a444f489f10fa2363c0848d650aea31dc5f589d510d221fc5b28325083a2c9467f89af136a0d7c4398a75180211bc070804710b62a8c005849b08e615443c384e302b234541438085009e0c142ce83fd0c6102162ba8325005a31dc600846f01c2342468e89ef09ca29040ad80c515b235646b68a7913aa1074592804710b6002c24d84730aa21e1c55184e300ea1c041438c4f135a221c61d815f16e206dc5058a8b16f20214098896b1bc6162c3ca8b510e5237fc39680d91bb204e20b0c9e912aa27e44d789b51186258c47c892f11ce140c6f18df716a21e546ff80d906ba03542fb8dfb1bd2375c6e986b3133623943f589d682b70a1c01481cd009e221a0acc29113f2381c54488f911ea239c6f18df70f2a037c1ae80d50bde37fc59e8dd3024a1fd40abc70d10a104e624785f70271054631d89f2829707f42fd408993e200b44f780b9028e27a44fc89f30c7601d4171814b0111053e36d83fe829b17dc06a414b93de07dc1324147828e27c2084c9f91046230c0844147805a27bc0cc819713d225543e88aa50c7627ca024c7810091048e56a84990245048606f8120827303541ae41379062038209ac445087206d2094c0b5060a0652088c11112f102f609a8324811322244ef406d85960e1a034ca0b029e1702004c72715b2002459c404994f604a2016c003005a01243ce89f080931c044f94027804e27a2016c02d000600f64fc8707014900b601689e9009227d400189f700d204dc3ff840914d2103c20689f910461c1c32c8291132e15740b289f309d627c435d87d1147204342e282d112ae050c044803d065a1ea40368151086e0d6c0c381ad017a150417885228113140427b8088826f18ec4f9408980fa022440f40698e0227ca016c9f9000600b438380a4805b01244fa89f7005a1ffc20486df0a8627c2016c13713f2000c411806913f21c1c4fb8137009227d418a87f3051a27cc46c8349110e13ac0b28003104622543b081b9005a156430140698a6627c2016c9f1005a2a2c3d287d1160201a209bc70113e5049e06f8126824304841ae4135909610f202cc36110960162094c85b025103be07a8d6d14f603bc094c7951546037c59e812786ba37fc09041238f2a2cf406f8dff08ee04862f780d4823b360c30241178e7a37f2082ca110f2d03fe516879681ef35cc6c440f59ae21e22077cd711b1103962c7874481bf38cc39740d99c661cd206ace330bd9033e53289ea8193170c4fc402f805e27aa05fc20513e902ce2ae8426804300840f2407b8ade01ea009c01313dd00d618280348087010c4fb409581021632048c70d01b102061928488807b27a40a1803d05fa0f645a1817f09aa13d2036c7ff100607a41a68ad280d3091407f4065825207aa013c2c3004d01661cf8af480a716f447f4049800608fa019c1f7081e2d02018cc0116be17c46308c6302ce162c39d80e4805f13ac02482fd01aa0a340b94025959e107a006c0f70d1a067a002c9e50b960162001c00300660014006840913f200bc3ff80310e92081c0018005001a27e43838419068e00cc2ac8421084600944f940318ec227e4383875908d61062017c033000627a4002800d13f21c1c20489f51336108421187ff0ab610641a389f3004b065c143816506fa113c5d2400d93e6000c019800513f227dc012802f001a27d44f88235089220b441781bf136a1ffc14f8052801b00344f9402f804a1c044f94025804a27944fb89f9000a1ffc4f8887f0ff62f6c0178033000600344f9402f93ea00bc4cd81bf089208d43f689590b0e20bc41686d5038a1aac4634025806627cc01284a6800b000c0198081000a1d8435989f91336019426f806d050e05942ac8159073a064c018806880db01944fc808113361c1c00281bf089223cc47c882f0a621d5a032c9f90102001404889f7037e1124417882d101e22bc4cd8707129e0c0c25788e70ead0016002863b13e500164fc806513d227cc0408449105a20bc0df89b513e208d4457899b0066000c002809100da07e40fb864100a6277c105406d93e200cc0028091010208a44a68bdb041101964fc897100ca1c044f9406593e2279443f89f313e202044cd89e7012200cc012894d0296072c34f8064800b27c4002863b13e500461a08345002100160198003000a16144fc8081089220b441781bf136a22bc11a89f30e02014e4fc85bf00a50016001803313f20204224882d105e0d1c0df855d04c6094c1248091032e27943b1887f019227cc27284a7000e0a5c0178bdb0822169c4af82f7000a01b2048c033000600344f9408d82be04aa040c9f50066000c00689f280a702f4029407b899a14ec1f0827a80bb1b7c159404187f6014408b4033800627e4383803300ba010423e84188083010431d89f280bb27c44fc80810006) (q (ReplayFast.packedGroup 6 0x21bc07c84730c4a0122013cd8f002227e40ea89f300461c044fa88b7129a110c33f8c010fa234544cd8c4f0b5235946a88dd1005a27bc00482770302229463b81250cce21a44c388e710fe02b41818b6516f230ec5f683ab06d2114c2768131062e02a41d4817d1a161c9c096886f01f211cc03c80ee804b00b44f7807513e600244fb863b02ca15640128043014100964f88e07004a363c01689ef001206044f989f702ca0a1c27581d9002227d4011855905ba1aec24e804b16f2149c5838de51aa227e445b8dd1114a31dc4a683031802024c1d58bed0e9e164451280e5168a2c942548d1505fe154402480f91876079a012c02d13de00240c089f313ee059414384eb03b2008c2ac815d0199008e4fc801113ea22dc4cd802d13de002413b818103761c343858b31130e2ad40568ac2802f01f44fc801113ea22dc4cd802d13de0a1c0048277030202e42bb8b3113860f640dd81250cf60d1c2ae8087073601ec1c5838d058a04bc1de8a4d110e00ec3df81010046070c0334015929e04ca008c09713f2004457089f0802327cc4fc80111186036a008c9f3005a27bc008800913e20a1c13b818113f201d4043801504de02d400b8347075a009445385570a8e0f7c1f080d71691005e00a800913e2004401689ef0fa20a1c00b829102be15745b74015802227cc00489f1005a27bc04387d1050e06044fc81f7002e0d1c1d688a70aae151c10e808a802327cc4fc80111186036a008c09713e600244f8802d13de0a1c13b818113f2004405680b50162279c51c8015004a05745c4834713e2228c28682cf05862f240d582430a7214ec1fe83f90a562b3c3bb882701a205ba00ac9f3012e004400489f113f200b44f780ad13ce28e406d8b790a4e02c405a8d150fa235446c782770302229463b829110d2255c2598be50aba26d44d7887d16ca009c06d89f90522313c4d789b50aba15d46b285270fa20a1c0c088a51802024c21e80c5083a151459287550aa21e04019801502be07dc0c4809b148601bc07c811e80671f4409589ad13b22a2413a8542804f2fb45c4832512d610742a28b25042a154401f80150066057c0fb8de3056e06240138e070136290c61d84530102079c07c80491ba610fc09a80d1109100fe143812b02ba2762012c82d105e1f444aa8979053601b44a1401193e600244f887d1005a27bc1438277030227e44c3826f03ee07e406d810901d600441a3882f105a25e40498b89114614341678bc903560264121838b0a7214ec1fc821b0049004604b89f3001227c43e8802d13de27e413b8181130e0a1c13781f703f2036c08480eb0136381c61d8d151aa2363c63b8a3f021e04944348c4f136a265c6e9887f10e62d941b483a901ca175c0f68b25095208542a8803f1aa200b44f7800903020a1c61d89f313e2025c3e8886910fe2d941b483a904ee09bc62789f9147e26d44c3810f132e21cc0fb81f901d6026c2eb81ed01ca31dc59284a9042a15440928dd304d211e443c88a51512300400888f911b226b45444011887a378c6218c57005a27bc14389f30012060404989f9136a025c084827704de07dc68a8d511b1e31dc279896311ce0bf42eb8df712a62c7400880f9014d00fe5f68b89064a25ac6218c57163a03e40248de3007e236440140eb94820742071cdff1bae02ce6f4809c813304f404c8bc8812f00b44f78287001209dc0c089c313e6050c44382d507de27e407189f1016604245c4815d012d038e06d89f280cb077403240a18846074200bc017003a01f41c2895710d2229c43f80a0814f381c02440a192d204aa04ec0ff17ed02265e78dd71bd2380406c835d01aa17dc6fd8117074e2c1a042cdd3009335942ba804880f701f41cd8376801301ec04480090ffe27a44fc802d013a07f43868085102e0fac1488a8911ea04444f8409d80121ffc288807a810b12f437f407b80f61f444f8407b93e200b44f789f913d202244f98075050e15d46a880090ffe2fac63b895512c202cc07a84bd096e1bfc5a781fd0142010420a807b0c5616c404e804f025209a41f680f101d6038c106821b0a6e029c1a38084808325544fc89f503360c0c4cd804081eb363c4fc835f180204246b289d51512150c68a89650dc61b6c28f854b052221a45b289af10e60c942378a750a8a10740708b2508e603e42a880f5023f216c55184e302b102ce05c83d9067e0b8c08f408993e21f4404489f913ea266c4f486b30b561e9c4fb8165005a27bc14380090ffe253c35089f309d6258409c81bb024a19ec4f1834705ba001c54580b282731ffc0fe870d103212f4428408981b627ca005c9f902ae160c37189f91336160c36d81ee801327a44fc802d13de051c00489f50d66266c45b894f0d4216ac162800b050e27cc020870d0e1602241a382d90a3e0ffc2f0829b066a01d4274830902be0b2c1c389f0811327e44fa899b116e253c35986a10b560104386870b0522239c27486e3122627c2020c9f9021e13fc16c882f11ce23bc14d850f09d1002e31d89f28013022400489f9102e2b9c4f8400993f20544461814713d200b44f789f3001220bc416829b13e225543e8897912860a1c03a806d066a013c28f851314ad00264f985751aa202240a881091aca27e44618d8f028e2fac4ea89e9005a31dc4f782910aba26d44d78c4f050e) (ReplayFast.packedGroup 6 0x37c5f6835d076a035439280b6816727bc2c280b281a300a405cc0db13d502de6ac85ef0152213a05ac8c300c9025e4f889e517b621fc3e8809681670c044f78859138a20e2051c33f0c5627ac0cb828713ca139443f89ad0342237c0af8145029201fc545845108aa2cea048c94d13f2266c32c8353154a22c41a3827513b1003e4f3804b13ee0fec047828913f2266c572831d086a13fc1a589dd01ce0b54007407197b627d44cd89e5016e01c4051845c80e3224444b8bdb03aa279443f89f51336110c05b85b9001602440e287710ef6171c2b186d5016608e2014c9f3005227944f889ef13ea27e441189eb011a266c2c489f7072204344f3402993e627e44fa80b513ee22bc4cd89f113ca02e44f889f9016a27dc0ea89e513de27d44f5808d115e0a1c4b7802905fa27944f889f510fe266c3e8894d0d3e01c41a7832d00420b3c29580e910d102e64f4877513ca21fc4fa89e90d66257c51982a3049d02d64f889ef13f227cc2ac89eb02ca27944fa808d10fe266c1c889e717b602d44f289eb13ea02341c889e7050e0b742ac816510fe01b422780be816b27a43ba86b312be0a8c46d863b017202d205fc7d10a5602ac4a440b98ffe02fa046c1990302023205ac9f705ba13ac35d400b80162792036c9eb02ca156403640b38f4e2152058c9e913ea066c3d3809c80171844005407193ea27c43fc83310f5a01c204bc9f113ca173c3ba82e9012d02b63b186e7035e05c42cd40a793ca27a43ba89f10b9e21fc04c86170506029a054cd650aea0db2043c9f706f60e42029c9f113ea1ebc45b894d067a27c444589f513561ebc4a68845010e0f7402940a793e227a40e085cf12aa0462051c9e510fe0244338851d038a1aac3f187e1158102864f4829b0565027e4f589e701860a3c07e408b93d227c44f2808b011902764f4829b0119015e4f889e90b9e1dd402b813f053502664f286090c79025e19886110a51023605189e8811727c44f285cf11be04fc304829a805b2d8c4f28ad90e4a00b42f840898aea1e1a013cd591ada03dc56a84e30e520474013408793e2222c45c88bb063a2c9c251407d93ee378c2d488bc80eb16e448d807480f72d8c5bc803b0b8101d648a85b8802f01d400b40258aea1e1c012407792aa064203ac16b1bd101764f289e90ed20172039c9e5031e281201cc8350666151c01c406f92aa053c2a1406d8b5a107a021cd590e521af46b6804280cf0b3c0d54043967a0474021401d9a2a33fc6848d1d18022d8c317801c80cb21fc01b87d101ba25e2021cdd700831e644608120807f069c0d28620803b1c9456c80d3076900666b28d5900320072007ca81001d00565b189e513ce2de400a403b96c601cc4f2402d971e2e34536868f1069009e1fa8140804b374c4fa8de315462cf4271879901be11dc06a85ef1182375c2ba8a788047374c4fa89f71bc61294059401d9ada048a00bcdff013900564d9810680230414093400b8ce213e2004c00b13f200444fa80090c022cc457089f0801727c4600802d18ee27e400889f5116e266c4f7828713e6008c005802513ee002413b8181010e009c1d68413130e02b45bc8527114a10f420e8b250a8a155c0328547003a15745ec85e70ade0ccc27285a91bc6005c6c785750e0235946a88dd1002a2fb43a780e108e615443c08a7b19fe011c684885b15462cf46ff809d1bd2375c53c8d6d1ab22b6468a8d1c804f27e400889f5116e266c01689ef050e27cc011800b010e002413b8181024a199c0fe89870aba088405a808d000d00764f88c011c0e00444fa802d13de0a1c4fc88b713e6008c005802513ee16a44cd8de3002e363c00e80870e0235446e8800904ee06044528c770fa207544bd896f002a0ec40138bed075634541d689d5083a15143aa8413164a15444c38049015a04dc07c4025810e27e42ac814b06460492005c9f1001600b44f7828713e600240c0809317560cb468a8023059e30044d28d8f09ca27e400889f5116e266c0128c4f0b5215d43808d651aa237444528c7703aa2d5c01d8de3002a2fb41d589d5083a151459282ff0aa21e0453d803f03560fec2978b7916ca0c5c2f880f90e4e010201fc02d13de002400889f913ea266c45b89f30046009400582870302024c5d5832d0076378c2d48dd1134a363c2ba8d651aa231dc13b870109ca00545f689d50756151417f85510f0229ec3ca841d164a07545ab87d11a2a03146008c4f114a0494434898710fe02b467f8b6516f22ca418b85f10e9a1c9c096858b10b635b43948aa3007d010642d8d59154635b459e8a7901c500fe59e8088802b27d44a687d113f222dc4cd8181149a010435983030f4e1c343858ae51212242c00a829b00aa17244b283870a0601da01dc07513ea0a1c46c8aab042624440b486d50c1e054c0e888870289002e00589f08067164c4a5400b9a2a381c00889f5004a16a44fc88b713e6008c3808d511ba200b44f78287001206044528c770fa225340ea897b0906110c13a8c01012619fc196850d018a0b3c0108d8f0016008c4f982cf13f200444fa88b712de266c01689ef050e002413b818102ca23e41e088ed013e199c5ec8b2303ba0d1c0d585e7058a090c1fc831306360bec0bd84748017378c013882d0356002c1fd852f17da0eac5bc8b6513aa1d3c18b80a90a8a))) (q (ReplayFast.packedGroup 6 0x13fc5a1855d005609d452480070126096c0668b928027004c085402793da27944f487750141003e4f889e513f2003c0138823178d009e013800f13e22794520887f13da00144f584e5000627bc52481f703f2221c4e38641009e295c0e6821d04360aac2868a1f068e02ea013c9f913da27d44cd89e513e2003c43f800503fa27ac01389ef006a27ac4f289f113da003c4fa802713de02341c889e513e227b44fa887f0116279400789f113d627b44fa802713de27ac0c289e5001e279c4f8887f000a0b742ac8a4902ca113c05f403593ee22bc27f81f703f215744dc8641006a0fec0478b1305aa221c540803c806b27b44fa89f113f222bc4f3894d00e100a66b2857510b5009e0148002801f00e44fa89ed000a07f44f889e5006a01143b18027001e0102013c20f0d9627ac07d828d004e279c07e80c100c20f3c057805c808b27bc01a800f008327ac0cb809e806b27b401a800313d500f60028a49020627b44f889e5011e013408a818b0cf2071201ac9ef007227d4520800513d613940cb88871492031c01a804f039a0fb410e80cc807327b401c823f13da000c4f5403993da00140fe89e513de00e44fb8a4913f2266c45784ff137215744f8887f0cb220bc02b818d00d500e64f7803913ca27b400289f110fe27e44cd81fd116e19644178057031a0cfc2ad8905072e1cfc26e89eb0f52262a01cc9ed000a07f402d4033949223644434031980227ac4f289e7136601ea002c9f113ca00144f6805d005e000c4f5402f93f200f408689f313ee10ac4f3402993f2266c383887f104600fc0aa886d0cb620fc02240119ab63594023885b0d7a1ca439584e30021009e4fc810d0005001600289ec802304745a88010800b27cc00289e513e2008c4f289e90eea27e44f8810d02120acc04389e6804727e408681090a2e279a00bc9eb00a227e43e8810907b625544fb83a512c21192007c9f913ca04344f84005800a27ca006c9e5001a07142e5802e800b27c4014800513d2005c013802313de279404789f913d612fc05a8a41001d008e4f2887f13d21dd42e7809913de28cc33c808f07f6008c520828913d62dc40288a810229009e4f289f1000a21fc4f487750b9e02644fc8029002e279c519802311be01fc01380370141009e4f58837148227bc1ab85850276031c051402393f227a41af80770382230c4aa896307fe034a00bc0db13d500160148023002e00144f78a41001f0dac4f5400593f200a4011801716f6023c1fd89ef0512009c6c780d113ca27c443f8c7719fe2d8c1b48e070fa2230c06e8037016a2b84434804b17da0eac6a8834713d630040ae8de308de16440c088a500a2297c0728a25000a126c5a28b250b42154403382eb01060c5c0e280470b8e00bc0078084805f27940e283cb14ce129430881df0e4613ea016c9f9133605e4087401793ca27c4068802713f200a401189ef051227ac2ba8d65005a354463b8cff16c60da460080bd0b22039424d8033164a16842a8878110fe00dc2158de3114a057468a8bdb07f6363c3e8811b1186017c4ed80ab112e19540e28a330b8e2fb42a58ae508de0d2c0708d09008e347442d8aa309c6002c5d58a41094a2764135856f002d002e4f28e07013603243b8800b0122299c042402d90fe27e401b8817133e230c4be402398ee33fc5b1836916f227944f389b313d601642c880e509362294600803b144a2d1459285a113e203440138029003e2eac4f7828702ba14345ed8b53094a15d443f89f9006e34546c78d650fa2046c461852f15c2276c05589d91aa2225c017838f0aba155c2a88de305be0b3c3c0832d069e038468480471a3a216c55184e3004615bc00b8ae50b8e071432887d3125e24ac36982e500e9008e6f18d651aa233fc63b836900b216444528a25168a2c94070804710b6039424d85a10aa21e0455184e30f2a342468e8c4f13de06344f8826d0bce09e461d80390b822b6459c8b110b162d443948dff0e5a03646ec835d004601f40a640178a8e155c4fc8505086a2e146e98ad9167a005a00fc9f113ca21fc4fc89e7006e34544d98b791b1e359463b89ef19fe2d8c1b48e07016a1f44461852f15c22fb41d589eb180221a406e892d1aa202042c88287114a0d1c0498575168a039418b856b164a342402385a11a3a216c2a88aa3003e138c627802d162200bc6f18b51002201042d48a60805f156401789d8804f0fbc06889e513e221fc0148c7713de27ac143818102ba270c61d828104f209cc0598027165e023c0618051067e0ee42be84bf022a19e427d88e307320e540674027989e27c43e889f913d6230c04d8e0716c60da460080bd0b2205f467f894b164a168462189e5023622946b2887f13ce2de401d89b303ce34242d28079003e03546a88575067e01b40238de300e627944f589f9118627c408d87d10136279c06a85751aca22945b18369180202f4621803b03ce33fc2c8894b164a3544023885b067e05f42d08d090b4a01e400f800b17b626cc5bc8c4f1c0e0fbc0378bed0be21c946ac80a909c602dc6e980cb168e09d468a8b53019a00c42ab8039004d01ce43882910b8a225c2ae89af1a2a01cc2eb80071a3a2fb41b28b5f018a009a06ac9f913ca205c4ba80d38b0e0a4205bc9f116c627944f38b7913662f6c0058a670f2a27e44f88e0700de) (q (ReplayFast.packedGroup 5 0x279c00b89ef000a00344fc800f13da07f44f889e5002227a400d89f70066010400089f5002a027200bca3910fe1f442cc8037004e001c00f80b8802b182429240119aa22d8c1b489eb180202f42c880e519fe31dc24d89e513ce26cc5bc803b075e2d1459285a10aa227bc0028c3b114a079c02380891a1200344fc82550496003c70389ed03fa27c443f8023000e20f403680390aea008406d8de3189e01a401682e31672374c5f68725002a041c0f88a67002100364f589e513e200344f6800300ba00ba006c9f913de27b44f889e5001a27a42e787750032005c00c89ef000a00d40fe8041014a27da00bc10d10fe208c04c89e7007e005a00cc00d13d227ac01a89f9001e27c44f280db118601946a88c7719fe2d8c1b489eb180202f42c880e5093627bc0028c3b12962c942d08551149200344f48035001e381c4f689f113ca01041f7887f0032014404780c3097e045433c8a328033378c6b285750f022d8c5f5846f13e227a44aa89ed13ca1dd42e781c119fe279c5bc89b30116237c04a8dd30c2218240798b271a120ba42d286f9076a1c9400c8df70a7e10c2006c9ed13e227940118d5118ee33fc5b1836913d6300405e859101ca126c4f780051876252c59285a10aa2310c524802b1ba622940c08035001e27b44f889e513f2046c7038d6501b600c4028842b10fe378c00689e513e227bc43f83fb011e00140fc81f7149227ac0c080c3111200f45d38351139e018c10e844e801b363c3e880b510d62fb423781e7008e00a40248025001a35b444b8d5916f60072018cd5118ee33fc5b1836913d6300405e859101ca126c4f780051876252c59285a10aa235942ba8781006a036c621802b1ba622940078e070076079c68485a5008601046f1804b189e07240f881670062299c022404b98ee27ac4f78005187600d40c08a490056374c0208de3189e0052022cb390e4a0062021c01f13d900560188d5119fe2d8c1b489eb180202f42c880e50936252c59285a10aa235942ba8781114a310c01d81e7008e00a424c8d0913ce003c70389ed000a27c45ed809700722fb459c80150e4a010a015c9ed000a07f402d802a80830d24019403993d631845a9820d03be107a015c9f913da266c00788b713e225344f789eb030200d400281fd00722aa42a084ff024a00ac2ae8a4901b6024c13a8323003e0fec12d403993de27ac0c0803513da00140fe89f11492036c016c02113f222dc4f5896f086a00b42d68388806b27e44f6800503fa27c44f289f5116e001c4f480b10eea18242f5400793f227b44fa899b001e22dc4f8894d13de00140fe89e510fe1f4402d8aa90a82) (ReplayFast.packedGroup 4 0x9ed000200244f5400193e6000c00080a713d9000e000800313f220444f689f1000e1f744f28617000a07f40de889d13ee0ad421589e6800727b4003800313d5001e4f7800113da00140fe89e513d627e44ce80071022196c2ae89b913ee00cc21584eb02ca0b5c4f3847b0abe1034029400793de00144fc800113da07f400389f711861442003c9f913d606044f884eb0ab2262c2d68ae08003003400281fd13ca000412e800f13ca00144f5800113da00344f88007085627dc005400f892227a2005c1fd0006097405689f9022603b2003c9eb13ca001400089ed001a09744f88003015a004c4f3400196c60da44f58c01017a1644072800d001e35444f6800503fa33fc4f889e513de31dc125825904aa126c4fc811b000201441c889f71bc630ec461894b18862c942d08551000e00044f7800513ca27c40068255072227dc4fc82e313d227b40118010800f363c3e883fb014a071c4ed806500aa2f6c627889713d22fb462b88a502ba001c2378319008e002a008c00d000a27bc0008255072227dc4f889f905c627ac002800d13de096402881e313ca092c1fb808f022a19e44f881f703f2222443f833f13d215c412a824113da001c01e81c5110e0f2c16a89cf104e090c607400193f2003c4f689f113ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404000040000000004000000a010000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404000040000000004000000a010000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000004000000a010000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 76, 85, 87, 114, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000004000000a010000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
