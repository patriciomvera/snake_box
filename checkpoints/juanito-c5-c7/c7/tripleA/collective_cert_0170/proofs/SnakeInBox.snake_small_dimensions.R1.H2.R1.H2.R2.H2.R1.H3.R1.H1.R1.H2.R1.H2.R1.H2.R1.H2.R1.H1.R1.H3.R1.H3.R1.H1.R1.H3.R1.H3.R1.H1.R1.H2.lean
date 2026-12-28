import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10a20c02803)) (.fork (leaf 0xfa1d42e83d) (leaf 0x148860))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf15db256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xc4d82302)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11de34466)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a2334648c5)) (.fork (leaf 0x1a625c4a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1328b4)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xdbdb024a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x133e6027c)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c24847)) (.fork (leaf 0x14621441803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd2d9e244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12964b494)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xb9d6c2d6)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13583a)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xe5dc4250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 2 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x420740c815)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14b866))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12d8aa)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x121892)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13a8c4)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb3d60234)) (.fork (leaf 0x1aa2644a885) (leaf 0x158880))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10c611420)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xdfdb836e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d280)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a25446885)) (.fork (leaf 0x19224444885) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1015fb260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd75a7248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13d84a)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbed7623a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x116e2626c)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14d69328a)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 23 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 11 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11e22c0780b)) (.fork (leaf 0xfe1ec3785f) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf45e1258)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x120890)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x139842)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1a62cc49883) (leaf 0x188709610))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10a60d264)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12681c)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13666527e)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d638c35863)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12f8ae)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd4da2342)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12c651278)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xbc571238)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x114621440)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x129822)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x148e8a288)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 38 3 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 10 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1422741081d)) (.fork (leaf 0x2022043f871) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf8dea25a)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x122894)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x126e4648a)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x11b806)) (.fork (leaf 0x115195) (leaf 0x2bb))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10e615428)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe25bd24e)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13f6774ec)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15a24446885) (leaf 0x153876))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x104e02262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd95ab354)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc1d7c23c)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xeedd63aa)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1478de)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x9a11406805)) (.fork (leaf 0x1fa1f43683d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x12c8a8)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc758730c)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11f637270)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2023fc708df)) (.fork (leaf 0x1a626c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10960b264)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xdcdb224a)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x134e6227c)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x18a25446885) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfc5f125c)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd3da0246)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x12a64d498)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xbad6e238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11361f43c)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xe75c7250)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x146685286)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x13225c0c817)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf7de825a)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xce595242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x125643274)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb55632c4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x10d613424)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xe0dba372)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13be704de)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1722d44c895)) (.fork (leaf 0x15626c4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1035ff260)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd85a9350)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x12fe584ae)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc0d7a2f2)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x118e2a26c)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xecdd23a2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14fe9828c)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x15e23c1780f)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf55e3258)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xcad8e240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12263d272)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16a25449885) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xdedb636a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x13866927e)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1021f43c875)) (.fork (leaf 0x18e23c43883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xff5f725e)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd5da4346)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12d653278)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbdd742e6)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x115623444)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe9dcc252)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1458da)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14622c42883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12e82c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd1d9c244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x128649490)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xb8569236)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x110619268)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x141e7c284)) (leaf 0x1fe37c5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1822f45c8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x106605262)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x12589a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc3d8023c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11c63126e)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf05d9256)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x153ea028e)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 5 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 46 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x5209404805)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xc6585308)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11ee36270)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1a625449883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x108e0a264)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xdc5b124a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1e22043886f) (leaf 0x13466127c)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xe21b42884d)) (.fork (leaf 0x14a25442883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xfbdf025c)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x123816)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x129e4c496)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x11c808)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x112e1e26a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xe65c5250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 64, 120] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x7a0d40e815)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf75e725a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xcd593242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124e42274)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb45612c0)) (.fork (leaf 0x1aa2744a885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe05b9370)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13b66f280)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x16a2944a885)) (.fork (leaf 0x13623c4688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd7da834e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12f65727a)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbfd7823a)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x117e2826c)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xec5d1254)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1468dc)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 36 3 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12223c0880f)) (.fork (leaf 0xfe1dc3783f) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xc9d8c240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12163b272)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x13a25449885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10ae0e264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xde5b524c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e220438851) (leaf 0x13766727e)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1021f43886d)) (.fork (leaf 0x12e23c44887) (leaf 0x1508f0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xfe5f525e)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd55a3344)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12ce52278)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbcd722e2)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x114e22442)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe8dca252)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x149e8c288)) (leaf 0x20238460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 22 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 10 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe21a418829)) (.fork (leaf 0x14621c42883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf95eb25a)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xd0d9a244)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13b8c6)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb7567236)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10f617268)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1428d4)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x19a2b446885) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x105603404)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xd9dac356)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc2d7e23c)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11b62f26e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12b8a6)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x15369f28e)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xb21240c809)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf3de0258)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xc8589310)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11fe38270)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x119882)) (.fork (leaf 0x1a626c49883) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdd5b324a)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1e22043886d) (leaf 0x13f84e)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ca38c32863)) (.fork (leaf 0x3105209411821441004) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfcdf225c)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd45a1340)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13c8c8)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbbd70238)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x113e2043e)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe7dc8250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1448d8)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021fc3e879) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x10813d) (leaf 0xf85e925a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xcf597242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x126645274)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb65652c8)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10de14426)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12789e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13e6754e8)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x202384608a1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa213425845) (leaf 0x131832)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd8daa352)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x1306594b0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1378be)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x150e9a28c)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3205c0a813)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf5de4258)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcbd90240)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12363f272)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11a804)) (.fork (leaf 0x16a2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10be10266)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1408d0)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3185309611021c41006) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd65a5348)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12de54278)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x11d88a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1368bc)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14c69128a)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 7 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xa213424845)) (.fork (leaf 0x14624c42883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfadee25c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd259d244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x128e4a492)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xb8d6a2d2)) (leaf 0x1ae2dc4b887)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11161b268)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x142e7e284)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1422444788d) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x107607262)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdb5af24a)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x13365f27c)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc458123c)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11d633270)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf0dda256)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x1546a128e)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 2 4 (by decide))⟩,(up h 75 [67, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3205404805)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf15db3b4)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xc5d84306)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11e635270)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1c2364688c9)) (.fork (leaf 0x1a626c4a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x108609264)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xdbdb035e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x133e604be)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a32c2684b)) (.fork (leaf 0x12a23442883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfb5ef3dc)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd2d9e33a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x129e4c276)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xba56d2d8)) (leaf 0x1722644a819)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1358ba)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xe5dc4386)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x144e82286)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 2 7 (by decide))⟩,(up h 76 [74, 92, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1322540c815)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf6de625a)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xccd92242)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x124641274)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xb4561234)) (.fork (leaf 0x16a2744a885) (leaf 0x158900))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ce12266)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe05b924c)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13ae6e280)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15a29446885)) (.fork (leaf 0x19222442809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13d8ca)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbf57723a)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11762726c)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12a8a4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14685c)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 20 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1dc3785f) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf45e13c0)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xc958b240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x120e3a272)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb155b2b4)) (.fork (leaf 0x13225449885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10a60d418)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12689c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x136e6627e)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1021e438869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xfddf425e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12c6514a0)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbc5712e0)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x114e2226a)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1298a2)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14968b288)) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 22 2 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c628c31823)) (.fork (leaf 0x1021f43c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf8dea3d2)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd0599244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x13b846)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x11b886)) (.fork (leaf 0x16e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x134838)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe2dbe24e)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x142854)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x15a27446885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x105603262)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd9dac248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13165b27a)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc257d23c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11ae2e26e)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12b826)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x152e9e28e)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 5 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 46 4 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11e21c07807)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf35df258)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xc7d8830e)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f63746c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x119802)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10960b414)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdcdb2362)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x134e624c2)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1b634c2d853)) (.fork (leaf 0x3105209411822042804) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f13e0)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd45a1246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13c848)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xbb56f238)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2026a)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe75c738c)) (leaf 0x1161b9)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x144858)) (leaf 0x2023fc708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 31 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14226410819)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xf7de83ce)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xced96242)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x125e44274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb5d642c6)) (.fork (leaf 0x1aa2d44a885) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x10de14266)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12781e)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13de744e6)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1822e450899)) (.fork (leaf 0x1962ac4788b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x103e00260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13065927a)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13783e)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xed5d3254)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15069928c)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 40 4 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x19e23c2780f)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf55e33c4)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcb58f240)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x122e3e272)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb355f2bc)) (.fork (leaf 0x13a2644a885) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1338b6)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xdf5b724c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x140850)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1021fc3c877)) (.fork (leaf 0x14e25c47887) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xffdf825e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd65a5246)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d6534a4)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11d80a)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13683c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea5cd252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14be9028a)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 10 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xfe1dc1f837)) (.fork (leaf 0x11621441803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfa5ed25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd1d9c336)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x128e4a276)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb85692d0)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x110e1a268)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x128820)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14267d284)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x15a2744680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x106e06262)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdadae24a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x132e5e27c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xc3d802fe)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x138840)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf05d93b0)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x153ea053e)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 2 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 46 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11221404805)) (.fork (leaf 0x1fa1f43685d) (leaf 0x156ea654a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xf25dd3b8)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xc6d8630a)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ee3646a)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1847012aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x108e0a412)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdc5b1360)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x1346614c0)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x14a25446885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xfbdf03de)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x123896)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a64d276)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11c888)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f26a)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xe6dc6250)) (leaf 0x3703e05c8b61682a04c038)) (.fork (.fork (leaf 0x10c177) (leaf 0x145e84286)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 31 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 37 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 15 5 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x13a2540e815)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf75e73cc)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcdd94242)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x124e42482)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb4d622c2)) (.fork (leaf 0x13a25442815) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10d613266)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe0dba24c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13be70280)) (leaf 0x2023fc7d8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da3345688d)) (.fork (leaf 0x15623c4688b) (leaf 0x152874))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd85a9248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12fe5827a)) (leaf 0x10f1f5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc057923a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11862926c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xecdd2254)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14f69728c)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x14a864))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xca58d240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x121e3c272)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2744a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ae0e41a)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xdedb624c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x137e6827e)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1021fc3886f)) (.fork (leaf 0x18e23c44887) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12ce524a2)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbd5732e4)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11562326a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe95cb252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14585a)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x10e21441803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf95eb3d4)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd159b244)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x128649276)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb7d68236)) (.fork (leaf 0x16e27c4b893) (leaf 0x63e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10fe18268)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14167b284)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15a2344280d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x105e04262)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x12581a)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13e84c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xc357f2fc)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11be3026e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xefdd8256)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x15369f53c)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 46 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1322240c809)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xf3de03be)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x120810)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11fe3846e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb0559232)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x109e0c416)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xdd5b3364)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x13f8ce)) (leaf 0x1fa3ec768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce38c33863)) (.fork (leaf 0x3105209411021441004) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12f82e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12be50278)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xbbd702de)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11462126a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xe7dc838e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x148689288)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 43 4 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021fc3c871) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf85e93d0)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x122814)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x126e46274)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xb6d662ca)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x2b9))) (.fork (.fork (leaf 0xea15429845) (leaf 0x10e615266)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe1dbc24e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13ee764ea)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a23445885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1318b2)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd95ab248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x130e5a27a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x119e2c26e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee5d5254)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14785e)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1a624c29813)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12d82a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x121812)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13a844)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11a884)) (.fork (leaf 0x16a2644a885) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10c611266)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xdfdb824c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x139e6c280)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231444885)) (.fork (leaf 0x19222443885) (leaf 0x151872))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x124898)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12de544a6)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xbe57523a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11662526c)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14ce9228a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 39 3 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 29 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xda19426845)) (.fork (leaf 0x12621441803) (leaf 0x14e86c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfadee3da)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd259d338)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12964b276)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb956b2d4)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x111e1c268)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe55c3250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x143856)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x340580a012223044010) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x132834)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdb5af35c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x13365f4bc)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xc4581300)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11de34270)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf0dda3b2)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1546a1540)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 2 5 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25e2660ccc112dd39a64c98991125e209c4984e639cbe398c49f4e5f9cbe39544944e5f9cbe331c48c4e5f9cb6397c4844e659cae399272dce571cb623da72bce571cb2238a72bce571cce394c46688cf118a231c45b88a3113a201c44f4e659cca396c72f8e631caa331c4c78cc112de26344bc897711ee242448c8929127e256449c893b125e24c44938917120e23d447688ef01fa13743ec4cc19cc6395c72c8e5b1cbe331c72a8e5d1982398449e88cd12ae238c4b888f712a6242449c89191251398e7318e551255398e7318cc71235398e72f8e631215397e72d8e5f11f5396e72d8e5911c9396e72b8e5b11a5395e7338e571171399e4588e2511653986730895e9ccb399472a8cc71cc6397c72c8e5b12e625d44af8e5d12ae330449e892b1236242c47d88e511a23986462880f118d33064af892f104624c272ec95f128a20a44a34e659cca397c7318e55198e396472b895b12ba25144a38e5d11ca23ec485891b125624f449f892f1252246448488f711c6330445c88cd016e2312660c8b1198222ca72ece5b1cae234446988c7117236044594e659cca39546638e631cbe396472d8e571ca625044a1892f1256246c48588f911f623b447288d111a6231445d8015113a228a72fce591cbe239a72cc8db1c4e2372732ce551cca24b272ac91f1c622482732ccc71cca2472663c90f1c522442732ce631cca2432731ce631cbe23f447f88ed11ce236c66388dc9ccb399473189009ccb399472a88ea9ccb399472c88d89ccb399472e88c29ccb399473088ae9ccb32d4659889a9cc7395472f88e89cab396472a88d69cb3397472c88c09cbb398472e88ac9cc332cc65888989cbf395472d88d49cab396472a88be9cb3397472c88aa9cbb32c465788969cb7395472b88bc9cab396472a88a89cb332bc65688949caf395472988a69cab32b465588929ca732ac65488909c9b39346324e519c9a318a727cc611c9b1fac62f4e419c822c72725ce41163539267208b189c8f390458b4e459c822c52721cb131c831f8c5884e3f801221440054e3d8012213c0054e3b801221340054e39800a212c0034e37800a21240034e35800a211c0034e33801220cc0054e31800a207c0034e2f8002206c0014e2d800220640014e2b8002205c0014e29800220540014e27800220440014e258002202c0014e238fda1f943fe4e218fd61f8c3fd4e1f8fca1fb43fc4e1d8fc61fac3fb4e1b8e5a002a70cc72b0015385e394800a9c2b1c9c0054e138e4a002a708c7230015383e390800a9c1b1c7c0054e0b8e32002a704c7170015381e38a800a9c0b1c4c0054e038e22002a700c70f001537fe386800a9bfb1c240054dfb8e0e002a6fcc705001537de0058703001137d60058701001137ce00586ff001137c600586fd001137be00586fb001137b635780069bd71ab40034de98d56001a6f3c6a9000d379635380069bc71a940034de18d2e001a6efc695000d377634980069bb71a440034dd98d1e001a6ebc68b000d375634480069ba71a1c0034dd18d0a001a6e7c0070d0600126e6c0070d0200126e5c66f0005372633680029b8f19ac0014dc58cd2000a6e1c55f000537062ae80029b7f156c0014dbd8a36002a6ddc519001536e628b800a9b6f14540054db58a26002a6d9c511001536c6287800a9b5f14340054dad8a16002a6d5c4f9000536a627b80029b4f13d40014da589e6000a6d1c491000d368624780069b3f12340034d9d8916001a6cdc489000d366624380069b2f12140034d958906001a6c9c481000d364623e80029b1f11ac0014d8d88d2000a6c5c4670005362623280029b0f116c0014d8588b2000a6c1c4570005360622a80029aff0d1c0044d7d868a00226bdc343001135e61a080089aef0cfc0044d75867a00226b9c33b001135c619c80089adf0cdc0044d6d864600226b5c321001135a618f80089acf0c740044d65863200226b1c3170011358618a80089abf0c4c0044d5d862200226adc009061e002a6acc009061a002a6abc0090616002a6aac0090612002a6a9c009060e002a6a8c2e50009353e17180049a9b0b840024d4b85be00126a4c2dd0009351e16d80049a8b0b640024d4385ae00126a0c2d5000934fe15f80049a7b0af40024d3b8576001269cc2b9000934de15b80049a6b0ad40024d3385660012698c2af000934be15680049a5b0aac0024d2b85520012694c005054e001a693c005054a001a692c0050546001a691c0050542001a690c005053e001a68fc005053a001a68ec2910001346e14780009a330a340004d178516000268ac1a30001344e0d080009a23067c0004d0f833a0002686c1490011342e0a380089a1305140044d0782860022682c1410011340e09f80089a0304f40044cff8276002267ec139001133ee097800099f304b40004cf78256000267ac129000133ce093800099e304940004cef80ee0012676c075000933ae039800499d301c40024ce780de0012672c06d0009338e035800499c301a40024cdf80ca000266ec0630001336e030800099b3017c0004cd780ba000266ac00100b6000a669c00100b2000a668c00100ae000a667c049000133360238000999701140004cc980860002663c0410001331601f8000998700f40004cc18056000265fc029000132f60138000997700940004cb98046) (ReplayFast.packedGroup 6 0x3f6e2a9854f1c2a3bfa7e6cfcd019a20747ed500d8fd20df47b18d6104fd402e1dd83d6a01306ac0de859ea00f1f6c0d581dea00b08d430287dea00708ec3f090018c1a1f727ffc09b00fa03527fec7db1cf2166a7fdc7cf0e6e1e6a7fcc0ef1ea638727fbc6130c161f740af81b91eb533163f4827f198a0a227fac16502d21fca7f9c287107e0a0a7f8c5e30c0618927f7c7dd1f9607fc05281650fe53fb624c856d0b353fae6b1832b03093fa63ec81191042046a7f3c7d708a6217c2264fe5806201f40684fd39fa61dbc3ee4fe38fb2014c08c4fe18fba06f40ff4fdf84fe1fa27eec2cb1c393f6e0468e1c9fb31ddc1f987f09faf0ea41ea4fd585021fa27e9c3c30fdd3f4609087d89f9f1f747e5856f037a1f7a7e6c0cf1006034a7e5c1fd0fb93f2630586030fba1f7c0de81fc9f8f0f5c3f74ce38fba338c67081fc9f8b158c2b48fc3843a1f7a7e0c7e9049a09fa7dfce6f00a63e343f44fbd848609fa7ddc69d0d36387a7dcc7d909de21842764fb7822e1f627dac08700f638727d9cdf71bde0dac7d387f09f631fc43ba86030f921f027d7c2cd05a61f9c33c86569f5b09643f34fab8e8e1d0c7114fa983f61f727d3c7530eae388a7d2c7d91eba387c26384ee9f4711e47d0c73d0a9d3e7e33c867d07353e763f087d30c3d3e6e37788890ded3e6673c808b0b3d3d562948f549f2f0cbc0c14f959cf2075c294859e9f271d2c3a28e229f230a541cd4f8f8fba08ec7c34f8d8e72153a7c5c14d02aa3d8a7c4c2d10fcd3e1e0fc87dc9f0b1f5c4048f8380361f5a7c0c6c51e653dd67ba8bc49eff3dd45e14e3d9c7a30927bece3d184d3dee7ba8bc69ef33dd45e44f779c7a30a27bacbbf1c6e2f0271ecc211c7a308a793c5411e4d3dce0c4883503093cf679e8bdc9ee33cf45ed4f6f9e7a2f7a7b6cf3d17c13dae624836b18953da60ec87da9ecf38ec18d4f659aa238727b1c35f06ae38827b0c6030c4d3d7e2ef87de9ebb125c2548e1e9eb708043ee4f598a9e15647088f269eaf1f6c1d581d89eab0cbc0c24f378fe2108479b835f1c413d4e26580f10fbd3d461d28835073d3d3e33986ee9e9b09743f34f4b85920b0c70e4f498bca18043134f478c16189a7a2c7f11a6634d42124f438aaa21bc2a94e9d8fbe1f742ba8e9c9e831ac435b8e1e9e7f1f6c0d58e989e7b2f5c71c8bd89e770ecc79cc7630fb53cde2108d7508493cd635d8f338e7a1e6a798c6d11c3d3cbe35986c31c3d3cb60a6815f03113cae3f887c10f7e370c6e587f49e531efc3f84f278a72388a792c5630bd21672791c181030633f4790cd6b1c413c7e19a803903013c7639f83550fd13c6e6b98d7907453c663a38757065e3c5e1d1884507393c566ef8f139b26387a788c7dd0b7a16dc2b38f0f9bbe387a786c6cb1c3d3c2e3ee85650a6216f2784ce790a52075c2cc4f07846a3a52782c53b0a8a388a781c2f705e61bbc33987e89e0302140ec4eff8a4e147c7114efd8062022c0664efb87560ecc3d04ef985a61bc277bc5010fb2014c04181169deb0f9c3c087f09de71fc43b887c90f8238343d04ef18fbe1dec26a85de9ddf109c3f84eed9c7a3882775c53d0a3e155a774c1dd0fb53b9e21287f09dcb127c2cc4ee38fc204dc30f4ee18c3e1f8276fcca7196d3b766528cb69cef39dc5cc4edb9cee2e5a76cce7717293b5e73b8b929dab39dc5c84cc199822972769ccc114b53b466608a589d9f330452b4ecd99822952765ccc114a5399673289f09cdb39b44ee4ec99cda276a763ce6d13b13b1673689d69d8739b44ea4e699cd226da760ce6913693afe73489b29d7b39a44d84ebb9cd226ba731ce6313493ae673189a29cbf397c4c34eb79cbe261272dce5b12a13ad672d894e9cf739ec49a4eb39cf624ca72ace5512493ac672a8922998f331c48a4eaf998e244a72bce57120939d673a88f29d5b39d44784e599cb22382755ce5911bd399e73388b69d53399c45a4e539ca62292753ce5311453a96654888e9d471fb43c14ea18fda1d9274fc7eb07893a763f581be9d371bbc3788dd3110e387a74cc1e10fb53a5e3eb80170ffe006274ac6270fc13a4e00f87d69d230eec3ee4e8f8ac615bc746c1ff0fb93a2e0538085058a034a744c6d10d313a1e3f386770cfe1fa4742c24304b13a0e35f85ff0f353a063ba879c9cff0d741b28e209cfb1f6c04281dc9cef2e347178b8e9983293c7168a509cc7397c4c58e631981397e72d8e5f1ced398e72f8e6312b1396e73d8e5b126d397e72d8e5f127539ee49789311cf302243ec84a7011e1f5a73bc95512d625b472e894e9cb7396c72a89269cb7396c66389169cb7395c72d89069caf39d472b88f49ceb23b44778e6f9cde11ec3ec4e6f80aa11dc3eb4e659cda39944ef4e6d93a238cc4e94e659cca398c72f89cd137639cc736896f12ae25644a28939016a24ba736ce691cca395c72d8cc71cbe39544e68e73139e26dc73889a3131239b447a89071cde245c493893a9ce726f44dd882b12bd39c64de89bb132220c44c94e6f9cae396c6638e55137a26ec4c4898b12ee25e44b589551cda23d44838917124e24dc497893101e6135c3ec4e6d92f225dc4de89bb11da23bc07a84d90fb139967348e65137139a64d58e2b135939967328e5f1cc6269c4d48991132639a449c895919822624735c977105e)) (q (ReplayFast.packedGroup 6 0x3bde2848ef69cd339a43ec4e739ce61f627e9c7771fa546d60ee87da9fe73fcc3f44f859f0a3a4a8d9ce3905cd46c671880789c4f389c02551af84421f7a8d6c21b0fbd46ae10b87dea35310843f851a78c4a1f82716ce2d0ac1469631187e0a34718843f051a18bb61f7a8cfc5dd0fbd467614287e8a337096c3f3519987aa1fba8cbc7bb0fe1465627787d8a32700643eb51918b6e1f728c7c5e10fbd46362da87dca31716fc3ee51898b7a1f728c3c5b90fb946162ce87da9d3f430c74f51839c4e11b28c0c6650fd145fe719851ca2fb38dc34c517b8cb21f9a8bcce2508b945de7158130a2eb108c3f8517384321f7a8b8c41f0fe145be21487f0a2db19743f3516b9c761c2a8b4c1db0fb538a67148066a2cf0f643f7516587ba1fba8b1c4ed0fb1458627587d8a2bf114c3eb515d88a21f5a8adc11b0fb145662cd87daa2af16643ed5155823a1f628a9c11f0fb1454614187e8a29f38d4158514d85121fa28a5c1190fb1452600e87d6a28f005c3eb51459c5211fa8a1c65b0fcd450632b87e6a27f19543f34e099c2a382289ec7d90d7e1404277513b836215d43ee4db78fbe36d46db85e0a2731e743d686f8a26f1f641798fe8a26b1f842f985010c49370e6e187490fe944ce32f87e8a26319e43ae4ef59fb23bd43ef512f8fd20a0413f82971ca544b604d80a71c3944ae71a868c9d0b1f9c166829500663a12894cd411a8e406a83cc74d0e9e1fd284fc75b0eb21fd2704ce09213d430e8619078a24f0cbc0c051259c5a0692891c7cd1d0544862b18fcea23f39bc23a827e9ccf399c465511d94be298288dca5f14c5446652f8a64a22f2acc55b511595662ae2889cab3156942368468ae0a2234234571510fa11a2b7a845d08b15e144368458af2a217422c5775089a1122ee2884d089176d421e8438be8a20f421c5f35085a10a306a882d0851839420e8418c2ea207420c6185081a10230e2880d081187541ee83d8c6aa1ff41ec636505da0ba31d287ed05d18ed41f683e8c86a1f741f464450f994be299a87bca5f14d143d65598abaa1e72acc55e50f195662afa877d08d15c943b68468ae6a1d7423457450e9a1162bd2873d08b15ed43968448bbaa1c742245de50e1a10e2faa86fd08717d943768428c1ea1b7420c61950d9a10230f286bca5f14d543568458af8a1a741f46454e6d9cda27ba868d07b18dd433e82e8c789ccb399450350cd8a9214f471150cb8fb6429c2cc84ab1c3d43260a581511c41431e1cd83a3052634543f950c59a7e34d406950c3877a1fba860c37106e6388285fc6350e661c2a85ec439086a1fd285dc0390076195285cc7df014e07b485bd015043942d606a81e5031142ce3ec82ed01d20472858ce7909460334857c0310fad376e3ed80951dd137663f88dd91bb61efa856c3db0fdd42ae29785231c4542a604180cca14f1f6c2ce8d990b3142967048e22a147024470e50a183020544791509f9b6a388a84ece151c45426e3f883e50fbd3f4e7e9840f0f8542663f88fd3204d425e6cc8f5ea12b366c6ce8f5ea12702140664f579eae3404774509181023872847c5630b3d3ae622787d69cc71aec3e3879c9d4f1fa4175901b1ca7097c13287f29ce7350c6a8811e9cd335046a5811e9cb311bc2a9854f0a563c1273ac5390aad40063ec9001023a39c60768e1c9cc339844b34e659cca39b67368e711cb639ec72a8cc71cae39d472c8e671196231473489c913763ad405d89449ce339c472f8e69139239cc4b34e719cd2272c76089c91ce2267a730ce611cba3ad44b44e619cc2399c4658e591cea395c6638e551cf639744a54e679cce394c752888d11163a9c44e8801113d39a67348e631d6e25e44bb8eb9132220bc4c9508d95b640cc56e508b8fc22bb48028aeaa1132ecc71a8bb4a10f421c3f486bb17c9421e84387d917ca0bd45f1508797ca1b1c5f15085982e38ec60c5083985a41246155081986a38fc61b507d9906321483e907f8efa1f7a83ecc851fb2320a83dcc670fde3cec634505d98e231cc82e90799fa61fc282ed05d0fdd41de0d581dca0eb3d8c777507382de059c3f95071963e18c4590506f96662cd4325863f0fe941b600e8011001a1fca81ac0310301349e04f80a50fe534a63ec8d291a4e348c1119034a0d7403c0c150698b761f72833c7df09a215b47af50658fb239bc23a8fb701061f5a82ac7df0c024152831ce391c3d41861ee83bb2081417e2b481bd0fb9417663883bd18e5416e2cf87daa0b3326464e505787760f7282ac5631ebd40462b19010a0a71fbc1df83d8a0a31d8c1ff87a0a09f087c3ef5045810a4112826c16102ba1fca825c16302e23882824c3310fdd411e3f4866311021982822c0390199410e22587d6a0831fc47e9903ca07f396473a503d8f821fc281dcb1f0c722c8281ccb33166a094c12a87f2a06f06ac74c50358fb2405470e8081023940ce2fd87e0a06334dc7e5502f8fb23edc08d8095202940b625984b51c3d40ae1f88e1ca053014c0498fb6a04f1f0c3f850258cc61fa2811c7bd0fe140063ec808101c60472802d005200140861d983ab0f3d407e3e9901d8cf21bba80dc7e90506202414450198c06182c3ef81ab0fb9405e0ef87da9f9b3f3405380cea02b03840748e1ca02719d438d875ca0231f7430085c10b79403e0b5815f1c41) (ReplayFast.packedGroup 6 0x47e669f8f5aa3ef312c3a88c48a0e7093c7b3504da09a41cc71051f59ec21f7a8f9c5411c4547c636d8e1e9a5f34bc70e51ef968a2d047568b5916aa2dbc5b590e723db43545d28ba31d564424604908aa3d70f047e3509b8c02182c84d51e987c20fa48f3c7f123cb180c3ef51e3a01e061a8f0c0350fad477e1e090aca3bb1f9c22f91431b0a3ae28edc7ef218a47661629166a3af35dc79151d5859e1fba8e9cf9f23a30a6c3f34ed59daa2e7a8e7cb4f16d147365a78b64a22b2c9459b4eaf9d5e2cf2721cb251679441e8838e42a217442c7214f7d9efa44528e5ca852229444e7be9112a0f72a14889511da23a29ca762ca0d144944068808a2aa1b728345154f7793ce27e2761c9e713fd43468688ec29d773aec7614f759eea3abe7578f719ee2441e8838e3d9c7a3df67be8f7721b642068409101a202436686c8ec521a241ea85fc71d217d395e819822aa1a339848684e679cce395a75ace671d69396e7338e5aa0ff399c83f4f759cce3dd2757ce671d5d3dc67338f70a20f399c8834e3d9cce38f27bece671ef93dde7338f76a1b7399c86d50819cce4202880ce672201436673390d89d8b399c762507b9cce41ea868ce6721a140fe733903ea0bb399c82e4e619cce39828e4c6df0961471e3c38784a38b1e1c3b351c3847a0f1a8e0c305016546fe1ba819a9cbf0dd40bb4e5b9cb6397a83fce5b13013ad675a907ea07f40fc4be505da0ba25f272bce5712f941fe72b89829cc3395c73050d3a1a63252752d0d3192539366288e4ca21f314c887511998a2443a86ed0dd188d422e8458c46a1c7438c88c4eaba1c62ff2886d10d17f939de5ba8e76a1d32dd48744ead96e643a2663cb4916b93ac65a38b5c9cab2d245af4e419c822cc2875ce41165d3dee7bd8b2ea1e343c48755087a10e43aa79ed0f11e793ace8438f3c9cf729f454a50ff94fa2a5a660ca3519813b0651b8cc09ccb399450e4eb79d6e3b0272fce5f21fd40fe81f89629caf395c4b1505d9cae4172765cc9719393aa644e8ea8a237227c75450cf913a433a87bc89f219d44168828c44a10b421462150e5a1ca43da88cd0e517fd44268728bf8a113422488450f9a1122fd287bd08917f544268848bf6a1af44245f94e579cae252a72dce571cb540fe72b903ea1a7320486950fb98fe43ea83ecc7d20f9393662e8e4ca21f316c7264e5198b23942727cc571c9d437660790dca117303486e50e39752438a886cba721c539de5c58e76a1d32e2473b4edb970e3b6a873cb851db53b665c18ed8a1ab2e0476c4ed796fe3b5a7bfcb7d1dad3b565bd8ed49eeb3dd459c4eaf9d5e2c9a7baceaf164539065878e409ef72c347204e4b9616392a7bccb091c9539265838e489c8b2c147244e479606391a7b8cf711c89390e57f8e449d5f3abc7214f719d5e2c02875cad921d53cf656b90eaa1db2b548764f6f95a643b2877cad121dd3db656790eea2232b34888508d95964442883d1072119442e563908c9d5f3abc88551079d5e2b22878cab121e1421e55790f0a1e72ab487950e1955643ca87acaa921e9437e55390f4a22b2a9488a51179546445271ece3d222d444e54f91169d5f3abc8894e3d95423abe7578a829efb2a1c757ceaf14e13dde7578a74998329346604ed394963b4a841ca491da53b465238ed0a20729147684ecf94863b3a766ca411d9d436e86d8ecca23b28f47664eaf9d5e447286dca3f1d5f3abc5115081944e3abe7578a0aa203283c757ceaf13ed43664fd8eaf9d5e2792762ceaf13d13b264e38ec89d8f2714763507ba0f63b12761c9c11d893abe7578ec2a0f73abc4e14ec193423b0287fc99f1d813afe4ce8ebe9d7b266c75f50d1a1a23af275dc9971d793abe7578ebaa1a32664757ceaf12f53986757897e9cb7396c7304eb59d6a3982757ceaf12c141764b28eaf9d5e252281fceaf1299399e733903e9dbb328476e50fd99463b72754c88b1d51433e4468ea89c9b39348674e519ca243f2727ce4f20b9393672690d09ca3394487f4e4f9c9e41ea86ed0dd21b144168829100a10b421484050dda1ba436a882d105220542168429082a1bb43747bb5105a20a3df2842d0851c79437660a90dca20b304c882508598224212871d0e321bd439687290e0a11342248435109a212441a871d0e31ed943968728f6ea113422479e5109a2123dc2871d0e317a943968728bd2a11342245e85109a2122f3a871d0e31ef143968728f7aa11342247ba5109a2123dfa871cbb121c543965d790e4a1132eb4844510997564422721cafd1c8543ae87590d4a1db43b487350efa1de43a2888d11122194236846908aa217442c562910ea2272a748894cc19982435a769ced321ed3b4676890f89d9f3b3c88c4ecd9d9a446a88ed11d14763b2a761c9bf1d853aee4ca8eba9caf395c73d4eaf9d5e3aca72bce571ca93abe7578eb09caf395c6634eaf9d5e240c75688c91d553aa67548ea511413f667ec907ea37b1a843f351bb85961f7489682c51c3a06bc1e88fca9dbf327c76f8c9b1932325c76e8ca310ba3282830d0610fdd42e60f290b8a01b0e1c80650bf8a5642fa832c47920c942c624e90b0a0ef41dc3ed4fed9fda1f6a7f8cff10fc13fee2fc8ffa9f9340147e44f499e921f82792cf250fb53a1e33c8e86a37339e425651b79cf212ba744ce371d11))) (q (q (ReplayFast.packedGroup 6 0x387c3bf8f28a56b1f648ad92b525354d3629f85370fe94bfe737847525fe3eda790cd791e4146863ef919f10ee46829a5d2850fad36a61af8325074546066f291809bbf377c6d48e1f0d921fd29a4c62b22553b5e7bf8ed7258e473275bccff1c4139ae3bd879ca27706dc89d87de9ccb39b45048e649cb7485c72d8993132239ac75b52c796ee4b1c5bc534797964d1c3f391d517994d1e5e586a117994d166208f1d187d39b67369343a6861f5c4f1815713c14d0e4f1852d13c13ade83f8eb6a58327d429889f2a45f48bc96087e6a6271f7c3f8931320794d061668fc6a67f03b42688e1d1c6e3d02666c0a5013e44b46988ccca66b06bc99a4fbd852a3ef43f4533d963e0924590533b82b23d9a85bd0b70fbd4ce6439879e9f7b014c7de4cc39f6e330c8aa5337859a466299ac09b1f954cce0c887dea663033406a8d37265f33a470e5075a0ea1fc2996d0cf08763aa2995cec522394ca60498f68a64f1fa470e90a504c64542992cce51f954c8e3eb8243228d4c867ea883d22a14c7e8ae8d9720854c7628286eea637141498c4cbb99761fca98cd1d307354c5e4bc84d112ed4c566bc904ea6273ca46ff8f0d1e4e467c6d0918ea623367c6d18f5ea61f1b3c794530da61a1f7a862c7ef218a0b147e3530d9e4e463a985d24323114c261628e1ca60f1cec7ac852124b14c1686493039ad23a32980c3c903963a3297fc2f30fd14bf617682f122594bee0f68182a5f30efc74651d3a3a61bba97bc6710da61be297ac4730a4a153a95cc32b25714bce37988830de94bc63f883af1ec63bbc1e583a4a5df1fc41dd81ad20e94bb68b08d9522c5493e3ec84731f7245846f4924ea5d71f6423984a322c14ba66b7920ca5cf446463d8ea4a47f1f7417f82fd247d3e461968f90a5cb312c9078c489d572d145ac8b6f21ce43a45d28eab23de422c5948c091c8e44248468ba3222e43545448b6b14ee2d547668b3f14522cd4599864924394b8e92992bb01323872970c73b24b23c1429a87f4a59b300496652df973a19f45cd4e858fce0cb4742520fa41e39fa96ecb3510822cca96dcb1f04a22c8296cd07b22154b5e536913b14dd4b564bc84cb12ed48c68468a292462445a969ca77151148c69188a88a5a32fbc5f892cf85fe0bf470e52cb96c64b2c5b052cda4da47ba965c2691c414b264a280a9128d4b1e5b1884316c14b16867843f1d514b0e3ed814f1ed14a163f4847525094b0658f863716414afe38e863522d53d363f383350072033c69e919ba33620f47a64e818bd63a0295ecf0d1f761be295dcb6316c209ac13087f2a5730c9c710529780724a5a95bd2b7204547f68fe87dea56f381479452b581da3ed2959c3c11f954ac63b49026a55f429480a915aa54339bc36092a0a55b17b474052aba11a2e8c72390d516522db4954cb3b16a14a9e1d89226a54b433c2208ea8a547405494c52a189d23eda94fc7ad0df14a7677690cca5373edc4178122a5333f444099154a52f0b3406650a585d60bbc70e4db79b6e429294acb6304d22d82949c7b10de94a4689680d2a51f251425c8946a51b0904710528b8f3621fc3d152898eea17ac3cf528794f22a32942c7e90ce649028f6ce4316ae2dc4873911516a62db48f65283a4d64a06029927f8a4a1f5a93ec73d0e821fa414c8f50a17f38ec85f527b86663e42912c333244949e60a79034a4ef18cc895527580723d2c06652739b3e3c32714c297006e38a2938c04f00a21fca937c5ed0eea1e82936cbef0dae2fc2935ce6f0a9d49a67dc87d6a4cf02ac70e52658fb239e4045916108e61f5a931cf270ae6463a930c0530fd1497e7868f28a4bb3fe47e1525b84823f7a92cc72f0e76388a831c4c120c63872921c5332485491683f8ebd1d8e27ac92252578fd20a4c1d08d1b2299495617d9176a4a72d8c1338b60a4a30b24913524f892a129470f524d8fd248ec68b883d1fa9492e21e8fe6a49327d482589f2a48f2d045aa8b7121ce2e94755908b181244245d190d516d62db45b18b6116a2099c59d8e1d166a095c5994d9b9bd2366a922c9fd1d8627d475d85a5128e399a921c5311c45490631791329a2f1fa48a88fdf047e48ea666cfd51fbe333468b87f2a47f387489681af1f9548f62f787750f3d48ee052809f1ca644b2860cc4b2182312291cc36106b2388291bc0d3101a035291acda1232948ce26684c91c3d48c67668a769b3b46446ce91889fc31fa45bc8fe1245f2c7c1228b209fc32ca48738b41174a2d547558b6b211643546048ba322113a3e7478fe10fbd48b63ec901522a948ae30190190fbe08d474652298a9a152c7115227847e453a912c2950741488e3ec847309364582910cf0d0de9487e3f8900323513f267e78fc920061fc290eca21219a287a90dcd691fa6483c71052198fce0a547d6506b900a05548355217918a00ec463521594da417c5375213989639fc624521193ea05b44f94f0d8d9e3c32907ce331f4d48366b48e20a3e7155c73a91f2a41725e407589769b33375c70f8d971b3245fa904cfcb1ada3d6a7decfbd0fd136c66d88daf231d3c3e290852b1f55366e6cd8f0ea40f45dc7fa5205a01e3e1a901cdb91c45480673f9022a3e32fbc8f88bf0a3ff312c7d38c489f4311d47d051fd9c4615ac29c918ea3f71cf43d24f8d88ea3e328f8c6dd23e1) (ReplayFast.packedGroup 6 0xc488751e787c60fac8f354178076410a97fc47325fd443e06a93e119c942168428c4c9d5741c47555105a20a443a736ce6d14354d6e7368a189cb7396c9ad5415837a06ac8ac54138a5a1f5c0ad85290fb5504609b87d90a061f82836c29720d934ce2548d32a69f4d3c3f852afa55e1f628fad03323e94cfe071933ea5ff4bfc3ec522b8c1648aa90dcd75243547768ee87d6a7bf4f7c3f8527f810a49fa780cf010fb54e369c687eea6ef40cc9bb4e29835238a2932c08524c94a9e16392a6a4fb1cdc93e518b8122462a99dc3512675405e80b87daa6734ce43d15299a5321f62952d2a50fad503e82f904ea81b0efc710540b8ad64562a04c7751ebd501e0f99166a80b1fbc7cb832f03e63f1aa01d40303054f765a88b5327ba2d32a01c1f307bd4aae30193eea6bb459c0f981829d8f41fc75e8ec726ba1f7454d92c921be399c7b68ebb1c8a3b0c6f08b2b14522cfc7668b5514ee2dc454490e7222e4aac84553df84664f7aa00d175107645ba798c6cd1e6141c696d90710fd14f669ec87d8a7ff39e404293a4a7fb3ce41fc93fb9fb21e8279cd3531e714fe63f08601234d4fde87c8c0aa7eb07cc9f9c17d01a94fc62e18628a7df1fc48018ee6a7db1f842e1860b234d4a163f486bb25094fae79a87e8a7d317e47a0879aa7cf29b489d8a6ea7cb05441da824b1ecd4f8e3ec8223254545c63f88ee710ae45c29f0c0cd1a6e03529c7c7dd03564e3a8c5c2cb0762453a902d2050fb93c4e8c48f13231549fe3ed8e79010649fc8ab53df87763bba8a4c80522914f069e087d8a7bb2d2c96e9114a7b72db476d93c525bd4f66111922ca7af0da43f95193a2fa190c31d87f49d2f1f5c74b9147232600bc66487f2a64b33b499253d584461f7c2e88556a7a739bc2a752dfa6ca4b7c5d1908aa7a3014c9e050979b2a425a9e7d0c9202d4f360718e70a79735d46bb91b2a7930d5c85053c79db6422c5d193c5a1aa3b649638b66a787053c0a98fa10fad36d63bc8e229b5b36b46da8556a783454c4168fb6a77f06447765017a02e20948b453bd9c623872817c7d9044640ba8c7c7df0eea463a772c5251dc940a681487d8a3eb088c8fa53bba4b2388c3b887a0a6af1fbc9ab9198a4471f6427f922299cb339470e5341a6821fba705ce071c1640f26f0ca1324223dda8c4d1891bc2462a6c1d13f1b0645b29dcc6bf0f394e963ec85010bfa4e927a5d12d1e96033a9dbc7c924dd4ed673780530a9e14ac3eb53b38fb23edc7e882f120294ec601d80cea75f466469a9164a75b430c0f591869a67125c28092209f830294053809b013e1fa48528ea700a63f048964f3b9e76459279bcf371a9241d2977c7f1077606bc0d692ef1c3a34cc79b53ab8d7e1bd29d4c6bf0fb14e9e14a832d07494e9635f9160a1c73ab45b790e7174a2dac86a8ba321c62d9c7bf8ba121ca43746008c08a74748bc1d153a192f225dc96a8ff90fbd3bb690e936f1dd94cae8469111158641ec943932aa73f287c90e936f1a0a3bb29cece51273730149ccd105189d4e5e95d8b6aa72b251404e8946a7273b1c9ae533b86520ebc99d5263a4c61f7a9c8d2bb25c600b406a538fa25a3f2a99dc24f26754e3619483af22c94bbe0d687f107764bbc6a48f36a71709443eb5389a52a4aec0b98e20a6830cb49a052879442150c50f52d79ede43b456190df25ae4a1a845cba521c644248455305a60a2cd29c3cf910fcd498e9318e22a60b19245994f21829605446bc8f21260948be3ee8357245d493e92787d6a6531f6c0a79328a45f3d8c80781ad1d194de63ed852509464de443a9156a5b74b6c91787d6a70b438c872908b9812422a9c1d1271ac63c8a9c0c9f5248627ca9bfc7f10eea497a9bec5290a4a4dee8578180a15300c485450cb8fb6149486550359f1640d29bcc7db0a4a128c8ac5377880a3cec3cf53758d423f1a9b9c6371ecd4dc635f85010ddd48565368a6f242a15bc3ef536f9442287c9b6c543032e1f7a9b5d27122a14da680d9151229a39bc82186370fad427695b909d20454d7e339935ea6cf30248878c0522094d9662a8f6b22314d8e59a8645166536fe6df8556a6c34d4c1d5879aa6bf0d4c3f44ec98c02180c3ee8cc187761fc2922c39d07360d447b152179e3a0e6a8f6cd051e4146068c086f8a68f1dd47945345a68a4d1c8f652cda68e4d1496651efa68a4d1c8f74eaba68e4d147554fe1a68a4d1c7f05247a68e4d149235343a686485c92250e5a68e4392844d3472111435e9a390d69eeb4d0c90b8f749ee34d0c90b8f709c7b4d0c90b8e3ca103485c9a19080a1b34d0c90b90d89ccb39946604ec19cca3b02733d2171ccd3ad690b8eb4a07f485c81f505da42e4172730d2171cc1440690b934322013b0e9a18ec2a1a3485c8684e5b9cb63b2283fd21720fd3abe9a192171d5d3df69a192171ef9438e9a390e2a1bb4d1486e4f77a6863dda845d345211544169a29104a10b4d14842510da68e4432884d347221143e69a390f8a2274d0c90b9112a20f485c9a19106a6bb4d0c4f5535ba68627b2736ce6d14094ca699487daa6b3118c8935357859e46f29aac7d9245a405436092990fd21cf49424f4f8d763d3a9a9c3b30fdd4d4680187f10c16180c3ee8f070fbd48366ba920ca0db1f5c149827504f241b26b5c7dd077e35ac746534f9e1a)) (q (ReplayFast.packedGroup 6 0x3f2c9c790b91a8603a48a55491980249b49e3532d9d82396c9ad907129024854518908314f62a4483f8ebd2726280c50a8a2d220629e454690f31ede3de459689fd142228a47668a77151243d47b68e45165651d473d8f3d21d6331c3eb8e671d763ddc762911d239642347238b2916822d545b88e77278e2d4459d8e4320de442c9968e3ca91f50442828e8b205d523659d948b96a24f1aa18c42f28614f1ea3593c69daf473c76b54899cb6520490a907128d6280450a8a2d220629e454690df1d6a3af49c989fd142228a47668a771512445c8778e4516561f7c561920b211a399c7238ebb16523ddc5a08ec516aa44745b8907b1cee442c7218b51278f2db49e354879cde11d481787e8a5b7485496d54858e6e1f349dcc5ff277139c67308e671d5225e44bb93a119d639c43ec503b9cb64d6c760946b20e2485473d8a31210629ec5488f3d1ef63ac45048a03142a28b48818a79151a43cc7b78f79165a2d0c5ac90e91d8628445148ecd14ee2a2487a8f6d1c8a2cac59f8b5516e2439c8458ba321aa2db45a88b3b1652391c84692dba22e472c54c911d24223ddc762519ba3361f9a9f3cf270c8e4d32760d35b14723b029adce5b14124d6a90ad21527ce1f6a838d0710fce4b6c81d87e8a907060479692b89d371b3c74d4e5b9cb652064de941113754cf675a8ebd1d7e26449058e66a5a751ac3ed921514fe28a47688a79151a437c7b68e45165647bc5948e47211a3b1488b8ecf25a540ee81d933d0fad51fe06c8e1ca8fb3c7498c547b96aa2cec5b88b511cee4f6a96ed3651d4950263ef861528114b7ea35947516de439c8748b411ed6315488c92df23de43545a58b6b25ba2cec5ab547997de3cc45f854779472440aa3acb4516b22d6c5a592dd167d4e6e88490f918124e6aa39c6b50f394afe3af852f257d37266e4934ca71718dc9c554719e3645ca6edc349069e3882848c7df0fb6405c11190911bb6405486483f51f8551be0cb91aaa8db356c6aa8ecb1d4a484c88c4db39b7636cc2ab546b973a47445cd4d2f832e413a671cce31a5d51a639d91fca8cf430c7e354658ce61f9aa31cf3907564a2a904c7dd16c62d8494a826104d638846939208a68f1fc430a9346a8c33fe47dc545f8fba44b4902522785920bbc913545da8b6218c8f9545b8aa6153c6fe8f269c1f1e6c707879ea8b31e7c44287a0a8af2cec86a8b5716d53e263508f88a8ab1f443cd52fb817e4beaa29c6c109d2454a991c97912ee03b488752318fbe2b049439230a8671f6435e9432a3c339bc23991e126454d2633b86ee9e5f3cbc9a454518fba3d6c41d8fa8a89f1fc46ad83e120e9513623c87e89c23153c7088558a8833fc48d394410fbd512e24c85a0a893413c7e191ed085633966a58d3b19c9511e9af8f9ea88b504477054438fba3fd47468fa9045e02bc3f954419f86400e11a90030fba185c3f84ee59dca1f6aa1fc0310199390602987d71cde4c1c9da8f270aa538fe71f904aa6a34d4474a5303a3da4c0a8f2d1e5234939b654d8e5b140239b450a8a33210629ec54890e11ede3b0473d8eb31ef23904596907f1d7a4e4c4fe8a11145e440c53c8a8d21be3db47228b2b168a39547338ebb1eee436c7668a771512445c8468e4716522d045ad90e91d8d50f686491e2a8771f4435d879ca87344ec80b53d786ce4f5aa1bc18503ca0352a1ac83722d14d2e0188039269550ce23c9160a6974d2c3f351d18cfa4742990c03901a134e67b190751a7245d26bfc5f90e6e1e82848c7db035641dc6ed90909ae71fa46b98d7f264150c69228f63108a0e8aa17c14b0366078aa16c7cd0d7e407271fce3f24854da66778f84a8371bbc9af9318a85750842c78591285549463e88ee0a8571f44770530ba1860f4476483bb030e4c2c3ee5353a35e35f47e1541d885e1fc2a10d4210a021f826b3c60b0fba1fbc1df91671ace48aa732d2db1cca396c75a8ebd2726280c7368a31210629ec87f8eb31ef62854516910314f22a4c8708f6f1ef22cb44fe8a1114523b3453b8a8f21be3db47228b2b168a39547308ebb1eee3b1488e8a8b222e42347238b2916822d6c87493a11c3a444c929910b23de4d147cccb4d25ba2d2a695cd2b0fbd5086a1087ef0b1e1f647cc941d085e1fc2a0ed41d0fc13a062178e809f331f64a108f990fd250443f785970b2a160c2c89353085e214c3f087f10a0a021494c91db28323edca158d210596453c928916704e609dc13e87e728364da2a15c7d9253250649f191e52001506617582ef28313a063f887751d0214e4372909ca84b1ac43b9879ca8431f842c894111f321fa4a1093530b1e1fbc436832f284a3a52a14c7d9010a0b2c9ec4df58fbe37d43bc930ca84f1f7c3f88fb1231e1d5c79354258fb202143f7916523324ebc76482cb27c61f7aa11c08527c540be3ec902f214a0bbc04093e2a84314043f0541f8fce360c8b6863d26993e667cc87e0a83b1f248fa4f999f3216542c785910a0221b43ec82290d761cf43ce93d51d293e662ca85911f323e843eb5419a02a38743ef80e31a571dd43018f5e9f3316442c785830b2a3e6439e87e1282214042828d2b1fa250647db4ce18c064dfa695ce6f0a9d50666a28031283234ac0665001a7b24004a0487dea83700ec9d8941b19c20332a0dc03b2762033469f90a2a833) (ReplayFast.packedGroup 6 0xb43f7832f18aa02fc60094912076538c88c8e3b1896403c8f192132a8634041188f5aaaa33edc9168e410fbd47ee35d91faaa9f1264853954da4f21f5aaa5d01920be4612aa4c02d01a232fc0c15547a4e21fcc0728fe8aa8b1f9ca9b803904823c8aaa1c36d06de49c2a4dcf17074a069ca4d5541a532014ca9e82eb1f6d54fe16282cb202954f6a1f80310596443a9bdd41310ca4deaa9dc7f121861f7c6958ec926ff36549bf553990ca1f5aa9bc7e700724862a9acf1707461fa478e94dca5473e2469982cb1cf24a649519533a79a34aaa8dcf412a36387a951ce791f120b2c69992a2aa630da41b39270aa5f494ca3f92ba9d373a6c378552d8dca3ca2699c6bf1a6554ae9368c8d289e43f457d95131cf254549faca090fba4844a578a15297a41fc4af92c91cce3afc9c989fd142228bc76994b91d763ddc86d8ed129762a4c87f8a9b21c243c47bd8a8d21be43b47bc94b5198e31ec3f783bb1d963a941df832f18aa2b0c7b68a391c8a3b34a5b94c328ea2a2488b908d1c8e53045a08b5516e239dca719305243a3b14a44911d223251b483d91ff2216390c5a88b6d278a3b6ca5994b1221230248828c0521f252fc76b8f75254a00c4a56818127ea0612831c945128e4a3c9ca9062aa534b447189478a89f1f443f04d559aaa513aa93d11d20f53dce8078f72aa4b057c83a55239d7a3afc4c992d51ccd548686a94b29d2f3aec7bb5149a7821f7a743c0351d0d33262c0856b24b249baa07d40f0fbd33563eb805319a633540738cc901be387412691491d2d547e88d9118aa3b0d2c791551b8ee61e7aa8ccd4b264a3872a8bd1651a5a3f1a9f6c7e10a0a1f2c9f64f9d9f3a1f827decfbd0fd13e762828f9ca9f72de43f48d5b252a4304a7d5251a4a21f82a8ac7e10f923d82a89c7e10bea21a428287d11dc154468e882952a161bc2a87c7e92a1e45441d08fdf1aee093ca74550f86960d44a74550d9f1600c4893550b8d3e1f9aa84c24f228d446e760907f1d7a4e4c72d8a15297a420ca5c8a911e7a3dec5a28e551cce3aec7618a111eee436c76694c31512445c8468e4729822d048f78b5b16c62d84a7b82612216446c83d90812239541e60294bf21f1540e3ef9503216d53e67628e47223a530483d8b41221653e2a82c3c105823f1aa81c1bb1c3953f6a5b8e47167e53045aa8b3b16e253f2a67c7f1069e0d24a6755018fe21f1c9bf54ff8d463f1a9b3d4b3297e442487c93669a1746b46858fc2a9fb2d44a4854f38fbe4054a7954fba3de4462a7ccb5b29ed446e3eb90f72236003c00987f2a9ef390c5ab93dd16e239dc9e354f5a3fe4462a79d0b71a1646b29cecc09273953c61b28fa706ba057ca77ce3b1c4153b66828d07209d53ae3018eeea9d341ac8f154e79efe52faa72ceaf16a1538e62a9117211a391ca608b3b16a22db49e293c71db652cc88c94b12212312c6248c091f66441490e8c051d8a43e488e94bf20f63b5c8859114a5bb4b7482c54e19eda3aaca6fce45296d48a65109229143d52363f38b4b20de5232928c50524a1522e3f783bb1e7551ee3f38b4b26c651ea7ccc979279a25daa46cb5529194b6e5048a291d9a530c54490f525b63db48468e451c8e5296a5b94c129494d169a28e431f322d5ca4554dd8d765152a63ca21143e0654a6354db9d9a530aa6cce4716a2530459d503ba6de40eca3654d79cce3aeaa2cc7c90eea5162a6acfd927dd4efe51093bf143d534e6a58d5127dd53461dd8fc6a99f41d41db8e20a99b4234a65ce4729815326a5b8eaaa98f06343f954c5830e20147cb4e7ba98247ba81cd4af142a52f484194b91d6a3af49c989fd142228bc88194bb152643fc87090f11ef62d343f387df1586482c7b78e671ef23aeca5a8f77198e436c7568ecd29862a3c86f8f6d1c8a52dc5a291ef16b253045b78e4721ce4234845911729662a2c86a911d16d63b145aa8a1f167e065481c4e6d96c647baa40c5570b9a461290ac5cf23094b4e6259118a0e341c4969546ba8d64854a4090711cd948c690a9230a7bb41c49ee5393a9024e4a763d215290241c4a358ec69ccb51aca4092151cc9422ea35908aa1c751ac871532ba42a4caa9a2d07128d64d12966d46b25993aae90a946b1d553f86a358fe0a48f51ac9235343a9024d0a7bad215290241c47ba4f71a42a52047b84e3da42a520471e5081a902420286cd48121b14406a4091009dab51ac76a50d1a902434275dd4811d7543ae83890eaa22b41c488a4eafa42a52047574e43a0e2390a7bed21529023df2886d46b2219444ea4092152225441e90a9481220d3dee8388f7aa23b485488e4ec19d82485473d50ffa42a3b0487f54c3a42a29daa60d071165152fea358ba0a6b74d6c5184e5b9cb6280aa5ed35b146552ee90a8a78a973485453d54b7a0e22caaa5ad071165952cea358ba2a96351ac5d254af9cb62802a45cb71291552b60a681551c414aa69b192a8a9571c6c3f354a98be23e7282ac7df0bc64152a53c7350bea50eaa52cb451caa47baa51ccff1a02413aa50c2f31fc5428e03f90a2a8af14ac2908e229f0317fc7c051efa8d62d145a08b5b16de439c73b908b23de2e8c7cc9456a93f0eec746549da29a3f54a4dc29324e1526614982971fe9525e0d587db010a3a62a4ac1ab1cf947e68fc8e8ca92702143ef81ab1d1a)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc76994b928ee52ec54990e11ede3de4a5a8a8d21be3db472294b7168a3954a3a8b7921d2482c733955d13263aec7bb90db2ac643f47658c8d18f63a943af926d180204cc09a8c5525461f5c24c922119923d0486187b50ed2459c625921d017a0b3416591192ae62d2c70e925320e14a8e5bc87e9065e558c7608eb31ef63db472294b7168a395462a8031298a3ef40c08165169641ac95d946d14725382664cf4f0fd2375c3f8926d18023a6c786922123a23d043c583a126c6409c3ab8b3f241e0dbcaa1921d25763f7c7628b6f04823b3c51c8b4b29862d5466453238d8242947189220a3b30f048ec5563805a05a40c15571aae210cc3f7555d89be5572ab8d44f2ae20cbc3f75571aae2162ca898e790fde10bc94b87f10fce558c6e88f890d3650fca8d84990fad558eab887ef0fc2170454d842f0fe22bec63d858b2ac63154699899326461f5c24c84ab1e1a4a8c3ef87750c06408c3d092b71c1a51a2951ce792a261fbc94b8b4b0fce3154ab1842f0fc255c42e08a9b18f62bec3f88d3313264c8c3eb84990b1612aca8d93630b1a29fc5049211295e2854a5e895f25923ad475e939313fa28445178ed329722a4476090e121e23dec7588f0d191a43f47658ea524da555490594771cce52ec75d8a8d1eee437c86d90ed1ef252d45a18b5925461b0435d93c10fd22de4027805121d228e476694c31512445c877932b1c8a391ca5b94c1167e2cec5aa8b5116e2524488c8c4b18920dbc1b695432ace349c118915501a603541e795531f96082c56152a3a4da3004944879b0df22b0c3398f6d16f2391487494b7167e2d545b8957594721ceca95cecd29863322ab8d5710fdd4896912953b86a20d2c8075571885e1fc473c9513252e2d2c3f38c010fc2558cab88dd11f121a6ca1f80d321621f5c4c984992a363ce42cb85810ebe459c53f953b03ee482ca95557198f610bc3f88afb0fc2558c62a8d33132655c454d93232aea4a8ca8a87dea54739e43f887e11a66544c94b87e718aa2bec63d899326461f5c24c84ab1e1a4a8c7db8e6f22aa282490894af142a52f44af92c91d6a3af49c989fd142228bc76994b921fe43f47658c8d1d4a49b45a58c0126f6482ca3b953f01d2399ca5d80d325223aec54980a91eee438486d90f11ef63a54802860315863dbc7bc94b5198e426435d8f410fd22de451c93631d9a2d0ca618b59151e43a486f8f6d1c8a52dc59f8b5516e25584aa5854f0e76332490d8a7f04ee462a90dcac31412332453f83b12316078c8b3905304fa092c86483a124364c52ab0c5970ebe29fc66450998fe2180c802953f1cde3c3437c91d10ce61fa49e985591e3a1cec1d095672132546c3cf954b1fb21eac827917d0c82433284ccf390f1242648b34cc99512538a951cd332a2639e436086f90ce61fa417582ef25324a44a9f82c50fbe4a8c2c09288a647282490894af142a52f4a89895f25923ad475e939313fa28445178ed3297243fc3f8926d1cf24a5c5a587e7180243f4646943f006249e416582c503024c8c53f906b1cce2a44a368a391d7643849b791031eee43c451494bb1ef63b3454694c321be2a2487691171ef243bc99594b51c8a391c66394b7298251d45a0948916aa1dd45b88e7729222d4459d9305199255843f4956b8e7a50eaabad57115362824ab19211295e2854a5e951312be4b2475a842f0fe21f8469989931d7a4e4c4fe8a11145e3b4ca5c90ff21fa3b2c6468c7b1d4a49b473c929716961f9c6008afb26f6555462a87d7093212ac78695752ad61be435d8f410fd22de49b18e95200a180c3ef8ac323ea482c9e094771d6629fc51c8e6f00a24f4ca5d8f7b15221cec2ac8793151a3ac487093f52a96461486f8f6f1f963a346dc8f6d1ef2027c0b291ff1c8a52d495d94c9223155ae87e842f1d96323463d8ea52ae255d454d8a092ac64844a578a15297a544c4af92c91d6a1fc43f08d3313263af49c989fd142228bc76994b921fe49b473c929716961f9c6008afb26f619cc338867b16f23a54308860f0c061f7c561920b2782088ca3b8eb31cce28e453f94bb1ef63aec5488a8d1eee438486f90db1ede3db47668f791c8a530ca5a94b71512331ca3a911721d24cac72394c116822d545b88e6f14724f4c2ac873b29c62cd4982956b1b0a4b82abac7d7093210bc3f884ab1e1a558ca8987e11cf24a5c3f386c10df219cc3f482eb05de44b494883cf058a429474a9573a00a180c7e581bb0fbd55aeab587d6aae31f8421787f10c163a52ab7ce7729c555ae59a906f08de55aaab1c7dd2ac61f842e087f10f8e182c74a556d967e2dbc5aa90e716d65484845556b8c9e19348ae55698a8e287aab3d53f01b65524aa155658fe2408c8cb87730eda387aab1c42f0fdd460631791812286377470f4fd78fde54fc7eb9014aac3544c73c943f2a663e2469954ef9d963a943018ac30fbe3154504932129dd557e7658ea50c062b0c3ef8c55141202f416694ef9fee2d2c81d94ef29c5557624b84a909ce556e78692f2aa6750fc165803100a63ffc8529153278254caaacc7f107e24f7aaabc0311f820352aaac02d014a0352aa9c5c1153628243ee921113fa28447bb90db1d9a530c5449117211a391ca608b3b16a231ec7658ea50fe252bc50a8a2f220652ec54690df1eda3914a5b8b4116aa) (ReplayFast.packedGroup 6 0x38347669363298653f45448b4b222e0b34990908d014a391c95d8e7aaadf55bc21987eeaadf55bc3f75039a91240e4510556f991a55c43f085f1289e43f41c18c4914722bec1c981a9034e0e2c62a951312be282473c842f252e1fc476587e7169655744c9956f0b1a162c2e08a7f1e6a31ec3ee8a9b1d822de4aab8ea5259248443eb91191d6a52bc24c84ab1d7a2854786951b272652f49b189fd21062844a5c8a2f1522440c87094bb21e22a347bd90df1d6243b47bc94b516862d6487494fd1eee3aec7338e612416433c3ef84430eea180c93792b7260d53f686d8ecd29862a2488b90ef26563914a7e556fa89e43f42178ecb191a55bc63d8ea4aadf39e4a8992970fce55c457d842f0fe21f842f895151586513c74a860b153628e450487dd242252bc50a94bd210652e43ef895f25924cf49c989fd142228bca3b94bb152643847b78f79296a55744c9920b1cce3aec7bb90db1d9a530c54790df1eda3914a5b947521fe3acc7bd8b4b198e55549a8926d18020e0c62483930352069c1c58c55223255bc79a87e916f2555c87487d710ca12acaa58cc90932546c04f9363257655b2664c0d3079e3f2aab7cac3295e2854a5e908329721f7ca89895f267a4e4c4fe8a11145e51dca5d8a9321c23dbc7bc94b52416399c75d8f7721b63b34a618a8f21be3db472294b728ea43fc7598f7b198e165c3af8a7f1512522490e9305167e2d545b8956eaae355c42fa87e0a4c349849e05571aae210cc3f755718fde544cab8944f282239e4217832f0fe233249bd87dd2ac6553c3f38f1f00720b34990818303e6459c6b18f350136029c3f490a5201e057c0b287e7007204cc09a87e9243248941a5823f247249c4926537b8fc2182c2e091a6aa9f544cab8944f085e1fc4aae8993199249b487e8c0115f61f8409981352822257c63d954f0b1a170453f8a9b26f6374434d8e0d1e6a36529bdd5132ae21f84217954f0b822a6c2c68a7f18f6513c3f8955d13263324936832f26f643f46008afb026604d4a08895f1cf23d3c6ca8e9b2a7647446b58dd325261e7a6b5cafb14124844a578a15297a264c4af92c91d6a3af49c989fd142228bc76994b9152243fc54d90e121e23dec21787f10fc2180c5618f6f1ef252d43ef947729762a3486f8f6d1c8a52dc5a28e5528223d3c5bc947521d240143f490fd1d96323463d8ea5065e558c9368c01026604d462a951b24424d8c59f8d6b06f20d441a58c49201e44647cb955f272e06e4a064d6b95f61fc43f0860315862a6c50492111326257c9648eb51d7a4e4c4fe8a11295e285451787df28ee52ec54690df1eda3914a5b951b26c62cfc3608f0d297a3b4ca5c8a9121fe43848788f7b1ede3de4a5a8b451caa2de4a3a90e92416399c75d8f7721b61fa487e8ecb191a31ec752832f2ac649b46008133026a31541d08d6b2a0e06e47f88c4b2232365c0b281e72a8e4e5c92b92391aca06026cbc6c1065e558c3f8926d180204cc09a8f97030e4e5c86183bf204e1e3c9e991511fbe35dc6b28e209b2b2de43f48a09242252bc50a94bd25923ad475e939313fa28445178ed329722a4487f90e121e23dec1979563191a315424c8d951b2e1f5c4bc90f700625314a3b9101210206040b294bb1d9e41ac95d8a8d298651b451c90df15124dbc88990ed222e44447bc90ef1c8e52d472294a4aa7755c4a2794112349543e0c88e20a72f2de43f4803901762d2c5aa8b7121ce422ca59944121aa05949cb54419f0e20e47d44ff1826604d41b6836f2a8d541e5bc87e918aa04148a88a391a363b34a6394c31d8a2a2488e911720f642348858e47222a530459d94f716ae2d4c88c8b7116da312c87393c506de52c4a5992bb22122d9c6048f7f2a0e4412aa7ccc9065e4dec3f8944f2a9e3fc46e8869b2a353fc6a8987e1289e50448d390050fe2182c664832f26f63fc43ef954b2abe5104aa7955d1cf23d3c74d87e923a2543c3eb84ab2a7635aaaafcf9701763d6aa87c7e9065e014ca874d6b8fc21fc43059005065e0e846b587e91326257c96487df2416399c75d8ac318f63ad475e93932ac6323487e8133026a546c7868e3726c6557c7e980bb017a060c0b281f32a8e459c1ac93829fa71fa43ef860b200a3fdc7e58f5b02ca551c92b923906da092c7e990b6aabf2bec3f087f10c162a6c5049211295e2854a5e89fd142228bc76994b921fe3acc7bd947729762a4c8708f6f1ef252d45a18e55065e0e845bc87e91eee436c7658ea52ac649b46008133026a3154082822322a23f7c51c8a7f1aee346c7668a8d298e530c86f8ec515123db488e91171c8a41ec84694b72216391ca3a8b3f298243a459d94f716ae44645b8955f189653bc1b780bb2476092c7915441a8221b0408480f90f3e3f64a204cc98fe20cbca89944f0fc2504473c8f390b16469c30587dd19921f9c01c82cd26ba4c82664d5130fc21fc430587dd1bae3ce419794111cf233247c4869b22ce383424c87d72acf00c4a62949183e60342706cf0d1e824bca664c7e10fe2182c3ee94110b163fc43ef8f39065e3d3c3f48cc906a20d2c8078f97018e02ec8298ff71c413326a0895130fe2375c1978f390fc2182c3ee91d91e9e1fa49918afb1536165c53f8ec10b163fc45618eb31ef6282490894af142a52f43ef895f25924cf49c989fd1422)) (q (ReplayFast.packedGroup 6 0x4d0c50895411e723da499491db28264f0c3eb948725ae153aaa0d20b12be1f6c5408f350fd22de4aa092990fae54fc06992d70f4251543b88e7b282614ac7b493811e1d4b5e3ed87e9253254fc06980e12a821f5c5bc8a81241641fc4c98ebd2726396c50a94bd210652e45488ec121c243c47bd8a2f22064b5c7bc94b5198e52ec54690df24da30044af872f0e764e047878f69236a476c0a8821326aa40bc85292e51586462c88c94e104e62d82787d07f13263af49c98e5b142a52f484194b915223b0487090f11ef628bc88192d71ef252d466394bb151a437c1d883af27c64b9469e80ab22322ccc4a38b431cce2d6475d8dafa1d23ddca7e553ba9de1f7443d94fb294a1fc4ab887db0fde1f9c73c8737234a51dc1979411072e49e43eb953b2aa63ce47b491db2826521c2a755538e6e554c85f8daf1e1e4eec767c71b2261529621787eea9f753ec3ef94ef0fba21ecab887f10eea374c92fd2ad26721cec92b8dd70ed6497a6e9c7df0fe21dd46e984e70d625292949c7750fb61cdc8d292ad1df6504495092931ed153be2fc94ef0fde39e476787f10f9239f477192969cfb55c43f78ecf0fe21f24a7787db1cf21f9c73e82231e7e41dc0a7815107920ec43eb935d1d36469c8a484df1fa539f676787f10fbe53bca8a4ecf885e1fbaa77ce792ae21f6c3f794ef0faa4a5ca088ecf044606ac79f8e7d02a20f241d894fb0fe24d748d24ecf9cf21fbca7787d5252e50443ef94fb0fe2180c8d254fb885e1fbaa77c7ef086655c43ed8e7929de3ce4a7d94ef1bae55c476787f10f921f9c3ef87750c06425c3f8925f0b4e171c2e591c9237246dc26f955aa9df55c43f78ecf0fe21f243f387db1cf253bc3ef822320ee3cfc1e483b1075e053c3eb935d21323a6aaadc4e7092a1294aad50999cf251dc8d294111fa5554e39b8ffb0a9e4a84a0891a4a6bb06ac11190050c1648ac69a938f07ea403aa77cecf0fe21f24ab887ef0fb61dd430194590f3e1fa46e984e70d62529411187db1cf241dc1d88fd3282246927e9ce8b27c552963f8909724be46dc70f876d2392172c2e34ecf885e1fbaa7dc22320ed43065bc90e9218244643f492d129f5440675e9392a4af1cbc3c492629b2f1f5c86792a5088a110c92c85509fe319e48988e072a0f45b442f9140a81b494c8f75397a45635d4807539d88ea17442a8541f8fce18bc3398f4f09fa507aa91ceb52a4543968718b6726ca3dfc75294bf1dbe41648728c8f24da4e72949d4130a9d44960d391249ad744ec80c918eaa77154c22385569b2b1cd4a6e522584e209bc8a94e9b8fd21cf49425527aa4e53da69ad0050c0642dc8fc8d25014e05ec9c78d3501a155b63f38ac1295e2854a5e87df250e28b476994b9152243847b78f79296a3ad475e939313fa28445148ed129762a3486f8f6d1c8a52dca3a8ec11d663dec5a58cc72462391ca608b4129ee2d548858b7120f639dc88e8ec51eee3aec733897912ee134c267948ca4bf1fc484b925ea6ff1f7c3f8937f1a554b6e54692daa8ef137c27291a4a9f753ec9238e20a73b43e49ce90faaae31f84ab887cd0bea51da96dcebb25b5535ea6b8f76aa4f549c88552a9a78e4aa470f537ba98252dc9664de3928a418e4a380ab20c54cbe99790b6a29350448d354778fde10cca3b53b3844e4ecaa03d40701a151deab8873728ee50448d291492a2651dc3f090050b821f742c587a11fb21fbc6f182cd1cf200e406885852ae2155c2e883970fde0cd416680391e3e060c0f981e522ce358c807936d26f5378eab887371bc539863f391411cc245b26f1d51328ee1f84a089571234a40148a487ef065e17043ee858b0f361e846f18fd90fce19e42c28e790a9e155c2e8956d1d3612643eb8dab1df203441cb954f83060604835936d03ca4dee82780f7235536ae70c85d11b8236ac3d88ea29d3738642e88dc11f761bc474d8dab1d4555b63f3803b00621f5c24c844927d23eec8a18ddd0de145267719476aa731e2c983c7b125e539ae3588e6aa8ef1fbca3b858b2ae24c1ca9c842f0fe154e635d87e909ce1b0439b8e790f4254e43ba9148a60f55c4a3b87e10b163fea730c85f2716451aa3bd5710e6e51da81cd2db223151dea3b879b09ce1e8436087e11cf253743f4953927821f7c3ba842f0fe154e6029953927a5471e22f9140a8ef55c473c9513252e1f9c33c87e10e6e52a426f9477085e1fc2751c6191d46471c30d54779d2a375c2c98e792a265454a1287df28ee39ee36093d3278151de73c92970fce1e7495e87b109321be43eb8f89287d55be360878b22a64f3482a544f96961f9c4af8a092592484499655658fe23c34ab25571aa26257c5048e7918aa55c40d381a907061f8457d8a39189217c4a2790fd2ade50440998ee3234a30042c6858b0b8229fc3f78c7b0fba2a6c760842f08664b2490887f11d96323479a94af0c0649b475287e916f228543ef8ac3223252f4905933d1d66420c9c98f7b297227f45488a1121c228bca3b8f6f29763de454694b521be3db472294b7168a395473d87e7169a3a14166932116b21f5c05284a32576264c81c4e7b9d823acc7bd8a09242252bc50a94bd210652e454890e11ede3de4a5a8f6d1c8a52dc5a28e552a26257c9648e6724da300473c955d28ea264c8748ebb22363ddc24c84ab21b6) (ReplayFast.packedGroup 6 0x44b4aab83cf07a60354a2087d7007605ec9b98eb8a2274a8c8d2543f95f629fc51c9211295e257c964933d272627f450b94bd210652e45488ec11e7a3dec94b8b4b21c23dbc7bc94b5198e1cf45bc87e714122844517910329762a3486f8f6d1c8a52dca3a90e92416399c87e8ecb1d4a1f6c936873b0e6e1f842fc8f1d0d821afca1f87d70a4a55ec8ac52a3a60e4ce2abdc73718aa1cec4c993c11d7639bc7bb85592afe55eaa1fd21112be4b2499e939313fa28245089555252e1f9c60087e921fa2bec3f08031287e014c06a8f89059638a49e0809f26e244b495191d1034e3a9a821cafb14fe28e490894af12be4b246c2872f0e761cdc62a873d16f21fbc21784331802323487e8ecb0fc231ec7529297262e4cf49c989fd142e52f484194b915223b04ac08ac31e7a3dec5a587db1e0e170454d90e11ede3de4a5a8cc70fce28245088a2f220652ec54690df1eda3914a5b947521d2482c733926d10a61fa42fc94fb1e721e4c2c3857b23b6410c8d285070a0213f44c995331d761f5c7bb90db2afe3b3492c921d29864a94a448a892226446488b91111896312472387590eb6530485e8b411fce2d542378b7120de55d2821ca9b14724844a57895f25924cf49c989fd142e28bc88194bb151a437c57d94bd210652e45488ec11e7a3dec94b8b4b21c23dbc7bc94b5198e1f9c9368c010fc253ec30e900525e646e43db90a518964464a708b6124a63874165914f215203349c582730fae00ec9e0847320853c1e57d8a7f14724844a57895f25923614397873b0e6e315439e8b790fde10bc2198c01191a43f476587e118f63a9494b9317267a4e4c4fe8a17297a420ca5c8a911d8256045618f3d1ef6482c7338b4b0fce1f6c42985f929f63a547708f070c1614048dc8a9b1326438475d8f6f1bc23ddc7bc8a2f296a440c66394bb151a437c7b68e45296e51d4874940b22ae2824abf8efea81729fc3ed873d0fd21cdc62a873b1e72476c85293c11cde014c3eb852520b615646dc9259141255faac0ca7f14724844a57895f25923614397873b0e6e315439e8b790fde10bc2198c01191a43f476587e118f63a9494b9317267a4e4c4fe8a17297a420ca5c8a912416399c5a587e71d821f6c42987e90bf22beca7d9515250e180c2e08a2d234a2a6c50491030a02438450894bb132643c45148a8d1d763dec76690df1eee530c8768a891ef2445ca5a90ef198e3914a5b947521d255fc92c8e412782560477f940aab030bbc2e092970fce17e479c857b23b654cc3eb90a526aa081c8dc557f96961f9c51c8df7260a47fca7e9118a62f2d2c3f38a7f0fb649b43f085f915f628e43ef8ac12a2a1dd494386030b8247f48d28a091bee4c1495b850123fe1b944c99119267251ac3b093171e1955f69888fe6aaf736e492c5579877e05ac915552b9472436ca9555778fbe089c8028e1d23ce42da6c2c7f1085e1fbaa64c55310c6155a9fac87b23494c563f085f90a021afc23984f10baa469293bc6b724ed486e28086bf08e613c2a7cd45723e54f5611187df20664f542e894f8aac3148473a4ff19fe21f9aa7cc8630aa54dee0d581af158248c470e8f6d1c92391c929937aa4531f7c5609229211a53e284cc4370fe9556e3f085e72a293cce7458fd327b21fa43608f32a83b3f641fb87a09a3f347ca0e51b79cde514a8dcc09b037633228e4d4950fb5536684694d89efb433c7be54659f120b34a3286f8aa4f3aec7238f7729823b145a095269cfb1f243f04f7da6b6420ca5c94af20fe3af49c989fd142e28b488194bb1526257c81f8ebb1eee284c5148ecd29862a3c8798f6f1ef252d4762911d151643d47b68e45296e47bca608e47211a445c7be92c9153152561119494aa8339ec3cd531fa1ce3b6c9638b6aa70b52c47ba8eaf16a62db49e28ed7296652fc9c24f0f9cd239cc8b85301a52645c46a88d4322a94a4e6a08d4b22a94d2635d9348a66b4cd43ee51a38fc25044771887d234552963ee92991f6e4c9485282ef05d650761629290a9f753ec3f0534f8fe218544a28947251e13049a755718bda1dd43d254fb8fde10cca7d95710fb61fbca0e94a50fe217e4282929304461f7c30191a4a52753ec28285f90fde50748d294fb0bf252943f887ef1cf255c4282929327da1f74197941d0fb6401480c86031d3246d40a7815126023ce41d887d702f2403c79a849309421fa4786951b0696544471b83a11aea42daa9dc6032a754a4e39b85f9283a4a4ca9d94779d2a21ac8d2553b8fbe50743ed90050c1640643ee8e99236a504c0a8930127fa155c697cd2f201d4a4e3019292a94b10bc3f7525fa4a63872a7dc7ef08661fbca0e85f929f553be3f48b79257647ba6e9c9f51c7e27caa0ec7c9283953eea7d8dd30fe253bc3ee860b1d29374e21787eea9f755c43ed94fb04461f7ca7787dd10f61fbc21787f11ba61dd492f54fba9de1f7443d87ef1cf253ec94b9411234941365b18b61252a09ac130904ca9f753bc3ee887b29f6529454c95710fde1f9c5a5953b28ee50448d2503b84c646caa3bc32f18aa323463d90fd1d963a943f88a0928ed34f63f8926f158641fc4c98ebd27261f5c74d926d1802323487e8ecb1d4a28241d883af27c638dc69e93e9166640ec9248f0f0c6a14ac98f5477a4162bec51c887b12be1f6c73c94771326))) (q (q (ReplayFast.packedGroup 6 0x4a8c0f186bf07920ec4a4954699b0a1f842fc8f470fba1fbcac08085086610bc39e87e929f64a5c74587e728d21f7c11181ab24b61f5c8898525290e3f4c16583b105de453c066938b282d496e0a78efd07a6078aa34c7e10bf23d1c3ee8e8b010a1cf43f4873b0e5e54543ba86030b1215f42c79339234a138c3729533256e1f5ca3494871eb156066c287370fde49b46008433191a43f42178ecb10a61cf45bc87e918aa1cec3f085f912be2bec51c87db14fe3b047a387dd15364b2490894af2b02504409a813310424694504860318f628543ef8ac31d4a52f499e8eb321064e4c7bd94b913fa2a4450890e1145e3dbc8818f79297652d454690df1eda3914a5b8b451caa496c3f38b4d059a00e45ac93212336486487480a701360294120823f25ca387488c925316de422a92dcafb1b0a1f842fc87db1e8e2a6c53f8ec12b0250448d2860315863acc7bd8a390fba4844a578a09142a52f484194b9152243847b78f79296a257c96487df267a4e4c4fe8a11145e440ca5d8a8d21be3db472294b7168a39549058e670e6e1fbc2198c8d21fa10bc7658c7b1d4a2084099813524da3004429873d0fd2315439d8f1d29f6496c16680392642029c04d80a5214a3ef43eb91130a4a264c75d8f7721b63b34a618a89222e4cac72394c11dae45649ac911929de069c0b281829daf49b46008f390f26501c9798f970f6e069c62594ef2231496e57d87e11b0a17e4ac09411234a180c56187db1e8e2a6c53f8a390fba4844a578a09142a257c96487df267a4e4c4fe8a11145e440ca5d8a8d21be3db472294b7297a420ca5c8a9121c23dbc7bc94b528ea482c39b87ef0866323487e842f1d9631ec7529005026604d462a873d0e763c74a7d8b4b24b6444c4c98ed6a4b72a6c7608eb31ef628e43ee9211295e282450a94bd210652e454890e11ede3de4a5a8a2f220652ec54690df1eda3914a5b8b451caa49b4600885316f21fa40189317223253845b18b61252a09ac1308ff5298a06141c981a7295a05547e09315877e481298bcc4925ca0e0c0aa9126ab0336143f085f90fb63d1c3ee9211295e4b2454d87ef14fe3b0439b926d180210cc64690fd085e3b2c429873d16f21fa462a873b0e5e257c57d8a3929f631ec7529581010601ec0438e2914122854a5e908329722a4487090f11ef64c5c905933d272627f45088a2f220652ec54690df21da3de4a5a931515863db472294b7168a395492d87e7169a0b3401c8b59233648647a580cf21d20904929809f014a4b945b791192117439c845525b95f628e43f085f91e8e1f7490894af142a52f484194b915223b0454d90e121e23dec517910329762a3486f90ed1ef252d45618f6d1c8a52dc5a28e5512be4b24733926d18021cf45bc87e90e6e315439d8f1d28ea444c4c98ebb1dae3ddc1668039052a436c7a580cf1d9a0bac929809f014a530c54491172656391ca6091ef2232312c62492e52a86496a889c7d70a4a1f842fc85010d7e11cc97991131fce13c436787611b3e383276bcb4b147252bc50a94bd210652e45488ec121c243c47bd8a2f220652ec54690df21da3de4a5a8ac31eda3914a5b8b451caa1cf45bc90e91cce49b4600873718aa1cec75d8f7721b655fc7669259243a530c952948915123dd488b932b1c8e53045a08eaf16aa2d445b8931f16da3b5ca5890d526cd4c5657d8d850fc217e43ed8f47153629fc51c87dd242252bc5048a15297a420ca5c8a9121c2257c964872f0e761cdc62a873d0fd22de43f7842f0866300464690fd1d9631ec7529581010601ec0439317267a4e4c4fe8a11145e440ca5d8a8d21be43b47bc94b52416399c76090f11ef61f5c29288531e3a53ec9438603262a28a48d289931d9a141c27e8ebb29863ddc544911721de4cac7228e47296e53045a28b411caa2d6c87490bd24b239049a28e330ad61f9c8ac82cd00720a5479c90531e9a4864993928ca17b28e490894af142a52f484194b915223b0487090f11ef628bc88194bb151a437c8768f79296a2d1472a8b4116b643a49368c011bee55fc8ff8039223250347a55345a50e1f6c3eb8525259229fc39b926d1802214c39e8b790fd2315439d8f1d147253ec92c8e411eb215ac952846f22b2441c79c934523b244648528c4b18920e043ac875b213e3f7c85e845f27163ae298bcafb14fe28e43f085f90fb63d1c3ee9211295e282450a94bd210652e45488ec1153643848788f7b259249b44af87df15824c5c3ba92870c06548c7b7803923fa28b48d293931ef23d2c6fb91030a0227f4a5a8d2524a647fca5d8993142239c496d9118a117422c7f094b31c8e43548468b6b222e2d545448b3f29862cd47668253298e28a2714c0511c514d663eb8c4923fe4b941c183811b7236f42ac911f271635949ac8eb89e8f1f842e08f46ab031fbc94b8b4b0fce1cdc2198c8d21fa10bc76587e118f63a9453f8ec10fb636149368c0110a61cf45bc87e918aa1cec39785f912be3c7457d8a3929f64b2490894af262e482c99e8e67272627f450b94bd210652e4548958115863cf47bd8f070b822a6c50490e114223dbc5178f79220652d4a5d8cc7151a437c7b68e45296e51d48749043287e444c28089931d763ddcabf9259243a3bfca449159223255ec6de8c4b18924b9440982eb05de0e041b78e292522) (ReplayFast.packedGroup 6 0x31ec64690fd085e3b2c75287db0be2556c04187d71f421fa4714885315f636147a38a9b14fe28e43ee9211295e257c9648eb52b024bd44c98ebd272627f450b94532416399c75d8de1145e440ca5d8a8d21be01ec0438e8115863db472294b71eee2de42a78e6f0aae53ec94291590f3650545048db90d82436c9dd8ecd29862a2488b932b1c8e530485e8c55072e36447d59563240e0b147678f4ca40f021c3ee8fb5202a481c118822f1ca54a1669b87e10fb617c4ac08d850fde49b463d8c8d21fa10bc7658ea51802556c04187d71f421fa4714885315f629fc51c8f470fba4844a57895f25923ad497a89931d7a4e4c4fe8a17297a420ca5c8a911d822a6c87090f11ef6514c9058e671d763784517910329762a3486f90ed1ef252d403d80871d022b0c7b68e45296e2d1472a8f7716f2153c7378f3923b23ed485292af202a494c50490db1d9a530c54491172656391ca608b4123de2d6c5b790e729624a1462a9119189631241c1837907020dbcab191512476394c6a3823122ed4a1650487e924a62de48fb83971b223934ab1825f1a8e4e6c885907b223a3b1450f94c7040a027c8bb539b9c864f745ab8b6d16ce4f147bf94b3297e4e6a6c8c395071a4542903c7dd1a9a099412f8d472356063491d92071eb53a063f085f10aae4edc301875f1d024692a29cd850fc21f6c2f895811a6e155c3f787df276e180c3af8e812349556eac087e10fb617c42a78e6f0aae362c3f78d3718f632346c28f470fba4844a5792c9153629fc760895f21fa2bec51c92970fce2d2caad8a09142a52f484194b9152243848788f7b28a6482c99e8e67272627f45088a2f220652ec54690df21da3de4a5a8cc71de24ab43cd879d15863ce43b0875f1fb21dcc3b88f6d1c8a52dca3a8dd9234a13846c8899327823aec7bb90db1d9a530c54491172656391ca608b4116aa2dc473b8c01085e214c76591d91d4a13f4abf83970cf24af471890a52696033406a8f972a7e0794942557fa4da2d2c7b68e45296e28e486d8ecd29862a2488b932b1c8e53045a08b5516e21f9c62a94e32afe41bc29a8e22a50b0e5c33c92bd1c6242949a59285019a03540c087d725f651bc8354dd98c3a54e2778ce6f0d8213a49e05453a52e1f9c2f8854f1cde155c3ef8775276e4ab43018e750a823ce42bd87610ebe1b04a29832f1c4634ac77884d123b203b470f93cd2a7a190416587d7019a459c8a7803b10b6410431b8dd91bfe45eaaadce6f0fc21f6c2f88f470fba53ec770955b1d2a416c27087df200a417c9e091b919921b04053879d214a1ec43f4934b28ca033269bc4330fdd56066c287e12b021fbc2fc9477200a182c301885324a217143ed90192af242e4848c7dd21220f047e58d3722cd55e630595790fb952a63f085050b8a52a2ac0cd8521fa2bec3f0895f0bf21cbc39b873b0e7a31543f48b790fde10bc21988531d9632346009581010a51a454095150fba2a6430591a51d2a50442809297141231ec75292d71bee1f7a96bc085252e2d2c3f389930e6e315439e895f1472482c111934314224b5a6fbc7750fc214044c985072702182c93685f915f628e49318df70ed6382c95b91ff1f621b9c37286e922321d546ff933922da55b46ea934eaa2b1f842fc8d852a2a504477191a510f6180c85c94950fbd545604287e10bf23614a8a87df0446525479f8f3907920ec41d78f3326ba14048d255159d1602143f085f91b0a545430191a50a02524c64690fd1d961f8463d8ea515f62a0451c928726b6420ca5c8a911d824844a57895f2592548c9c989fd142e28b488194bb151a43cc8788f7b0a02264c745808524da30045608f6f1ef252d45048a1128720f4c1d883af21524a4473892e524a640e675d9038a8731f8427e85010a0e180c3ba8085252e1f9c74585f928721f5c8e285a30b4e498ca04918f268e3ec47058d8d0a6e1b4c37386e91bfe471c3fa51c595f62a0451c928726b6420ca5c8a911d824844a57895f2592548c9c989fd142e28b488194bb151a43cc8788f7b16962b047b78f79296a331c3f38a09142228a476694c3151243d47b68e45296e51d48748b45191a43f476587750fc2180c63d8ea50a02264c9368c011536171c88b85c9238a38d4a7a8e7122d23aec0a88f7725ca55fc91491189c6b38d41658ea122ce4ce4861952ca9eb1f842fc8afb147235ac9bd853929e950e67458085029e50e4a995493a92a0ec49f154698fde560404287370866323487e842f1d961cf45bc87e918aa1cec3f085f91b0a53ec7a387dd28d2504477191a50b1e4014301901918f61f7c7528223292642e40f192a30fce0b349138d66a5471f842fc9411234a180c3ef8223010a40640f18afb15863d1c54d8a390fba4844a578a09142a52f484194b912be4b2499e939313fa2844517910329762a4c8708f6f1ef252d49058e67200a3b8c2c78133026a4a8c88986c113263aec7bb90db1d9a530c54790df1eda3914a5b942f16960b349538d67a642359c69a912d07ea432285cc6030fbe088c80c90050fba0f241d883af24563f2c9c7900f07ea42e2a17ca9b14721f7490894af14122854a5e9083297243fc7598f7b168a3954a1781e302a24b9477691191d8a44745459117211a391ca6092cd241241340d3955ea9271f7c11187dd010a10cc742814f00a6)) (q (ReplayFast.packedGroup 6 0x2a2488b932b1c8e530482691ef22323154a5382cb29f941363ee8b6316c24134130826b1eb6557c0d38d269f5b1f843ed85f11a6e504463d87ef0866323487e842f1d963a94ac0854f0aae362c6c291a50c061f7c9058ac31e8e1f74908832f24da183c308900514123004099813525922a6c53f895f15f653ec7d695731e720f249fe91590f363cd46dc8fc91d1e1b043f491ff014e029405d912d02ca420480a8e532a9e46cc1c9838b225155ce7d694a718aa1f843ed85f11a6e504463d87ef0866323487e842f1d963a9457d8d851e8e2a6c53f8ec1234a180c5618eb31ef628e450487dd242252bc50a94bd210652e454890e11ede3de4a5a895f25921f7c99e939313fa2844517910329762a3486f8f6d1c8a52dc5a28e552b020cbc9368c011dc62084ab98fa11e6a50ec35d8fa30fae1ec46ec899300624c5ca328b4d280e44648298b59030a52249b794acaae71f6c3f08d372b021fbc1978d850be23d1c3ee941123b23eb4a538c5518f610cc64690fd085e3b2c752854f1cde155c57d91a50c062b0c54d8a7f1472282490894af142a52f484194b9152243847b78f79296a257c96487df267a4e4c4fe8a11145e440ca5d8a8d21be482c3089005026604d4410957327721f9c5a58e15014a00b40684e1596f21fa419787dd23b22a6c7608eb31ef628e45049211295e2854a5e908329722a448708f6f1ef252d44af92c9267a4e4c4fe8a11145e440ca5d8a8d21be3db472294b7168a39549368c011c2a36cca7053b98fd2476401c9321280e026c7cb90a50716069c9264db38fba494c95d8e1d034e05940dd955e9c2b2de43f48c5518f610cc64690fd085e3b2c7528d8b1d823acc7bd8a3914124844a578a15297a420ca5c8a9121c23dbc7bc94b5145e440ca5d8a8d21be3db472294b7168a39541978c012592257c88c946d189631248ff92e51c2a1ebc1c1837907020dbc1b695451b661e749dc938925761fcca3a90cf0d82264c3eb8ead198a436423882412afd55ce5bc87e915f62a6c76087e10c062b0c7598f7b1eda3914a5b8b451caa49b48028c01026604d43ee8a39079e0b3405e95730fce2d2c7c38e1d214a05a40b292531ca6538488c8c4925ca0e047f954a78fc21f6c2f88d37282231ec3f78433191a43f42178ecb1d4a56042a78e6f0aae362c6c291a50c061f7c9058ac31e8e1f74908832f24da183c308900514123004099813510424b2454d8a7f12be2bec8fb8397070a0e541c694a72ac644948408fc1006203441629226a1031fa495d8b791d823acc7bd8a39295e2854a5e908329722a448708f6f1ef252d499e939313fa2844517910329762a3486f8f6d1c8a52dc5a28e551cce1f5c23892f513263aec7bb90db1d9a530c54491172656391ca608b4129de2d6c7268b6f21ce52c49cd910b20f644747629081298e433c7548e2f213144960b29124a71300c4a0394c4a44f1fa48028133026a1f741e780bd1f0e55cc0b28e1d214a394c8a84fad8fc21f6c2f88d37282231ec3f78433191a43f42178ecb1d4a56042a785571b162bec6c28f47153629fc76091a50c062b0c7598f7b147228243ee9211295e2854a5e908329722a448708f6f1ef252d44af92c90fbe4cf49c989fd142228bc88194bb151a437c7b68e45296e2d1472a920b1cce0cbc936860f0c2240146008133026a3b8c41094fb059653f462a8fad244e3ce41e483ad22b23a0c79a8fc91d1e4b944c98b79014a05ac9c4939f20713eb6165832f0fd23e8479a943b0d761f5c3d88dd926961bcc3f391d1048e3eb2913c7e10be23d1c54d8a39295e2854517910329762a3486f8afb05de489c8a787e71696092c126947522264b943eb899322323e842388ebb16f241bc6d754fdab021f842f8854f1cde155c57d8d851e8e2a6c76091a50c062b0c7598f7b147228243ee9211295e2854a5e908329722a448708f6f1ef252d4517910329762a3486f8f6d1c8a52dc5a28e550fbe183c308900529f647dc1cb8385072a0e34ab194a70fd20bbc7ef8d3120a653f2a53d4a70d7619dc3d886f2a9fb362c3f085f11e8e2a6c51c87dd242252bc50a8a2f220652ec54690df24da300457d82ef244e453c3f38b4b04960934a3a87d722263e84238899316f241bc75d90e9167e3ddc5aa90db29fa2dc498f8ecd1c9a52c4a618a89222e4cac72394c116762d445b693c5296644246049399180a43e4a5f8f7f16ce4e2495d9125831a449269bc7ef1b0a1f843ed85f11e8e1f74ac08d372ab6504c292832f0fae00c4854808301aa06040c282cb2aaa027c8968d1107260e2c0d48ea71e6a50ec35d94650b0e1ec474a555b8fc21fbc69b8c7b191a36143ed85f11e8e1f7490894af12be4b2475a8a9b14fe3b04ac090fd15f628e4a7d85570a9e39bcaad80830fae4bd47d089930fd23af49c989fd142e52f484194b9152243848788f7b28a6482c7338ebb1bc23ddc517910329762a3486f90ed1ef252d47408ac31eda3914a5b8b451caa10bc4298ecb18023a9493692850ebe45643cd941514121b0486d8ecd29862a2488b932b1c8e53046c88c55240e38dc16280a727d24ec47a68da30c6a3ae2903c7e91c522de43ee8fb524a647bc88c8c4907060de41c09563240e45426c8c7e91c52214c04187d70fba0e5c6c892bf2ac61f9c90382cd1e994a163f087ef1a6e) (ReplayFast.packedGroup 6 0x52c63f085c30a0a3ada8d7cf39075e3d8ca9a4eb78bf23b82974cd651fa94d4e3ef83c126a54c6698c92e907394d4e1df901526a63adc8d750839e9e1f9a8ded1d10ddd47568ea91bc9da74b3c7188f30a1bb38643ce50898d821aec77b87e89e6f39fc7b19564a67747fc75e9118a1cb48e43f9836321c94c763f486bb2639366670e92d1281943060d681af218136c63ba86030bf231248ff92e5284e1d6c29c8db11b3215dc194933b233e1564a8091991b12375416691dd0fe9443659a8b33260a18fc3258e41269a454c9e6919ea71b1f6c3ee87f107764cd4856938d221a4bbc70e91691d1a33f479b4ec7a6ca2d043f394750d6e54a4600940d28f638747188f40a10f2a6c9ad8a9121c2437c876906b1d82421c7bd8cc71eda537ca3a90e913263e645bc87e90d821adcaa8952918024c14763510d85960ec485653f7a7ee443269bcec522324474752907b1dbe442c69b4ed59daa422286bced521ad443688690dca97b52f4769535ba6b6420a7bbd4bd2105396e72d8a169d87396c50a54afa95e285275dcebb1d8543468688f769db73b6ca584ed99db252ca725ce4b2969392672494b69da73b4ca5c5083a10652e2768ced12975440e88194ba9d7f3afc9c94cd58fb24f348aa4e7b8d7e39eaaa3d5470fb1523e280948ea93b52743f454278bf2509aa0dd01d28353c863058f20a4af1cec92b55398f4e54e2a67c855299d34ce3e48d3299a3334466a4dcd9b9a3cba69ccd390fe139062f68e40a8530b14a144f799ef21f827f3cfe70fb540de81b87da9b57379c6d5558188e65602a82d5050fdd5346a6887eea94352843ec548788e6521a6a9cd53260537c66f88df4a0a33c748285441a8821f72714c1351c5151dea3b87e0a57f1cc495f5401a8021fc2722d243230d530e5b0929524764812766d3210fcd529674a8ee31ef24014a524f798c02179c74a4ebd95864d6c84194b915221f7c905907f1d7a4e4c72d89fd142e28b488194bb151a43cc7b78f79296a28445148ecd29862a2487a8f6d1c8a52dc5a28b59222e423472394c116822d545b8931f1d823cf47bd8cc721d252249c292c528f1525ea4b87daa05b1ac481684c4a83b1804a0e4dfd8c0650762f39476a1cb0d6c71050e796b251d45a65419a53250647db50d596d64354a598b6f21ce52c47b58c5521c934de647939b1ca243ea697cc8d1d49401e87394b0a0d73de4a5a52c5a58a1f5a95cd29523dd520e9a992f89e5b3cb4a4192b920d53cfe90e8ec4a5f31f7480792f91c41424651c92312656482ca6b54fb97de2fc436c86d50fe94aa6237853f0aa14176049814f206d397674b8ec4a07f40fc72e905ca58f3c142378550a567029c9594e779e8255c29cbca0912be28e43ee8a9b25924844ab64d859cfa3612790c151029640643ee90051e42413c90693969fcf052c0d98e98a4e71afc23992f309e249cc7f352778d3a49da874d0e91cee4b1c5b7540d8fd22de4a0651eda3da46aa8f8d1f1255156067378475226e1fa2691cd211a46021c93a524ba4961f5a81bc223206d4a3e9478e1f128a13044a34e7d886239f43f84d858fc23614ac094fb0fde42442fc94771e7e17149284f3f8c061f7c30587dd0bf2504c3ed82231e7e401c04987d71a5e5322848c7ef29f656046c287e110a617e492893ed28ee155c2e2860321221f6c3ef82231a5f182c3ee90190c061f7c80283c9075e4ff4697922aa1231f6c8028603203255e484854fb8fc217e4a7d94130fde34dc042895f2b02361457d87e1147210bc2198a09283a2a046fe920b044654ec79f8f69234a3a543ee8a991e720f4c1d893612822140479a8c7b01a6033482290a90d6e3bc44c98b7900761f9c5a587d720c6154c9a18e672aa6284475d8c551a7937f6a0987e10fbe180c9db87751bfa36c484e541d810a10cc3f08f47283a162429287dd0fbe47d477187d70356496a84ec7e10fbe180c9db92ad0eea469479c86e5202e42746b554fb8fde34dc04295811b0a1f84217843310a617e42ab854f29f642e43ef82232a764694a0884e125424d848ed9329290e1f5a85cc7e10bf2155c3018e75276e4ab43ba91a50dda1bac37294110a0e13f484e9023252e37e46fd8dc8a9f71f842fc808529f63d1c85c87dd252e3a2c3f3941d0fbe088c0d5925b0fae444ca43541d8fc217e430193b7284246926e4d16d1b06372285ccf47010a1f84a088ee3234a163c8028603203255e485c87df0446078c8648197283a413a69bc7ef12be56046c290fd15f61f8451c87db14fe17c47a387dd15364b2469b94111dc604d409991a51802282463d860324da0cbc90887df158652bc905933d142a4e4ca5e89fd21062844a5c8a2f1522440c87094bb1ede2a347bc90df296a3db472294b71f5a504c28f85250a4e161c8ff87d7006206140c08165085e10cc1cb8ecb191a3a0c79a8c551d4a264c3f48b792a3d3eb657d8d850fc21f6c2f88f47153629fc7608d37282246943018ac31d663dec51c8a090fba4844a578a15297a420ca5c8a9121c23dbc7bc94b512be4b243ef933d272627f45088a2f220652ec54690df1eda3914a5b8b451caa482c73395810fde0cbc936900518f630040998135104243f4a7d842f08663b2c6468ea51f5a38ec3af87a11d063cd4a0a87af13261fa45bc8c4b1d763ddc86d8ecd2986))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438472d8a091ede28b4508906b220648c45a18a8d29962d6486f8b3b1eda2d44a6f8b3f16aa507c5bc94fb0cf23fc437c945d1bf237ec8988d831b964d32a7dcb7121d24f6c86a81a9034e2fbc5f894fb16c62d8418083031c4a09ac3f9541f8bce53243f384750ce65194317945b0cce507c6e28e031c024d348c68d8122854f5668a87e10bce1fbc3ed941d010a4a5c6c2832f218a257c63d8c8d1dba3ce41d783b128c63bec9fe93b729ba3a0c36087f120b21fa4a598ea5158240a40e793d50fae3bf40188053079a03547c2915319ca45bc7b18d0903094f564af87db010a4a5c68a87e10bce0ebc1d894631df63ce4a6e8e83276e1fc4a598ac120522bec540928714724d6c5488ec11e7a3dec35b952913261de47cc8b4b0fce39ac9ea94c91d2a469429f853709fa141c375906f18023ac4a7c9365272e397683f910115821adc9ad8a91251e4d0c7338e5b141228b4508910314522a34a6d90f315123dbc87a906b1eda537c76394cb2462423454c91cb2422397488e54f98fce3fc485f94f8a053264c7cc907f22021adca9487e90d8234549438a3916961f9c3ed808515f61f842f38e6b150240a49508fb72aa21f5c2a993b5141214dc2e88ec3234a28b427e85070dd6440c6008a8d1fe24d94843928f1ba64cb27f8c7e70e363fc2a0ec7ef065e1f6c68a87e10bce3614a0e8dfd28ee1f743f88ec9200a53448b295171e72518c77d93fd29ba17449f78f450fd254649e18825236e154a9e1c6bf0d8240a4a6487d6a7e314149f8505d8fde518c9568cc122c94b7696e87f09f273e4c898549787224592923cb4516822d6c5aa8b71242643a495c9119248e38c48f852b9a426388495c9118a0ef0b3419691989a2b1fbc68a87370fc241dc3ed87df0fba088ca4b87db0fbe1f7482e87d70356088ca0981510bf24f0c2a787e91cde523c8d290032092472283bc7e120ee17e49fa54b58a0217f48d250778fb61f7c11190770fc2170c042887b1b0a0cbca5a503d8ee240f283bcd150e6e41da7f3c3af25f141de3ed90770fba1f7c11187e1010a4724a4b85f91e72504ca2a8ee31cf541263ef85f927fa53248278191032e4be29a9c7dd0fbe06ac111815126a541de68a87370fde1f8483b85f91dc141de19787db0fc236142fc907723aa1bac9b09198a0ef41dc68a90490fb60214a0892970fce1f7c3f08501065e088ca5d8fe71b0a17e4a5a90030c1635fc79c93291e0246d43eb94131d364f4c94c8d39205d35fe2fc87e722621404a088ffb1afe55048448e130fae3fc4a2b50498fc234542fc8f9ca0ef41dc79c87e1209234543ed87df0446361499487d71b2a021478094130e6e17e4771854f218a521a6cac7e11a2a17e47ce50778fc234543ed87df20ee021411187370bf23fec6bf91231b2a3b8c36087e92a824a848aa90291a52154c07487d71c3249d4a559456a0ef1f8428285f91dc134563ed80851a2952c66b78f22a0631f743f783c120623f1a9a9c17926a534563f78d150fbe52c43ee87db044641dc79c8d8527261f842fc903702a2052c0d5832f076254d491c93391e663f648ea8fc71ad20f04710901528e148e691c832f1e723cd43f48e290fba088c36086bf198604ccab18cd29e671f6c111907707620cbc6c287e10bf23ce43cd8f1d242e47448e9937128223cca68ac7ef0fbe52c43ee8afb0fb6088c9c98d8520ee3ce43f085f91e6a1fa481b814b02a2484c62a8c8d1dba0cbc8d795351d9648e463d8ea5223234543cd8f2f1e3a1a7c9c34d158fe249b43ed87df04461f743f0903715862a6c5408a3924222824a578f77152243847b7906b1d823acc7bd90771e7217e479a920b20fe1afc4c9910113fa28445179103151a437c7b694df168a39546618c011a2a532c84691171512536c514936f0192428268acb790fd205440a587dd035647bc68a929525f134563ee82311a2a2de43f4815123de2d8494a91d72192403c66c83bf288232e4a774cc38d7e1b0479c8f350fd21f740d582232966330c9e091550782014406d94429e5f0cbc3cd8f1d26354e4e3ed87df29621f7481b8151044641dc0bc87e10bf24e4c3f74d2d819a4f848aa8d2d20294e4e3f08f390fbe1f740d5822307624d4c8029477234a50442808f32a6a71f749a98e8ca96352c43f753199d361f9a669d23921ca334caa3551d865e3c5c7c880392a39551678b87e7059a3e441a59544a96352c43ef8e990fc217e49fa4e998fb6088ca5d94b71fce0cbc6c28e990d821afc35d8cc3278250a48aa87e900a2034c06680db1e2e32e487254bb8fb605441d78f009d3352dc3f087db04463f9c1978d851d321404a5d8f0102a24d5c8b291bd263152ee3f085010bf20cbc8d787f10c16469274cd2970fce52dc3f087db04463f9c1978d851d324b0c78087d702a23a6c78b8e292532039406d953f21ca52e601680cc9d3317e46c287db218a52caa5bc7e10fb6088c7f3832f1b0a17e49fa94b5296e400c30586c10d7e50a48aa80cd02fe3c0474c83af296634e61088d38a7eb1f84a0893f51dc552de3f085f90fb6088c7f3832f1b0a4a5c3f394b5200621ec3058ee10a0252dc9618f010fae05fc74d80cd2a7e4a62a5bc3af204252cc7ec8d38a96b4a5c3f387e10bf21f6c8d28501218a52cc96191990fae0b2c9aa54b39e720ec479a93e30fd1) (ReplayFast.packedGroup 6 0x2bec63d87e10bce32346c28edd1d8253fc4af8085252e43143f38b4b1f3241fc937910d20b23a949b28e6124220eec96493751cce300475f89fd1cb628b48818a8d21e643c47bd94b71536437c876906b198e52cca5a9371200a48bc93e54b39536484494b8b4b0fce1f6c1d883af1502264ca598e971582284c7b6923129be532ca3a8d992182026c06a817d28a152dea0e8afb15023454943873714724d6c5488ec10fde1f6c1d88f9920fe257c9648e671d7e48444fe8e5b145a440c54690f321e23dec04295550fc21cec39e87e924de0eec6468c7b1b0a3b7488690591d4a4d9494b8b4b0fce0ebc79c81a7035231545bc85e70c0252dc8d294b51582282427e850713263dbc5088e9720d628a47628cc729b6447454490f523963db484694df299651d45a08d9921822d5404d80d5007605f401882030fae08e4a7792bb17de2fc4a9490d50dd21b5493b863316a242ec8a18e431c024f9c8858d971c793986a0e87370fb634543f087ef0e761cf43f494ff010a3614862926f191a31ec76e910d20b23a949b283b11f324a5c5a587e712be2a049438a3926b62a440d381a916f21cbc57d8ec10fba2a643008f79296e4e0487094b5158228248788f6f132652bc7bd906b268628b46638a11220648c454694cb21be3db4a6f947516822d5460093919b324e547338e971d8a447483d910b1c864f74a7b90e317de2fc41819390a21b1f6c68a87e10fde507439d873d0fd2021493783b11f3241fc94b8b4b0fce257c1d78a81250e1cdc51c935b1522069c0d48b790e5e2bec63d85e7191a361476e8ec10c061dd48d294b5204213f428386eb0dda1b944c994b30d824434600910115823cf47bd8eb11cc21f7454d921107764b24aaa90e113fa399c7b78e5b1d2e41ac5168a131686440c9188b59151a532c86f8b3b1eda2d44a6f8b3f16aa4354a618239257539863f392630ed61f146ff8e07228245b401d885f0fae053c0298e60a4df0ec42f387f10c061dd48d294b520421b94a5986c1256e39047939153267e467aa7fc7ef0fb60ec41d7941d034e1cf43f48d150fc2179c6c2850527f237f4a3b87dd0fe23b2480294d129fe48bc9778fcb1d1a49f4777921f206205a49b886f10dde3524180951919f649c43608ce322a550763f7832f283a50443f78d150fc2179c6c2926f22ca3b248d2526f8fde1f6c68a87e10bce4ff41d78d8524de1fc4a0e9411234a468c43d8ec9200a48bc777526fa83a504468a87e10bce180c8d2541da83a36143ed80850fde1f8468a85e7065e4314937919905963e6483f91651d9230049ab8a8114724a1c9ad8a91252e2d2c3f3895f27aa2bec63d8c8d1dba3b0474a91a5296a13f428389932202398c3f8905907763a943ee8a992686438472d8a0924f243c45168a110fae3dec88194c91d362a3429f85370a824f8c86f906f158248c48768f6d1d62532c83594df167651d45a08b5121d22d545b891a10cf251728d0cf1727b6104c5f74e638fc21fbc68a85e70fb65074042832f1b0a49bc8b28ec9296a264c8d2850709fa43148cc82cb1f32430c600935714724a5c4af93d51dba2a043ba8e63255a1fa436086e527c61f147948f190776105c72087dd1e2e454c3a1933f24f2498c8d087d71be6371a937d41d1b0a1f6c04287ef1a2a0cbc862929712be4f5463d8c8d1dba3ce493790591d4a1f6c0428d150fc2179c79c8e8329662b0493787f129ba4ff477d946307620ebc6c29029038e397477091a510f63b2480287dd1dde3a340af8f629cbb34543f085e71e7253743ed8efb0762518c0428e8329662b0493787f115f62a0451c928726b62a447608f3d1ef6264c7cc907f22021de41978b4b1cd61bac72e87dd1536484496490e113fa399c7b78e5b1d2e41ac5168a13198e440c9188a8d2996437c7b694df1d8e53e4aa64e5d8dd6141c27e8afb150228e4943935b15223b045608f3d1ef62d2c3f385e70fb63de493c87d7299253e429f85371cba41bc75853f98b864fe29eac7db0fde34543f085e71b0a0cbc9ea9411288a469443d86031d9240143f89165075e4ff49178eeea7ab1fbc19787db1a2a1f842f38d85150250744af8085252e43149ea935722ca466476482cb1d2a3e64ab087d72586053c0188223202e035489d933103d233a46f887dd030a34446838d6d197e3a740e081c50386397c8e191c102ea3a7c29985a5248602c471d8cf319f20bec7108f6307da45d4956926f236e516aab0c7ef1d9252d44c985e7234a141c27e8e9518020b2c861928714724d6c5488b4b0fce2bec7358c7b191a3b7476094c92ac23a6c29f85370a824f8c8378ac11e7a3dec758928b0d761bb46e387f120b20eec75287dd1cba51767f894f928ba37e46fd8dc92261371e35d8b79234a1b943768b4b0fce14dc29f906f15f64a1c9ad8a911d822b0479e8f7b1d623a6c83f91011d2a430c63d87ef191a1dd493787c51e520eec3ee8a99268643845048e5b1ede2844516906b2462440c5a194cb151a2d6459d90df16a23db4a6f8b3f16aa371c86a8fab20f237e46fd845f227d371e5b192531b8e38749a68e311e8212f4321917ca5172d2c3f385e7299214dc29f906f250e28e49ad8a911d822b0479e8f7b1d623a6c83f910118021fbc1978c7b191a3b7494592ad0f3a41743f890590bae1f7454c8ea52686)) (q (ReplayFast.packedGroup 6 0x3f1c75c94d127fa07542028ec90f361e8479a87f10d621fa43b887af0f623bac3f39321007207cc0c18295034e0e3c68b4eeb8cf244c4378871d0e363eec9dd8eff0ae23bac8ac91ab093207a43eb803101a133b63bd90549d733ce48cc4dbd8fae1944329871b1c4642ac8ac8dbd1d71560682f905aa4cf505485b520d9a961f7c95592ff8fbe17d47e394d121861fc4a80856d1a5546d6a099414a0fb49dc70f90ab1c4615c48ac5507aa0e1f9a727c7cf0cf24dc2955cec9255542168428e511c9e43ec83e90d319223b7a994c6c108061e6a920c7e908ea490276ecc8d25b93d862f28f60a5bb4b7476e50d5a1aa3b72a36d46d1db9416682c8edc9d973b2c76e53c986fe0e1c9e454bb96de401a87ec7750c063ca265dc1870302344c65d52d9a5b24e6a76ecedd1cfa43f27abca2d29794fe69fc87d10fc13c065108a1f26de543a8ded1d523794fe63ed93f90fde0eac1148f01282602147ab8ee929764ca43eb91b51b0a1f8497f832f26ae45949d79199059a0b2c3f38f03241a499c23a95810fd233b47b29016a5ff1f843ed93f90fde0eac1148f0128264ca43eb91b51b0a1cdc19791652332499cac0953f0fbe179476491a4a4cf17e42a7520d9e3a102c9068799237a0e928dad4110fb64fe43f783ab0452361499487d7236a499c3f08501010a52ec78092971eae4bfca0987e71d364a64a1b87ef065e405c8b2920d1e2d50de3f78737065e50dc9d78fd70fbd46d68da85050fc146d63ed93f904521fbc1d593290fae50440428f01252e46d40bf87e721260b2c9988e9b27f20bb43ed82290fde0eaca088d850fc2405c2808d6aa4cf14143f05395928a251c9ca92669a7734ec69f93eea6cb3154a578f77152243845618f6f20d628b48818a8d21be3db4a6f8b4516b23ad43ef920b1cce3afc4fe8a111452536c5449117211a532c5a08b5516e2401c75e8e971d8a447483d910b26ca4e6c72890fb21a535ae6a89154a02f0bcc1a9840a9a3b34748d954378a9e21c42aa53f7a2124fda85ad0b5106a50da9eec3e107c6517a672c399071e3f7a887c0d5221e339473994009c87390c9ee4f8784723e1a9a3c6e52349345611c9530a83b141ca0e54ff8826106491f533fa67e454aa0ec471228933160d487e9070e40341b38cc52a623fd40168184a7cf4f9c31e8f26a7f31fbc1978d850fb61fbc9fc91652186507478e94ff0e6e0e8c68a87e10bce1cec9a387dd07761fc47d8920f0eae05447939017035635aa9a3c7db283a53fc39b9347191a31ec6c28edd0fde4fe48b28f1d0746105c82c8ea526ca104c5f78d6906ae43241b5873b0e5e4e0439e87e924f62d2c3f38d15250e1f849ab839b23a246649b8899318023b249d785e715024fc44af82cb1e0228e47cc8afb234a088c27e850715822824850818724f202fc9218945265a14dc7165347a83a1cf43f4873b0e5e1f843f78d151b0a1f6c9fc91651d92430c9d78f1d29fe1cdc1d1839b0bce1fc47d893470eea483c3ab86d702a24f947b39263202e09d41368215042606d48d98e1ca7f31f6c3f783af283a53fc39b8f1d1a2a1f842f38d8527f250448d191a510f6180c764900527461fc29fcc7db0fde0ebca7f941d1a2a1f842f38d850e7a1cec39b87e91e2e4fe404290c524de46bc0a58e990fba0eeca6881ad02be3ea405f818a9d333614a0e8f1d29fe1cdc39e87e924f61f9c3ed87ef1a2a1f842f383af0e763c5c9fc8085218a49bc8d78e3324b24c141ab924906d236a41d88f9912be2d2c1cd829718022de49438afb18f6323476e8a811d8218047bc8e99296a2824a1e90a11582264ca578a99005a3acc9a18a2d14723dec50894bd22063ac49188a91151a532c87090df16763dbc7b68b5120d6537ca3a8b3f16aa43545b0952f24494fe62f3850527f237f4a3b87f11d92401491754ffa83a2bec78e87db0fde31ec68a87e10bce32346c28edd15023b04943873d0e5e1cec39b87e916f206a40d38a3926b62a44a7f935722ca4ebc8cc8ec9234a51dc74a94b5282241dc4af89930fce2d2c04282cb27c630047cc8ac120fe3cf48808f7b1b6e0eec1db87dd15324e049a190e11412396c7b78a11145a41ac9189103198e532c54690df1eda537ca3a8b4116aa36c482c8ea527224d926d8c7db27c6361476e8775082e498c7a8930516762d4486a8b6124a64a5413782711c3a43248a98ced202d36dea0e8afb15023454943873714724d6c5488ec10fb61f842f387ef1d924694a08873d0fd252d4a3b808527c62b0479e8f7b13263e6483f91011802361483b8b4b0fce257c28384fd218631545bc873b0e5e31ec6468edd0fe23b2c7d8877524da3a946db8f2913ea1b9437486cf0da61b2c4fe93391b62396c88c8a2d22062a348798f6f20d6331c8b683bf2592399c74b8a131452536c54490f51eda537c92b8a9b1d564dec94a93cea4af2b0454087db24ae07ac3aa9017029e513a8b6c72f0e7636dc4fa87f10fba2a6492b8e0b1bfe1d54504916d2ada375494754ffa83a1cdc39e87e91e3a1f6c3f78d150fc2179c6c283af076253fca089445234a21ec3018ec9200a1f743f88fc7245e4bbc74691a91ea23bbc8188fcb02d2403c6788d492a3252646bd8d7d293638746738e26a9ff1fbc3ed83b1075e2a0468a9287283a1cdc51c935b1522315439e87e90e76) (ReplayFast.packedGroup 6 0x35142e292970fce1f3c39b832f218a506477585f523aa0b2c7278fbf0fae3fc474d8f832aa150669fc8d450e6e0cbc2e087dd0b8a3bac2fa8f390af63ae4a4591d923aa0b2c16687f10fce393c7df87d71d364f4ca0c8fb500f60bac95792b51a5550669fc85f5283135163e793f90bea3b8c6a28da51dd61cdc9fc85f51f3a42a493f87d7252e14943f38e9b27a63e0c7db929b2162486a7c1c6c105e63fea7ced3f90bea3e726a2cd451f060b347c487e71c9e1f3c39b832f1b4a4fe42fa927f1dd63b84a5294130a4a1f5c84480311ff61e940c08ef5217d52969fc85f50f9e3a547648eeb0e6e3efc3eb8e9b27a652927c1d3f90bea3e726a2cda51dd61cdc9fc85f50fbe47546a282cb059a0b1493f953f0fce19e4727922d1fa24a649aa86c11cde1fa49a58ffb0a9e44cc06a82ed282618c470e8ce71f0535169fc85f51f393efe7df80831fa23edc6a2953c9b4b1f3c6d28f490fba3d843f8832f291536963e793f90bea3b8c6d293f9248214943eb90a927f217d47ce4da5a7f21f3c2fa8ee327f2490429287d70afe504c3ef875f1e723bac39b87cf1b4a0b2c1668f89058a54fc04180310fce03541978e4f22ca06149168fd12532430c0f986c11cde1fa43ee901f208e3d0c27e85071c36363c77f92432026461c25f8dc29b4b4fe42fa8f9c9ef33a6c3eb5241a7f217d439b854f1cde1f3c77084e124820cbc75c52418f9e4fe42fa8ee30fbe3bac39b82cd0fce0b2c162953f1fa23fa433c807b01061b0495792410fad3bae6c287ef1dd61cdc3e793f90bea3de46d28e091e9e504c29287d7065e00c4041818101aa06149fd90bf0b821f740f981ed23e6525c20293b6a17f4d447b08e951d9247ca9fdc3fd27f547ce1c48eee9e9f38246d28f4f1ef23e2416687e71c9e0b141658eeb0e6e1f3c9fc85f50a9e47cc7378e3b217e1c748b587d7226218b404187e9271652042e087dd065e00c47ff91471c3a42940a68e731cd2454c6728e7f2802353ca7493b706923f52a40c7d701064fe42fa87370a9e39bc3e78031228e0744a408e949c1336943e793f90bea1d7c8f98587065e3cec7648e94a3e736947a78f791f120b343f38e4f05963bac39b87cf27f217d42a7855723e639bc38d8ff122621f5c7d987471c0e382470280831f5e00ec06a9011221e44b48a98d411a865002808d0110fb936967a78f89059a1f9c7278eeb0e6e1f3c9fc85f50fbe088c1138da51e6a1e843cd87e9250239e404187d70a4a53247f892bf22b2386490152818d824fe473d9281278136969fc8c7b0ebe1f7c1118a7f1d82089c6468afb105a2b0c7a78f7905960b147cc907f1f120b343f38e4f132644045a58c0112be28e477587370f9e17d41978f3b1b4a17042c38a090fba2a6c2ab8ec324224b24a458eb31eee27f473387f11d963dec5488a111d2e47dc9368ea521c228bc86d910322721e74ab58e7b01063ed43eb8e4d1fe23cfa89cca391f3241fc727899322023b0c90889fd142228bc881895f2592399c74b90db1eee2a44870926d0f9e1cdc9fc85f5284a47dc7608ac31d663dec3b0875f0cf230047ec878b22724af48988e310e36387490e90cd1d8a39347c687d70062020c06a81ef03d246aa6d2d0c3044e088c7a78f891c9e3bac39b87cf27f217d47708e95200a3694a09851f0afe14943eb8031010603540c2818103e61f743058f930f3a55ac36092609f271fc49fc87610ebe19e439b8fd90f161be47c98f431cde3a4c67392cf071245d27c9c7dd1f26386425c8e449b4b4fe43b0875f0cf21cdc3e785f50a9e155c6c58da520b639e4778879d0df238646f387b11e2a1fc4a4591871b5a38247678e229b4b1d7c39b87cf0bea36e46d287dd29161fc47d591310e36388c3b8879d0dca409a6d2cdb91b8240142838da50ec21d7c39b87cf0bea182c2d585671f261e747a086e523253e4e33c8fd90f16386437c8e231e621c6c7c991749e9f1fbc6c28f4f0fce0cd477587370f9e4fe42fa94a9252e00e404180ff021a043c75c80cf0fae49fc2e08fc723321f740f781e907760efc9fe840503e61fc4a648f8d1fd64edc3ef91ab1ae6543aa54d4a927f13e362928f8c9e9f36147a78f79a9524fe27a7d3f90bea3bac85487d70a4a3e843f487370a9e39bc2ab92f5257e1f3c33c832f1d723d3c93f929701a639d43ee8f790fbe089caa04e758a9e39bc9fc92f5014e026c85293c10fbe39d48f9871b1fe21d749ba8fab19813d3e75c87370f9e17d42e091991f8e1f7499481d5080a0eec3f893b70fbe4f0473c91591b724eec7d58ece9dd71cdc3e793f90bea504407b810b1dc625dc57d91a5132617142e0907f0fde31ec504910112be1f7454d8ec3259248446008e6713fa0cbc74b8a1121b628bca5e8ed121fe2a4c87090f11ef6361477582cb059a3e2416287e716963d3c80f86790d6e1bc468b875f0f2e163c79d948b191a29fc76487f11d962b0c8fb87b724da3c3475291311c621c6c70e921d1d8a28e4726c7e924a62de4a6d8a8f21be43b48358cc71512445c7b6932b29be532ca3a940d16822dbc7269007223a4b6268bd0050fde4fe42fa8d1722ca4ff420287a10f621fc47698ee69a2f3b241dd87df0fe2089c3d887a09dd74fe42fa87cf2822469477185c50fde1cdc1978d850b821f7409a9005021203dc08281032332))) (q (q (ReplayFast.packedGroup 6 0x53140188f2d03ce3c6c6b891aaaa3335141978eb9284a1f7ca9f82cd0fce475479c93af0fa20e6c7cf93712a323fa436091d3282252447bc8fd0aa331f449fc8d45065e3ae48ea82cd0fce3e7c9b88993074650943ef90af18020b2c63d87610ebe28242fa822704462bec6468a7f2a32182430586071bc61fc496e948b2a522a64a8687d7283a51cc77192c0a8e729fc73c80c520b6257c2d489f52ad15076230941ca583181c30487d123aa351416687e71f3e4dc44c9839b0fbe54fc60093f90bea454c360931b23a6257c283956913ea27cc96093810a66496486e5519a7f2351419794250fbe089c64687d11d72475479c82cd0fce3e7c9b88993074654fc80290af16960b2c9d78f99180231ec79d87610ebe28242fa87dd15364b241dd92110fe23b2c75295190fae3a6ca39933b1dc6454a99dc7df15f62b0c51c907f22023b0c7bb90ff044629fc5488f3d1ef643847b7906b198e27f45088a2f22062a3486f8f6d29be51d4874926d18aa4fe473c80c51f6a416c4af8e3924a6399c5b78e9721b6536c5449117211a532c5a08b552a564d8c9828e1f243a15c499d54738fa21b04a398e22aa330cbca6280311e5a079c78d8d75235546069218f10a46f1fa491b80d30fce4754a32927723013e0e06e9254a7af3f6484d879e99bb0e6c1d18cdd27ad36f6a988f16a5fb029c04d92fd214a4faa8afd3c127f20b2c162933527660bac9f553358fba44b470e8fcf266a4612841d1d5059a420a775cfcf1dd63f2a6d1c7d7093216846d1915e9ef3020c7bc5131aa62526a86ed3c10d820b149d990dd0aad388e36087d127f217d4ab5879d0fd23c748528f9f1c453a46861856d0ac63a44a8054259d923cea90cc7e7006a090c90c54b187360e746af94b0a9171fbc197948aaa4b1fc41dd85ad2a4a3a3a8a5c7df277e4924827504982aa41ca95fd4cb2919413e7608ac31d661f7c905907f1cce3afc7618f77152243847b790eb20d6331c75d8a11145e440c54690df1eda537ca3a9488a0e70d44839542da80a033a857d4130a4a42bc89350c598f64b72696c60f1d294ff62928fa0aad32b0c51c87df241641fc7338ebf1d863ddc54890e11ede41ac3f38ebb142228bc8818a8d21be3db4a6f947516963a5c86d94db1512445c84694cb16822d545b88ec11d663dec66390e929125234ab48a20a49b181c74a4ddda9a233843f886b725113386a688fc70fe2430c670501fa3aa407a703d5071c0e37748558fed1e81348e01c8d23249a033a984d2f329a71ec43cf5325a00a1fbc76486031f8e545c99294d3261152469a494909a6f1f741dd8a9b242252bc4af92c91d6a44044fe8a11145e440c54690df1eda537c51494db1512445c84694cb16823ddc54890e121da41ac87f90f11ef62d1472a82cb058a33ac7cc8f871cce47bc74b8d3699d74fe4a9492d124ee01ec04d87d7006203527c3c7dd16c2494c91d8fb501aa55540be8f8725753c2694b8f091e3d49de2559276a693021c17793c09c9f1594291905aa9234abc80a807b1fa151ce3d886f8a3e31b048528e238df243467188f0ca07b1fc44fa93810b5e40f2a7bc7dd1536484496494f6a78f3f641f287a0a9ef2b0c9ad94af145a440c54990e11ede41ac3ef920b20fe399c75f89fd142228a4a6d8a8f21be3db4a6f8b451512445c84694cb16822d6c5aa8b7121fe3acc7bd8e5521d253dca4493c72216264c5a8907b167644749828ec521a24a949628e2323e21dc4a394d459a8a1fba775c1cd230935166c28d44a83342949e0508f8b82423a959d2b30fb935169fc8d450b8a17043ee832f2832504c29287d70062020c0c28eeb29223f1a775cd452832504c9fc87cf0e6e0cbc2e285250fae00c40c280830af2161c2e087dd1dd617d48ea82cb059a0b143f38e4f252650449a4901f234a1fa43608fe31f0a54fc9e68ceb0fbe34ac70e8ec929a54a4e04193f90bea3ffc06a8e1d03e607b4949916527fa4ca47738d2d19aa34aaa0cd3f91a8a1f3c39b832f0b821f742e28eeb0bea5064a088821234a4014862942d23323f1ca6893fd07820efc76487f1209e1f5c95f87e700724c840f981e91fd6412295fc7d70fbe1cdc99493d3257e452c239854ea57f4fe43eb92bf0cf23f5c80a87a1284a0ec43b887af0f6244c43788dbd09323eea827c7df0b821f742e2803101a207cc0f48185209e155c0cb94aca85b43149fc85f50f9e5064a088d45234a401439b832f0b823bac8ea82cb059a0b149a487e70fd250b49e98f831fd254fc3ef8ec922ca54649fe92aaa18b4fe42fa87cf283250446a291a510421cdc19785c10fba3bac79c87611d72522c79d91d923aa0b2c16687f11d924d243f387df0fd250b480a93d32646452aa0cd3f91a8a1f3c39b832f0b821f742e28eeb0bea50648628e7900f6020c04380850fae3fc48cc8fc729a24ff499490c307821fc47da8d4b256a1f9c01c80cf03d207bc85b8fed21fa1b3c73b52b59f8e0f049fc85f524ee3a6c9e992b522b64abc9064d4ba5ea4fe27f8d0c51cf24fe42fa9419010a456404187d7010e01ec77587370f9e475416682c51fe21f9c7da8e9b257e393c17593d3256a456c9578d4b1aa21f7c9558f270ad636d48cf50c5a7f235143e78737065e17043ee85c50bea4a5c3f38679218a42a406987d71d364afc73a50c5a7f2) (ReplayFast.packedGroup 6 0x4856a8c87dd27f2351497485f5215e3f449ef8f2d0fae35bc3ef8f1d200a0cbc3e8921507be3bac9c1932901764a6a90acd6f27f217d4857832f059a0b2c16287e7266a3a6c17583512536031c79153df8fbe1f74802832f0bea54d4204834f06920fec8f193df2946552c97c4fd18fba4fe46a285f5215e3c74802832f0fa23b2430187f11fa23cb43eb92150fd24e748fd52159e3a0d4c1a887a1245e48527e8d53507f63bba974c7d127f217d47718d45065e0e8c974860b0fe240d43eb93f90bea546430087df1b520d5c93f90af2a162a643038609200a1f447e8929b0d824f5c7e383b908262fbc9ca8115094604047e285a0a72b1f44a8c8d450fbe1fc419783a327f217d485790350fae4a6c60086c124fe0e6c8e88a0913264ecc6468f3528aa383c3f4873b270255147c8934927c60bac57d941d14fe3b949ca895f2a1b55a463d92dc9fa34fe42fa8d45065e546497486010fbe182c3f88da907460d5c93f90af2a162a641cd91d114121f448ea82cd058a54fc9b887e727823f449d9950d0d82088c646879f28aa1f5c37c8afb14fe429c6f3873b24ee51e494792c12189542e2d69185044643240d5943d1ca70ebc0f152e99a8a0cbc1cd83a323a254643e893f90bea1f7479687d7215e4ba43ef8e531dc6542a790c7df24fe3c7c9908ee504463c82a85d3f90bea49fc3e88d4525361b0497e80d301ae4c6c01c950aa5374fe42fa927f2782140435f8473094613c48ab82232535394e9fc90af0bea49fc3ee87d123aa0b34162953f26e21f9c93b8e9b1ca60eec3f891f127823fa4a0882231df2429c7864e538fa247549b893f9215e17d493f90051ca6457caa580bd1f954ba66a29519065e0e8c3ee8f2d0fae0e6c8e890051d92180c7e38e538fe20d5c1b493f9215e17d493f832f0fba558c3e891d5059a0b2c16293710fce4cd474d8f0f05d638a4a088133018e394c841818125d23c8a796d0051a8a0cbc9fc85f524f200c47968f1b06ae35d485787f1230a180ca0787df105a552c8d555199a8a0cbc3e893f90bea3ce43af87611d723cec63d93af059a0b2c60087e7169642bc51c951922924a7c78e94f71bc64c743eb8e9b06a63c5c1a8834b191a3c8c065895f1ada2a6480891350fe2483cab28567093250ac82d51358fbe35a47108a0927f254a420a8417081a4b74a79822315f644d453f8993229540469fc90af059a1f9c86187610fa217d4748901122ea4aa473590691b7e19ec3388d870fea12ec25b8e1e9adb35a471090c3065e1f441dd81f103d6478c3f88cff241e3ec483087df1fb254fc8d5531d9e3a1f449fc85f52292430c8ea8d45065e5314018931d1ada0604a588d5f295a211471f83490fd21aeca32943b1bce3c42a7bcf1d059a2d2c3f38c01218647546a2832f14121f4462a93f90bea1f741dd83bf0fe23b2c936931d0fae3a6c1a98f1706a20d2c64691e3241e3884972943d1e463a947d88cff14fe032c88c8a1f12be2beca7b531d9a8a0cbc3e88083298a00c479681f3030252c41a580d523a24c7294fc7d127f217d4a8c914914723514857832f1d720b2c79c93af1f3241fc1668b4b0fce30048ea8c7b1e761d843af8a0907463e7c9b8899322023b0c7bb90ff253e378c78587d71d3650746ce8a9922ea1f7c561953f205e52447598a7f044e2a4457d91a7249a32348708f7b0a0a13f47b7895f20d6399c6638ebb142228bc8818a8d21be3db4a6f947521d24afc3f88ecb1d4a47c48a98e792676416c7278fa720794afe5618a3916961f9ca94841725ba55a44fa89f3270214cc397921d258e28a483794db167e2a245aa911716e2423495f5175a7f21d7c3b08d9d059a1f9ca0e8e9b0fa247549b88d690bea452485790c31d2245d4808906906ae361c985953f205e5244847820b1cf2126492693c10d82429437c809d1b363c546ef91b11bca14fc237843b23054c2e9fc87611d221f448ea93710bea452485782cb0ebe37c49858f952192423cab786f91b3633b478a556faade4fe26cec2cd0fce3a6c3e891d526e24fe42fa9149215e0cbc1dd81f50fe245d40c187df018647c49e04f0b9a8a4fe419783a30fa217d48a48f3b21861d843af94c5006254346b88f0b03021fc47d381552aca38fc6ce529f8fa24fe46a2832f1d72475479c82cd0fce3e7c9b88993074617d4a8c9149215e2d2c16593af1f32300463d8f3b0ec21d7c5048c550fba2a6c96483bb24221fc4765926d1ae21f5c74d941d22ea1f7c817949114fe2bec8d38d2d044e141427e8c8d12be3a94ab4933b22324f0462586c1253e388a8bad0c30bea3a44a809427093240bc82d4d719a8a0cbc1d18eb923aa3ce479d87d1010653140188f2d03e60d7406a90610f164c6aa8cca3927f23514857832f1d720b345a587e71e72300416593af18f63cec3b0875f14121f442fa9005284a1f7ca9f95191ae21f7454c860b1bc61fc48ba87d71d360d4c7148f1706a20d2c646836706d2103420993bf2862374c79192dd29e6032c063802d017e088c4af917715f629fc75e87f31326063c2519581235545d63f883b70fbe0cbca62927900620604a588d5f295a3e2c4228e3f1e360fbc8ba87e923561aeca32905f275a3cc46c9905a9ae31f7c80282cd0fce0cbc1dd83bf0fe235c43eb8e9b1e2e0d441a58f231c4202fc7fb4d71865e)) (q (ReplayFast.packedGroup 6 0x40143ee8f2d0fae0e6c8e88cd71a32558c7718eeb0fe2180c3ef954b1d36013c7f781331fea557a7f7d5191e761f7479687d71d36013c9fc9277215e17d4802832f2ac63b8c77587f10c061f7caa5927f1cde1f449e9925101a6033404f803b2a863fbc6d190c31e1a409c3b9878f25793bae19787dd2ac64fe4857835707760f7c7759383013e4c6601c953126313b8e3eb90051e764fe42fa927f2a3239bc3e891d5059a0b2c16293710fce49dc74d8f830fe2180c77193d30ab21f7c39d935527c6089c85391851e1a546c6dc86f927763e9c3c792b09f07013c3ee93f906d254c41dd8d2702663e0c99a4f3b9a8a4fe4600832f1e76430c75c82cb059a31ec3b0875f2a3239bc50487d10bea511475b8afb1d2a13f42808507284250944c98a7f275e378c9268f470fe2522ca948a99208e1f5c292926b29c61e5476e5047a4a20b343f38e6f27f2020c02980310fd2035435d873d28ca411c9358f431c36363c6e2857f1dfe3d543fa8533097e461a9d7cd4515f64fe419785f50fa23a54a128ac31d6e508453f8ec11472282479c93af1d720b2c7cc907f0a02264c8808ec31eee2a4479e8f7b24a2257c28384fd288a0b345a587e718023cec86191d518f61d7ca8c8e6f18aa1f7454d92c92422522c8708e6713fa3a5c3f88ecb1ede284486d926d1a5a41ac51794db2ad2331c8818a8f1512437c88b8f6d211a537ca659475168243a45aa8b7129d61f5c292926b0ab21e543c492d3191a49f43748ea5204e54ac7d98f0520dd53ae9fc808300a600c43f480d50e7a07cc7aa926aa6533ca43c586f8a99b28e483f91011cce3aec5088e9721b6536c5448ac316961f9cab49117299a3ab2952cd45073609c402788130fa24fe42fa9149074610542068413236651fc7da8e1d234e141406a8097013254c2a3fc02d017e33748bb80dd28fd538e304860727f217d4282895f1c224e04ab44eada0fe440476189fd142228bca5e9103152643847338e9721b6536c54790df21da3db472594df28ea2dbc8038b4116aa2daca909109181243fc87890eb198e3ab45448c552232538c88291ff260a3014952921d21f23dc4a738e4316cd41de3eb87f12a023ec424c924b1f4d490e53f9568a5a73b2c3f887950f26323437c8ea50f6e4b4aa8cc7d127f217d4a8c944526a23adc74a850124863c741be907724fe4ca49e08fb70fbe4fec76494eaa0ef3514a8c924306fa31243e88eb70a02264c9fc85f524a2257c28384fd1d2a2bec9a89445065e282479c875f0ec23ae4a10942518f64ebc83b82cb14fe30043f38f0f0c16181c6f187f1291654a454c8dd301061f5c2928e9b28e60d4c76e4f0f9a8a0cbc75c82cb284a1f7c79c93af202a300463d8f3b18aa1f7454d92c92422522c1df87f11d9649b4307956922323a94646840907f6342c6ed52438fa23514a8c8eb70a02264c9fc85f524a2257c28384fd1d2a2bec0d394451412490c93f92970fce3c3c300860b0c0e1f7c3f893c10d824f5c6008ce70a4a3a6c93b934905e654a46f18c8d0f36383c39d9381291e2a64a86902f058a34ec069550d94fe5432a47c6010fbe4fe42fa85ad291e4612673d3c10fae00c406a93e127663cd43f490a519ce025c749906d1f163d42787d3f90bea546492887d1288a490c93f92970fce3adc28093510fba3c3c3ef93c125fa0354069803102fa0b143eb8f5b1d3606ec8524f0f8fba4fe42fa951924a21f44a22924324fe4a5c3f38eb70a023a540d481a726a20cbc76486031e1e347c7ff87d70a4a3a6c7d0933505960bbc1ef80d3199a454a7ffc0311ffe3f7485452438fa23514a8c8eb70a02264c9fc85f524a2257c28384fd1d2a2beca22832f14123ce43af87611d725084a128c7b275e41dc1658a7f0fbe30043f392430c16181c6f187f1291654a454c8dd300f6020c3eb85251d3651cc95792dd044e32326e9cafb158628e4504899305963e6483f91011d86399c75d8a11145e440c54690df1eda537c5a58ec11eee2a4479e8f7b21c23dbc8358cc70fce1f7c19793f927664f0464686c125ba55a44f98dd3270205e439790dd0f3a149470b87d716c641cc5bb8eaaa48735141978f3927f24ebc75c82cb1f321f44a8c8eb720ee2d2c3f38c010bea3a54a128ac30fbe508453f8c7b0ec21d7c280899324a2257c28384fd15f6511450487dd15364b24908948b0fe23b2c936860f2ad2490c73c807b01061f5c2928e9b20124abcabb933b1a5d490e57d8a391412264c1658f9920fe44047618f77152243847b7906b242227f45088a2f12be4b247338e9721b63b4454690df1eda537ca3a94db1512445c84694cb16822d545b88ec11e7a3dec66390e90352069c62a93f927664f0464686c11d4a4464a958c4b189247fc83787b7070e147c29d94650ab2555c23787d6a097412c71d92429fa34fe436082f325114ba69fc81d522c954669fc85f50fa23a54a8c8d45065e1f449fc85f5200a4ba478e927f215e4ca47e886010c161f7c3f893c7299e3cd4a9a8e830fd20dec6b7836906ce4f047148351248a04cc791802d2a8e1fcc4168223031e46142b491aaa99f0cbc20494cf29da528c0c34fd1a7f217d4a8c92e92652351485790050fa21f747e887df27be35bc79687d7242a35a41dd87f12a964a6caaf815f201e376c1a893eaa6533c74360840728a9) (ReplayFast.packedGroup 6 0x351419783a3283a4d9420b8fc6a6cb351419795191e12013c9fc85f51e760e6c1d1927f00a61f5c3e8950b229250749b2802d19ba3cb4aa292770076544c06980a119f633cc04b8cf927922a6473790af1b4609ec5bc8a3904e209dc40991d114123b948c58e1d1c7246cc7dd840d26e20f7c0ea9300aa271f446a293f92a26141434f902d26353b9682c832f27f21f5c93b927f1dca4de479280d324923f1a9e4cd45065e5464784804f27f217d479d839b074649fc3e8950b229250741b48f2d1a32335c69393f101a550766a2832f07460d5c9fc8f092a32013c3e885f52a16452416582c5283a107420b841b28fe4e0c8b2541d9a8a0cbc1cd8f09058a0b2ca858f2d27f242bc1d18f3b2a32507405f8f97279232fc79295310fbe33e404b8cf319f6387495283f122e15076a8c8f0900a61f5c3e893f90bea542c8a48f3b24fe351419783a3073650747158a992a323c2451c8a09058a0b2c7cc907f0fa23514197839b23a247549b8899322023b0c7bb90ff27f2551479d80530fae49dc7968de307460d5c6d4827b16f209c45b08f911696013c40985f52a1645248578e6f007600b466e80cb1b46257c7338ebb142228bc8818a9321c243c492a942921921f7c0c385630b4237c482591891e263d043bd86f91bd2415292ac2cb2a520b146008a3924fe4fe453f91851e4a2a342b487df1586437ca9f922d046e3dbc8bb925515f6089c875906b082238746468cc7235646c46868f631c76538463d92dc9c57546478480530fae013c3e893f90bea542c8a48f3b24fe351419783a30736346466b8ff51c5650769e48ee501a938ae6a2832f07463c24a8c95632a6208e4715839b19ae34640278ff507761f448e891d526e20b1416583571b52551402987d7283a09dc9fc85f52a16452479690af1e7649fc737803b28fe368c67b830325321be47a08f67230a15a42b285b10b66080c744900f0c8218ec321924d1c76496496387f49ecf4324a1e81d51ecd3c263e893f90bea542c8a48f2d1a8a3cec93f832f07460e6c3f486bb0e7a4d2c78487f1204a4fb406650258fa23cec9fc85f50fd23cd48fd8d45065e0e6c1d1950b22923c243f887750fbe089c35d91d12a3239bc39e90251bd6385c9a58f9722663cb493f91d5059a0b2c162946526e24c6c3f3922d0f520354316862b25fa4602784c7e90d761cf49a5832f206a4f243eb8ee51d363c243f3550b9e5a4fe46a290af1e7617d493f832f07460e6c68c951919ae180430587df0fe236a41ab90352a161f5c54c8cbd1f8a013c68a81332a6232ecaa490c91dc934566a2832f073654649fc85f51cde3cec8578f2d0c161fc47e2827b16f20e8c81a87d72a8a49dc1388277009e204c93f8da90c021f7c1ab950b153232f451c9059141240ac9b2803b005a33746d18097014234549ba8fbb249238e49bc918b1c3934569fc85f51a8a3cec197839b074649fc796860b0fe240d43eb95191b5218043ef90af06ae542c54c8cbd26ca3f14aa2902b04f62de493b827104ee013c4098a3920b2474450487d126e2492468a5365a7923b940665249865e0e8c2098bef081a0ee44c98b6118023e445a583571b523dac3ef802d19ba030406d80a3012e257c94c91b3128e088c70e8a7f15f6453c1d692491e0231ec9b24d15865e3f1a815d3f90bea035c069803b2a26141434f84c50b5616827e2c32f074640d43eb8fa10fd132f66a2832f0c161fc481a87d70c021f7c3038609200a4fe48578f3b0bea49fc8e8951914121f448ea82cd05960b14a9f937118021f9c93b8e9b283a378ca628133020a031c05e95311f2e4f2465e91850ad23f148d8902aa98b1fc49fc87e724ee54a474d89930fbe4f8c9aa8afb14fe3b948c2822712be16a464689f52ad231ec96e4f2da7f235148578f3b0bea49fc19783a307363464a8c8cd71cde1f443ee95631e5a4524a6287d71a2a3bac3f893192a8a013c93b9511013e349caa1949919760d8c1ad90c9214e461478691972186431c74755118fae49dc3e885f501ae034c01d85052a22368c3678e0ca6331fa435d873d2696501406b4eeb865e1f74ab1835707763bac1ef823926324e0a68ad3f90bea3514a8c8f3b065e0e6c66b83a31a3249fc85787dd0fa23cb48a494c50fae558c8e891d5059a4dc43f38d150fe249dc74d941d009e09c413d8b6116f23fd493c90c719ea08c494c87df0eea512c97490a7230a3c342b7856b204653c47d45279aa320b343f387d71d36204c9fc8f3b24ee1fc49368ecb13260b141658f99180235143e885f522921f7490892c9153642bc93f8e6f141249e48618c7b28961f7ca9f93d926aa2bec8d38a7f1dca461411384fd12be417c6468f5b1d4a455c696873b2999455e3ef85f527b2461482f87d10aa2455c71d93fb23d9512e86195011d22512a8abc7d724ee1fc43e885f520ee1f7c9ec90a7230a3c346dc8fa7232d3fd605f809f1fea3e5a93ccfcf1f9646140e49000a98b0cbc9fc94c524f20134018816522ae349ca8980d49a2b0b343f382c505960cbc3ee956327f242bc81a87d71d3634547c14f2d9a8a0cbc3ee956327f242bc1d1839b1a32546466b91d11e761f442fa90051e5a1f5c7718eeb0fe2180c3ef954b25663fbc3f3954500723c843f4809b28063cd41d495769fdf4fe46a290af0bea546479d832f0746)))) (q (q (q (ReplayFast.packedGroup 6 0x3aaa92fd3f92a321fbc2e28f391a8a0cbc6c29199059a2d2c2c78a7f141217043ee9211295e28e47bb8a911d822a6c87090f112be4b2475a91d905963e647338ebf13fa28445179103151a437c87690eb15f641ac66387e729161fc42fa87d11c4646943018ac31eda537ca3a90e921062de43f48ecb18f632347528c0124da162c2c387610ebe49cc4c98e9721b6536c54491172122532c5a08b5516e254ac9b193051c1a4874718948924bd54061978fff2092494c9728eab2231388e9fc95190fde171479c8d45065e36148cc82cd1696163c53f8a090b821f7490894af14723ddc5488ec115364384878895f25923ad48ec82cb1f32399c75f89fd142228bc8818a8d21be43b48758afb20d6331c3f3948b1d9631ec6468ea518021fc493685870ebe31542fa84fd0a02141c4c98e9721b6536c544911721de4244a6f94cb28ea2d048748b5516e2388c561952b166a2ccc982864b243a522488c8c4b18924b948ff909f0a7615642ab886708de1fa482487d69c4735149fc95191c462bec28089930b8a17043ee92c90b1e29fc5048a9b12be484475a87ef065e3ce48ec8d8523320b2c7cc8e671d7e27f45088a391d2e436ca6d8a89222e4244a6594af145e440c54690df21de537c28384fd0c3a0b345a58f7715223b0487090f121da43ac8358cc70fce47548b290c329163b2c63d8c8d1d4a30043f8926d0b16161c3b0875f0fa231542fa87752a023ec487e956b1c621b4c37286e90fd2429470e92ad281a3c7488c8c4925ca0e1c3ad8fb320923d643eb846f223e1fd49c591dc9c473ce49fc95190fde35141978d85233217142fa85c112be28243af87610af6163c53f87dd291630047658c7b191a3a9451c916521860b343f38b4b23b20b2c7cc930d2a7e47543f887d12ac6388ca088133018e420c7cb91270fd20594a588f17264647444228d190de249c478686d71c62387489793cb1aca403a711d3f91a8a54642e085c512be28243f7832f0ebe1d842c78a7f0fba522c79c8c011d9631ec6468ea5147236148b29199059a1f9c5a591d905963e6490894af1eee2a447608a9b21c243c49648eb51cce3afc4fe8a11145e440c54690df21da43ac8ea87f124da1f4462a94f715f63e7c8359371198e264c74b90db29b62a2488b90ef2122537ca659475168243a45aa8b711c462b0ca958b3516664d8c982864b243a522488c8c4b25ca47fc99490831c1a1fa45bc8e312092497e92f8eaca6534fe4a8c87ef1a8a0cbc1d18f3923320b343f38f9f23aa459486185c10fba522c3f8858b0b0e1d843e8861d09fa141c6b89329213e1f5c786846f2495388e3e88d452a324fe42e287ef065e3ce46c2919923aa0b343f38c7b0ebe17048b28a390ec253dc7cf9371074617d44af8a090af6163c53f87dd291630047658c8d1d4a430c5a591d905963e64986953f0fe2161c3ba86032a023ec47118d711f663e9c3eb90771e4e10f4737917f22a605b40618182a61b1fc493687dd24224b2462a87df158234ac94387750c065404ab5930d284e131c5bc93051892264c88c8afb28d5434636090a521a24bca939c7d70fa21404939548b885e522aa8cd5190fdd37ae6468f350f3e4b745bc8deb1cd939ee73d879aaa3336143e893f90bea54647378f3b19ae3c7493f944526a23adc9418e9524a21404a328f492135335e79d95191cde35141978a090fa231549fc85f519ae51149a881a71d6e06a457d8e9524a213f4280850724fe257c94b87e722621fc4765860b0c1e180c3ee8a9b28ca1f7c96492112aaa204c027805325061f5c39e852524ee1564aa592b3230a0334069803b02fa027c0548d271b463a34a4d95430526346c78690c3229a409c31b87910ee64574a8d8fbb1b7645f43209258a30b4fe4292873b0fbe49b43f3899324fe0b2ca148c0126aa29fc8c282272ad236e464691ff25cd44c679d93f90bea351466b927f0fa2511492892970fce3adc280899312be141c27e8e9515f606a40d393512a3239bc1978a09226249347a38f490fbe426c409804f00a64a0c3eb872f0e76149493b93811bc6033481594b90076368ca3c94c506ce54c469380a319e62a644a392990446089c600950ca98b1cbc39d93810fbe264c93f949b014633cc04f8c01128e4a6454c8223044e5436646950c9bc74fe43f392770a4a1f7c93f82cb058a50a46008de3230a53142d68a98a1371f7c94b87e70fa24fe42fa87e91d363cd435d873d0fae426c113934b215242cc9f080d505964cba898ce6f065e4fe43ee955507764fcc04f913128cb1fa435d873d28ca4d2c06653f3a7e63e3aa32d1fb0d761cf4a328fd91b563d0a66bcf3b2a3239bc6a2832f0fa24fe42fa839b0746474466b8d1924fe42bc796950b22923c24aa28813009e014c13b82710fae49dca0e87f127e24d94a5c80d3019a519c01d8da32aca3c34a80836f0ea60d74aa18f291a4e33e4051809719e633ec0508fd920d246448d98569209638748d58187229e0eb467f8f36a6cb1fc4a8c80530fae204c6a2832f2a8a1f449fc85f5229242bc79d927f23aa0b2c162937126ca06047cb8d1301aa32fc938809719e633ec70e92991c7246cc0e890cb1fb21db498753f1a7f2542c79687d10bea4fc29b2c7d10fe24fe402987d724ee17d4737803b1b463c3437c8f410eda3ca43c793d2a83b) (ReplayFast.packedGroup 6 0x3e7c9b88e9b1b7a5062a2cd3f92a3228242e087dd242252bc2e2895f25923ad43f78d45085e0cbc80582c50776545c7cc8e671d7e27f45088a2f297a4d043f38c0120ae3dac6469451261a2a6c63d87d118aa17d43ef8ac10c06516494487e916f21b0435f8e2913263a5c86d8ed1152643847b79051034e3e1c51c928729b63b14547911d21be2a2c7b69117211a40047258e4914fe2beca3a94bb1a6d40069fc80850afa075480050518fa24c34a2893f90fbe4a2435f86c10bea51643f495190fde351419785c10fba10bc82b877520a2402c16283bb2a2e54d49c1841d0836030c05f947f2242013c99f8d2aa8a35144a0894510a021fc49fc95190fde0cbc2e087dd085e415c96e8403074e101480582c50776545c6758233245a355405c9204a8a335149fc95190b821fbc3f8842f065e1f74805905725ba0ffc1d39451034e100c1fc83bb2a2e1f442fa9083234a1fa480293ef1aaa3bbc902945f05f2351c1c3809f014a4daa675cd4527f254642e085c50fde1fc4217832f0fba402c82b92dd07fe0e9ca288afb1536282490894af12be4b2475a82c50776545c7cc8e671d7e27f45088a2f297a0eac53f8a9121c228e48818a8d21be43b483593410fce2b047b692311c9251d45a594cb16822d545b890ff21e23dec66390e90fbe4a1c9868ceb0352069c201840518023dac82c8c7b18aa17d428089931d2e3b1488e907b2216390c5b693db1db6434c87d8e5120ca3e1c77b939b0fae4ff45bc5065a7f254642e085c50fde1fc4217832f0fba402c82b92dd080610141dd93410fce0b14a8b930d0fa217d43f48e9b0d7647ec39e90650fae3d0c9a5854f0bae4a4c7aa5451885e0cbc3ee83a306ae3d8c8f18f23201e340405f9450a5bb4fe4a8c8a090b821f7490885c512be4b2475a87ef1a8a1fc4217832f20160b141dd95171f32399c75f89fd14224d045a587e723aa415c82c930d18f61f442fa8c8d1e6a3a943f48e2925ba50444108133017a031c9c181a7234a28e48028f8f1f9605e40b4815f257654a4a7f81bb1c3a4294aac9531201954a6a9492d124ee4da29c1c42f065e54d41ab9382a5bb4fe4a8c85c51a8a1f4498685f51e6a1fa47148b7920b231ec6468ea5141217043ee921112be4b2475a87ef0fe210bc197900b058a0eeca8b8f991cce3afc4fe8a1126822d2c3f38c0123aa2a6c6758a3925ba069c7c38afb29fe08cc96f85010d7e4eaca5a879f1fb245c417e8fb5225a4fca96fd4af145e52f48818a9321fe43848788f7b13263a5c86d94db151e437c876906b198e508c53f8a89222e43bc99594df29964b7aa7fc7dd242252bc51794bd22062a4c87f8a9b21c243c457d8f7b0fa23cd45bc8c010fe21f7c56092871ede28a483594db198e2a3c86f8f6d29be4b7ca65908d2462445c53f8a8b223a3b1474b89930a021afc7419371275652d43cf927d29fe535296eca390fa24c349fc85f51e6a1fa46a2951918f6323496e87ef0fe210bc2e285c10fba0eec9a08b4b0fce0cbc600900b058a4754a8b905724224b2454d8a0912be54d41ab9383206a030c05f87d724ee51eca3e89931b3208cc9f193551f962bec75e4d99a7f2546450485c10fba4844a5785c512be4b2475a87ef1a8a1fc4217832f20160b141dd95171f32399c75f89fd142228bca5e8a3922062a4c87f8a9b21c243c43e8930d23aa51eca3e89931d2e436ca6d8a8f21be43b487593410fce17d4a9a90350fae49dc6758b4b180231ec5608f6d15f6392c6638d98a8fb1afca3e8e82a8f74fe46a295190fde1fc421785c50b821f741dd93410fce4c3419785f52a6a40d43eb927720160d5c82b9383017e030c5049211295e257c9648eb5058a545c7cc8e671d7e27f45088a2f297a28e48818a9321fe2a6c87090f119d61f4479a87e918f6323496e8b4b1802140457d89931ef63a5c86d94db151e437c876906b198e366411993e326aa3f2c75eca7f0412082c50f8ebc9b33323496e90591d4a3cd43f387f10fbe2b049438f6d1d8a537c88e94751516445c84694cb16823664a3d8e311e8237ac70f530da61a5044a7b530da7f254643f78f39065e4c342199199059a1f9c16591d50f2e17043ee948b0fe247643b087d10bea3c0c8d28f9b2442180c9af8e310fbe387411383eb081553de986879527f217d4a8c858729ee155c2a78d8b24d6069c3f78f39065e10cc8cc82cd0fce0b2c8ea916521861e342e087dd29161fc48ec858b0ec21d7c3e8861d09fa14042838f291e563c343748e251c623874176906701061f5c8ee8e9b1f42117c9c58353225e037489b82270fbe4c4c9f39140a0cf4fe49d9906722a553de51c93f92a321fbc79c8d45065e4c342199199059a1f9c16591d522ca430c3cb87950b821f74a4587f123b215ec2c387610ebe31ec3e885f5288e506c9b886f92822187478694f70a9e38c41d18d711cde3874a1387d701d2089c89b8e9aa61b3514a8c93f90b8a1fbc1978f39180217043ee948b0fe249b4765858f14fe3b048ec857b0ec21d7c5049211295e257c9648eb5153631ec3e88c550bea32347528a391b0a3ddc8b291991522430c1df82cd059643843f38b4b1f3243c47338ebf13fa28445179103151a437c87690eb261a2bec8358cc71c46420c8d287e916f2180c5618f6d29be497c824950125ca02f488c8ff72596)) (q (ReplayFast.packedGroup 6 0x4c34a289341285a1f442fa8f350fd206a40d38c8d18f63b2c752926d18aa264ca118e9714fe436c54694db21be2a24876911720d643bc8488cc729be532ca3a8b4121d22d545b893b725125154707879f25ee2b0c78e873b2a562cd459993050c96487477f94892232312c62487ad070e1d6c97984fd0a0e4b14970855908de1f5c6f7c0832aad4ede6a293f92a322bec2e08a9b14121f7490894af14723ddc2e2895f25923ad43f782c505963e647338ebf13fa28445179103152643843e8930d0bea3cd43f49451268250b4a118a7f151a437c876906b059a1f9c4c98e9721b6536c544911721de537ca3a8b4b2122532c5a08b5516e243fc8788f7b198e43a460091d516f2323463d8ecb1d4a49b462a86c10d621adc9e887d70a4a4edc5618ef11cf23ed405c9253281a44647568c4b189237bc71d873b0c6a3f6c72c924708e23fdc8d284fd23bb1bb48ee909e9de34fe429286b114fe3bc473d8e110e7654ac9b193051e82126483e53b7a7f24c34a289341285a1f442fa8f350fd21b049e887d70a4a1adc3ba8603276e3fb478692b71c8150b63e885f50fbe1dd43019289276e4694397873b0dca4adc8fe4fd1a61a4fe4a8c87ef1a8a0cbc2e287d10bea3cd49be87e91b0a55147e890a924e64fe42fa87d12a3217142e087dd261a3cd43f48fd10fde0cbc6c28fc707824bf4a16947ca5fb4bf4852807b01a550b69fc95190b8a35146c285c10fba3f44a16803916964d1c3f78afb14124844a57895f25923ad49058e671d7e27f45088a2f297a28e48818a9321fe2a6c87090f11ef6264c74b90db29b62a3c86f90ed20d6331c1978fc7077e42a43eb9199261a17d4a9a87d11e6a1fa4aa28e2916f24df4ab18c8d18f64d047658ea528a249b462a808726920ec41d680d3009e29fc6ee8f01013e07cc5448ac31d8a4394aa18187222e3db488e8d0318964244a6f907b1d524464a65947522163abc7ba8b4121d2390c5ab91cf16da2dc4a738ed91db64fdaa3ed3f92a3217146a28d850b821f747e8942d00722d2c9a387ef15f6282490894af12be4b2475a920b1cce3afc4fe8a11145e52f451c9103152643fc54d90e121e23dec4c98e9721b6536c54790df21da41ac663832f1f8e0efc1e090a90fae4c342fa95350fa23cd43f4954516f24df46468c7b26823b2c752945124da3154a118a7f1512445c877909129be532ca3a8b4116aa2dc48038ddd158651f47da925316d654848848c01259a302488c946d1d5a44146258e3b180a39fc78091e321f2340ca738ea929ca2d9aa3ec32f2ac6315406992912782027c929954318964b3488c4ddd8fa217d47f68ddc9fa3361498687ef1a8a0cbc3e891d51fa21404a3e4fd1a7f254643f785c5059a2d2c9a385c10fba361457d8a09242252bc4af92c91d6a482c7338ebf13fa284451794bd1472440c54990ff153643848788f7b1fa22b0c7b7906b198e300416282cb23aa351419787d1261a17d479a87e92a8a323463d93411d963a94a28926d18aa264ca118e9714fe436c54694db21be2a247b6911729be4244a3a94cb21d22d045aa8b71236e51543cf8f1d0e763e7ca9586f9260a1eb490e8c4b209e44628dbd34727f254642e087dd0fde361457d89930b8a4b2416582c50fa24c342fa8f350fd2508c53f8a091536257c9088eb52416399c75f89fd142228e474b90db29b62a2488b909129963f4456194af145e440c54690df1eda537c1668b4b297a2a4c87f90e121e23dec7b7906b198e30046a2832f2a6a55145bc8c8d18f64d047658ea528a249b462a86c127a246dc7da80c324a65034a368ead1c763c8a8dbd3f92a32171436093d10b821f743f78d8515f6264c96482cb058a508c53f8a091536257c9088eb52416399c75f89fd142228e474b90db29b62a2488b909129962b0c1668b4b180254fc6a2832f2a8a4df4a28926d0bea46dc9e0854f295e3ad47338ebf13fa28445179103151a437c7b694df297a2a4c87f90e121e23dec7b7906b198e1cec90b827116c23aac7564fd1a7f21fbc19787d1261a17d479a87e926fa4d1c9a094510eea180c94493b71fa21adc35f942927a21f5c7f68f0d256e390692c8e410ad63ff49e053d181064f42939d3f90fae4c3493b94510fa217d4aae9272a68f4d04a28930d27f21f442fa87df0eea180c94487a10e5e1cec8fe9347256d41063e887df25121adc30187750bea430c748904126fe43f477991590dc21b8ca0990ab1e3e37fc7035341a8a24c349fc95190fde351419785c10fba31ec50485c50fa217d421783bb20164d04a8b91d518021f9c5a5945927063e1c28093ab0f7252d27c3cafb0fba4844a57895f25923ad41628f991cce3afc4fe8a11145e52f451c9103152643fc54d90e121e23dec1dd81a9034e3cd43f48f8716f208cc7b58c8d24da31549fc899328464b7c74b8a7f1d4a436c5468edf29b6437c6478a8921da43ec88b906b1ca243bc8488cc729be532ca3a8b4116de2d5480390d527362d4459d9363260a441c5618d37243a4dbc71d85270e76481405c8e7aa58b13f4283906ea20f264c9fc92891fa24a1c7208f41220e4f0404192c4a7074fe4a8c85c10fba51641198d450fde10bc197900b2a7e0eec9a087e7058a475482b9451261a1f442fa95632a6a4e0c1ab90350836030c05f87d722ee48147e58d5d0376) (ReplayFast.packedGroup 6 0xea420283ff074e0fe487e9297216252d480286030a4a499a94bd3f92a321fbc2e087dd1a8a0cbc9a0843321d63f1c1e085c5261a514485487d723320eac1ff83a721fa3f5c20183f9080a0ea41df85f5252e39e47f48e6f0a4a4564a0a85590bb245cc9b6950ea1fb1fbc1978fc72186402c3e885f50fbe1dd430190fd1f6247ec3f491a50dca1ba437395710e5e1cec8fe920f1c1637fc9d395069e2f1fbc1978fc72186402c7d887d10bea3c5c78c95450ea642ac93b8fed19c14a5e3f787dd1f8e0f0494b922d22aa33543f387df264a49dc97f50eba7f254643f7934108660cbc2e087dd0b8a1f448ea82cd0fce43ac28086bf26e2420ca0d91bd26be069c0d48def24e74fe43eb852524e543ae9fc95190fde0b141658d45268210cc986832f0b821f742fa90eb044e3f5c85982f306a638a4a11949125324f4473c8fb501721f5c1f58525202e4564a0a83cd074e3f3c7d4823102d2057c669949aa1674fe4a8c87ef0b8a4d0487582cd0fce4c342e087dd0fa242cc0418e9b0fad42ce16687e70fd219cc35d8227058a0b2c9fc90b3276638748968fff1cde38c406a87d7007648da875d3f92a3228242e087dd242252bc2e2895f25923ad43f782c505963e647338ebf13fa284451794bd13263a5c86d8ed1152643fc54d90e121e20b345a587e7180235149a0843328a249b4986832f18f61f4462a85f50fbe2b043018f6f21d63f443f48b791fea469451c8afb09fa141c94394db20d63b145478cc7223a437c5458f6d222e537c846947529962d045aa8b71200e33f473c808501063ed405c8a7f0fae38e4929907b0a4a49dc7f68b6b2216456470f95211c8615bc748936316ce3ea48b2911529ce05ac0af83a7239a43e495c921321ae30149cd8c03210933f68d281a70fd238a43ef87750fde0b343f382c505964754219832f0fba4fe467e957125ee1cbc39d91fd22a639bc029804f0fae149493b855927ce4d34701927d0dd23ecc95b906107760d5c20e8367074e349c9024e038fce117c37c95071e1a380c84a931122f1454e3f48e2906a60bcc3f782cd0fce0b141658433065e4fe48a98fb724ee1f5c66880312aae03541498d2699fb0bcc9fc86b70f324a0c7db4ff59fa21fa4a2887df0c061dd49fc95190fde0b343f38d45268210cc986832f0b821f442fa8f1726fa3fd473c80850106030c05c91590fae3e5c893856d0ade49dc67e8f0d1d2245947e583a7083a48027fad3f92a3217143f78d45065e17043ee934108663f443f4937d1e2e0d4c1cd8d19059a1f9ca2382f328a21f7c3018775058a0b2c8ea930d0fa217d47fa93d324ee1be47db8f0d1cde014c84b957ca7a74fe43f7832f268210cc7e887e926fa0bcca2887df0c061dd416282cb0bea1adc3cc93d31f6f1f7c3f793f922a63edc9e684051ebe3a448b24ff59c520b143eb803100a603548a98cd11fe93f46a2887df0eea4fe498687d10bea47ea9a0d451261a4fe4a8c87ef065e17043ee85c50fa217d49a08fd1034e06a46c28f350fd250b49db90a91f8e46643eb83c1077e149497e90150a021afc8588e83296a11cc944879f282a3c7480284f10ab23f640758fc32356044c0888191032a4db40698d271c420a4c6b08fdea02b4fe42fa87d12a3217142e087dd261a35147e88f350fd24edc3f7832f1b0a3f1c1e092fd21521f5c292919928a24d04a1681a9034e405404393491a6252e40698e7b009e027c78e8d272936346ca4e50159a8a4fe4a8c8fd115f6170454d8a090fba4844a578a391eee17144af92c91d6a4c34a289341285a482c7338ebf13fa28445179103152643844c98e9721b6536c54790df21da41ac87f90f11ef617d43e88f350fd24edc3f7832f1b0a3f1c1e092fd21521f5c29291990352069c6468c7b1d963a949368c55202a508c53f8ddd15122b0c88b8f6d2122537ca658b451caa4b8ca2a879f1e3a3f649488e791f6a45646dc9119180250326dccf1d189631247d983871b714a4619794b901a64a449e0809f2476526c68e9270a5c735149fc95191fa22bec2e08a9b14121f7490894af14723ddc2e2895f25923ad49869451268250b49058e671d7e27f45088a2f22062a4c87089931d2e436ca6d8a8f21be43b483590ff21e23dec3f7832f276e42a43eb85251b0a3f1c1e087d10bea3cd43f494231bba2b0c7b694df168a395453f8a89222e4244a6592fd233206a40d38c8d18f63b2c752926d18aa4b8c73c8fb522b23004a069119189631247d9838706fa36e49418e591a461f9a6dcc73b24b24b946dc8d61223e156272ccfd106fa0e1c7d993f90bea1f44a8c85c50b821f749868f350fd24edc3f7832f1b0a3f1c1e092fd21521f5c29281a9034e51443d092830a9e39643d78d231fbe11c48d2938b09fa1bac8ee52e3a42252bc51c8f7712be4b2475a920b1cce3afc4fe8a11145e440c54990e113263a5c86d94db151e437c876906b21fe43c47bd8f6d29be2d1472a8f350fd2508c53f8a89222e4244a658b4116b643a485487d7252e034c3f38b4b013e4b8c5aa8b6f18023bc29dbd3f928a24c343e885f523aa4edc28086bf296a534c9d553b79a8a4fe4a8c8fd115f628242e087dd242252bc51c8f770b8a257c9648eb50fde0b141658f991cce3afc4fe8a11145e440c54990ff153643848788f7b059a2d2c3f38c0123aa))) (q (q (ReplayFast.packedGroup 6 0xc43eb50b58e7634140e781851a8a1f642fe8191299200c43eb549fa93e1f726c4c7d90bfa4e946c4913c9cf31f8427d861123494cde3f78335266d47ae3f782c523d534063ee8d5520ea403c9028e8d01723402a92c5c50fba4014a928d5520ea456480792051cf23a3405e8d01817e340485a5109a2124474604907b2732442c87c8c04aa4b4014a9250f9a1f244548e794e69a8b4fe42fa8d450fa254642e285c10fde1f741979451268250444108133026a3e5c78184331f8e46641e083bf075210141ff83a707f24c340d391a5200a180c85b94f32a061f7c0f48e2101d24c8406891ad0fce00c40168d7903261f5c1d287f305263a6a986cf031f2e4fe4a8c87ef1a8a0cbc219919908060fe41d383ff080a0eac2e087dd1f8e0f042e29341026a04cc4109451261a558c1d1956707361f5c68c90fd1fae4d2c78b954524e6334caa3822f1a154d2e9fc95190fde17043ee832f1f2e3c0c2198fc70b8a4d0441095670fae1fa435d8e9b0e7a1f9c9a5940526413c0e7cb93f92a3217149a088212822514498687ef1a8a0cbc2e087dd18f61f442fa8f031fee069c8d28d85200a180c8058fc72332482c4c986bf021603ec3cf8fd90f623f0c97981e91d99482e57d8ac3153628243ee9211295e28e47bb895f25923ad43ef920b1cce3afc4fe8a11145e440c54990e11ede41ac87f8eb31ef632347658ea5077e0f0479a8b79180204d40998821282249b41978c551d2e436ca6d8a8f21be3db4a6f8b451caa4ae471d8d631ac20ebc1d6953714fe51d454490e9222e4234a658b41209a2d2c5aa8b712a564c1490e94892232312c3d793390d821adc7568d5d1f79413601c932103e6061295cca090fba4844a578f7721fe2a6c7598f7b168a39547808ec5223a2a2c88b908d29964ae40dc904d23de446462592e50f5e1cec3d04fbd94124844a57895f25923ad49058e671d7e27f45088a2f077e2de419780311f7a03445a580a503e64aec7f581851e02053ca56907128d93fde6c28ff716f24fe4a8c85c10fba1fbc6a2832f0b8a3c0c6468f9726822084a28926d261a31ec4af87d118aa17d48058fc7233254d4aa28ecb07820efc75295670fae49dc820937d24e6264c8618a3924f60d44780951d16963b4293dca391586482c19795450fba558c57d8c01026a04cca08921125922a6c5048c5524f60e6c5a58d19298e3b4471d83ad075e29fc8278eac9da32bec54d8a090fba4844a5792c91d6a482c7338ebf13fa284451794bd1d2e436c7688a9321c22b0c7b7906b29b62a3c86f8f6d29be51d4762911d1516445c84694cb16822d545b8900721fe43c47bd8b451caa0cbcab18c01026a04cc95c8d5b02be06e48f1943d2abe340c53f822f1d52413c95d8f711eea2dac72191cf239a5484a7390d71daa44246038c0b2209430e3f7832f1f8e0efc86191991f623772820c3bf21860cbc3ef90411f633ec41d7835d2879559e19795669fef4fe498687d10bea3cd2781d3f9261a1f442fa8f350fd13e5e9fc951926825044a28930d0fde351419785c10fba1f442fa91d5059a02f406390830fce1fa47cb84331e060d4c8d290050c061f7c7fb94a10d7e041caae9273237a406c7ef83a51aee093c97c91b51ee552869fc95190fde0b141978f97086651442fa934128221f442e087dd23aa0b2c84182cd0fce469430187df1fae089c78187e910424c34a508fe90fae4a0c93b85250f3248847188499282a55da7cbc7d127f24d04a0891d528a24c342fa8f970d7e4eac3cf87b129693e5e6c28993191a1f449fc95190b8a1fbc9a0941121062de43f482cd0fce031c05e82c505962bec600813502662084a28926d261a17043ee921125922a6c63d8a0912be35142fa8f97034e469451c90050c06183c30887df1fee542493b90d1228a4c547f194831c7654fc08292831df23b2c7528f9914fe06ac9a98e529f332b0c7cc8b4b0fce3004ab48eac9df31fbc19790570f72358c6b08ef9198a49f2a9fc7ef0fbe54fc561899316f21fa416282cb1f320b345a587e718024844964832f18f63fa41118a7f2ad23ab47528ecb20ae1ee480691269d5b52bc75a8e671d7e27f45088a2f297a3a5c86d8ed1152643847b7906b1472536c54790df1eda537ca3a8a89222e4caca658b4116aa2dc487f90f11ef6331c8748c012a563ab49b19253277a3832a41c7df2a7e0b343ee921125920cbc54d948324863d8a7f1c7df2a7e264c3f482cd24224b2450480531fc63f541119242a62b1f741a8834b262a38827eac7e9065e3d8c8248155049e3fac0108fdf1faa332ca4c514588c211c433d9144aa132b0c54d87dd242252bc9648eb5058a0b2c7cc8e671d7e27f45088a2f1d2e436c76894db151e437c7b694df297a2a4c8708f6f20d61f7ca9f8c8d065e31543eb80532a12484ca418a7f22363d8c88c8f1d1d4a1e843d98ecaa9071f7c3ee82230356520aa84c7d702aa54227b1cc55242644647528ecb1ec61ee4893c3a523a23be27cbc7d127f254643f793412822420c3f480c7058a0b2c8ea813328a24c346a2832f0b821f742fa95632a6a3e5c8938165296247444228d19237a526437892710d821adc36b86cf2a3638c470e80e7225e4f2c6b28f22a683514498693f92a321fbc6a2832f0b821f742e287d10bea4d0421990eb21523f1c8cc87d70782) (ReplayFast.packedGroup 6 0x163c0a79168999f55ac3f487ef206610cc21787f110a635143ec850127f2499473e922f0b1a130c66791a50fba4014301901923b245a4abc8dd10fb2458c239814f0fad458ea0987d922c64bb42a785590e7648848ea90c89ba337446eb86f50f624ce2864d2651e1a4bcc3f387df02a24324a9b9321266608fc8968ff907ea46aaab5c7ef206610cc21787f11a8a1f6428093f924ca48bca1984792ad61cf42c687750fbe50d4a0993f90a9d407634e901c9f971f2c7e587f0a06740cc43d8d04a06735143ec85010fba40cc3e8928726da21e48d287ef245e4db499b87e70b1a163c43c87d123be35143ec850127524bcca6990190c061f64280919525e61b3c85181e3029e493a851d0050122428c8f3925ca6db1fbc9d4936d0fa235143ec8501234a48bc80c92651dd14a1e3ee87ef245e1fc41dd832f22c94dc66a293710fb140ce3e887ef1a8a1f6428090330fba48bc9d4928726ae163c82b93370fe21f9c8f29308a6af1f7494390050fde4ea46a287d90a0248bc8ef93570fe20eec8b290ad1f12420c8de91bb0dea0bf490f8ee706ee350c6a6938d22a239bc9ff5357a50e1fbc9d48d450fb21404819922f0c061f7c93294350fb2053c3eb847322c24bb419784a526ae488282bc7ef065e415a943cd450fb2140481991a4a3bf1fbc16291dea75335149d452d58fbe4b54943907e9f971f7473e8fcb1d8551361a9944c9f970cbc3f74cef99de3f2a761d0570fdd41fe560907f22023b0c7ab8a2d22062a4c4fe8a111452536c54790f31ede41ac87f8f3d1ef62a2487a8f6d29be2d1472a90e70fba2a6c96492311cce549a9b6cd450bfa1f62999d33326d950d6a1a8f68a7f317dc2f893f90fb1479611291e49eef41fc8808ec31eee2a445169103151a43cc7b7906b13fa284451494db151243d47b694df23de532c846911723962a6c54c911d0b864b24762895f29ad48be3e8922ea4bb49743ef522fa45e0cbc91587e907563ce46a287d928921fc435f923d0fbe17f48108fd91c663a341d890050c1640643d88fc325e64eac8ea92190fae4acca30522f9a8a1f642fe8e33234948ae1d58f391a8a3e043ec5449885e51246a287d90bfa1afc8108fd91c663a341d883af199e46949159005245e3bbaa24cd450fb217f471983bb199e1f72915c7dd1a8a1f642fe91a5200a4064301922b1f961f7ca2483f1225938ce6a285010fb13a3674683c91cfa38cc0e383ab1a8a1f642fe83b11e721afc280945526ee3f648df87df0e7a1fa421787f1296a333c80287b1271e46ac9798f531d0a49a28dfcd450fb21afc7468e7d26ee1dd421787f09d1b35143ec85fd0fa2140474691bf29693a366a287d91d1a40143e894b49d1b3a348e88d590fe21f741dd8d450fb20ec435f85010fa24ddc7ec8ee7247e1bca746c3ab1a8a1f6479c8e8d0d7e3fea746c1c71ab21fc43ee83bb1d1a35143ec85fd0d7e1f449bb93611fb23c740af92f09ab30eac6a287d90bfa3ce43e48d590d7e1e6a6acc7c91c66071c6a287d90bfa0ec439e87e91ab2401430586030fba1f7c90993771fb21ec48d5850125e61f9c19695051ff23ee474287d6a427351435f87d89ab31f246a294b50fb138ce1d58d450fb23ce47198737224538ce7198a39065e35640ea8a811d82073c0e983ab1a8a1f642fe8991191a0ebc79c8c55242634146a98e7d085e0f4c6878f8115f61fc47658c7b18021cec3f48b790c06182c75286bf0a0249b477687df15861f7454d911926ee4d6c1068eb30f622a444bb8f7b25e643843f38b4d1ede41ac663936d1fce4a54908921923c228243eb8559274a488c2228f7c9fcf071c7f3536da6da4a726a9cf39075635143ec87d11a0a0ebc6ac8e330bfa354c83a8fd90d7e4ce26a9cf39075635143ec87d11f021fa468283af1ab238cc0e3860b1aa638849d387e70d7e140498393769c430d2c7f34d539af2354c71050758fe241d41dd87dd10f614047704d0f9cfa3a0a719d0051a0b35143ec87d1296935660e38d59079634147198e8d0fa235143ec85fd1a1e21ec2808ee09a1f3514a5a87d89c6735143ec90050fa252d2999c543266535660e78d05147227cc6ac8e3303aa2a0476081c7075635143ec8991191a0ec41d78f391412061ca578d0f1eee2bec54890b51a1a083c106820503223c04561897720f628b479e907f22063dec8808a8d13fa43cc5088f6f145241aca6d8a8921ea3db4a6f8b451caa395c3e491ff233e315466d860b2969336e0c2818719b61f7454d949f1eb647e488b8ecb1972423463d94cb1d4a44649368c01281a53bc0568e1ca33f35143ec8f390e6e448a667d1a5237f21ec7704e578fe2527c3e88d450fb2395c43d94b49caf35143ec85fd0a023b82873cb4521cd343651c8d0513e62824a578f771522061c57d81851a1e34346ad8e331d8235143ec85fd132232343ef8ac11cae4b5494385431e7a08b483f8a2d1ef646fc8809103033227f45468ccf142243cc5b08a291ede536c8358a8921ea3db4a6f8b451caa41ec5bc919f006200e43eb8ea90fce2d2ca64903f28ea1cdc92c8e97260a3b1459f911d16aa472ca6c90e2a33f1f7c301919ea1c7438c862519f8fbe35143ec85fd0f9248f43ba91a509b6467a83dcd450fb217f439e84790aa542d668281cf030a35143ec85fd0e7642d43ef85432992)) (q (ReplayFast.packedGroup 5 0x33bc7c24e839a8a1f647618e82a5eb3b0c6a287d90f9e1cdc74192f50fce35143ec92650fb621e476187370b82161c2c585570a025214682913d1fb254e470c90051b82369a97ac7ef24ca1f6c16683351a8a1f6443c8ec30e6e4bd43eb87cf0b8214049d49485224634147438fd90b0e40143798dab0aad451e126808d228d53463f7832f085e5342761cec3200a3412761c7ef1d860ea41d3885924ca1f6c2e085c527ba46947d1cd450fb2140493287db10f21fbc9d492eb0fae3a143f48fa30b0a50ca9eec7dd0fde1f2c3f883bb27ba0cbc6aa8fc7240a02f468051a59a8a1f6428087ef1d860ea41d388591e7249943ed85c10fba21e48d28dcf09521ae434e901d1b9a458489586ef0fd239bca26938b0c6647441979447034e06a48ce87d71ea248ec6bb9205077e52b28d2cd450fb2140493287db10f246943f78ec307520e9c42c8f390b821f74a09900f27524bcc7ae87f107764f74a2f82fd27dd403e93287db0b821f746a287ef1d86504c43c8f39201e0eec70687f09ebb1f6c3ec92f30d963c343678f5d246a4562706c7d90a024ea470686cf25e538363ec85010fb6383424b91591b4244f2807d41324ca1f6c2e08d450fb21fbc7618859201e4dd47e3850110f246948f48d5b1aae0e9c79c8ddb2a4a180c9b891d10cf23d446bc84051a66503c8ac53718fde3b0c42c937526e1403e19787eea8271fbc19792650fb61614a098d450fb2140443c852528661f5c018818527521fa493287db0b821f743f78ec3074e403c1a685c510b247ac6a287d90a0221e48d283a925e646547648fc7203e46f47a88d551aee3c3480d8e3105d23872764c3a7201e47a41d483cd07763b240f38fe50fe21f7c92e8e1d0dae3fe4200903aa03b1ae480e54ad806252b47b94fe581363f92761cec30fde3f2c19791989f9710cc3f74ec38fde10cc3f78c7b1a8a1f6493287db0b8a2bec2e08a9b14fe28243ee9211295e26444af92c91d6a44044fe8a11145e52f454890e11472440c54690df21da41ac7618fcb1d8243c47bd82cd1696331c16282cb2742399c74b90db29b62a2488b90ef29be4caca65832f21ce2d045aa8b7121d23e2476587f110f245941df937116962d543ec850124da1f9c6008afb0cf219ec3398c550fd22de473c91a5200e180c30787df15864eac69993a91b121edc975948d20de312c3eb8b3b223241245a890d31e022db487d8ec52a4244247284ec3a4ca1f6c2e087dd0fde10b41978ec2a4cb4ea49324da79b4e37b42e98ea2a4cb1fbc6a287d90a024fe493290331cfa48bc21784330fe255ac3f48ccf22c211cc3eb8e85234a4bcc80c87b12672) (q (ReplayFast.packedGroup 3 0x52bc6a289910b8a257c9648eb5220227f45088a2f297a2a448708a3922062a3486f90ed20d63b0c6468ec121e23dec43c87d918f63e0479c858b0ebe1d84a4591d90fe23b2c600926d1d4a14049d49433274a44f497587e916f239bc3eb904900623a1497292f3223237a43678f0d25aa48cc7d28e311b3e4efc4bb8ac321ee3db473294df1a420b2c0469147168a3f348b3956701a2053472a8cdf034e07bc0f492091eed3e066a287d91d863e043f492650fb617043ee88790fde3a0c78e8501275234147d192eb26724bcc80287d71fb21ec401887f10776534421793ef1dde0b2c16291bd22523e2c967912d19c6) (ReplayFast.packedGroup 1 0x1f8493287d127f23b8428087d91a8a1f82932c7d10fde49943ed92f5065e315457d85c1153629fc50487dd2422)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000200000000000121000000000000020001000000010100120002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000200000000000121000000000000020001000000010100120002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000200000000000121000000000000020001000000010100120002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 44, 56, 64, 96, 113, 168, 173, 176, 225, 248, 253] 0x2100000200000000000121000000000000020001000000010100120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
