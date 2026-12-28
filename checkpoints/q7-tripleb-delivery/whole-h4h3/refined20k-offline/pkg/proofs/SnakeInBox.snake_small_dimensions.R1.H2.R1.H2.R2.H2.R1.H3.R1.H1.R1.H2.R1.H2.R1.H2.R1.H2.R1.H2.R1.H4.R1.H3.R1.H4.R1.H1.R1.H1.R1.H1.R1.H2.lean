import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xc21742d855) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x108175) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x1de2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f22e45a839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2cc51833)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d452895)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346288d)) (.fork (leaf 0xee1d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15787e)) (leaf 0x1de2fc578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16e2d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5a034)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e43a839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1c629451883) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822c457831)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1111b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2e45a895)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a22c448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da344668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1887092ac)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b435863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1622bc54831)) (.fork (leaf 0xc21742681d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x15224444809) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xc21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e22c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63746d89b)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1622bc48831)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2844e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c434831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f897) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e29c4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1622bc5388f)) (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12223c46889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622bc56891)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f81f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b61742d853) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca19431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a23346288d)) (.fork (leaf 0xee1d439863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca1d432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x188f0a2ac)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be3746d8cb)) (.fork (leaf 0x12622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e2d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5602c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642b849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16629451883) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca334648c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xde1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2844e895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18c7112ae)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6604c)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce18c23827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45b899)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102175) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4e4ba89948217042c14942cf859e1d9214ec69f05390b2e384871105960b3e60b8766846308c45b488b5115d0b364af8b7485971c24388876485932dc42b3837a858f1b5c34c42c58c16183415d42c194ca0aa414f42bf909221345c240e981d2038c09d884912750506807814120210ad615a8b648577299436e8a8312ea292a15bcb650e161c6c3b242b58ebe30943b042b38dc61cca154c90316d10a7e3998c250e610a765b38b6f052e1e943d58129025a25c44a58994852f2d9c4038c3910090a4e078812884af387c12b8e2085230a5c5b6426984d22dca147c29316d90a365b8828517ce0de2143cb4512ea2b82142c37d16e10a0614e8b6c84ff168c5bc427b866e0cc409342658682099213cc18709e109d609987a50fc21e82139c29d17ae0a5a138c413081e04aa136c4110b9a100a133ca0504cd09a608789d904cf282409642658676049a131c5d90b3d097e2cf825d876a0ecc093410f96e6275408789d884b716e4448425987560ea4093425387060e24095424fa06241020cbc1971d0909360cb8e828497065c7404249832e39fa123c1971cf9052e0a58d94848b052c6c9423982963642119c14b1b1d08ae0a58d8c82b7056c6c3422782b63612107c15b1b0507d60ad8d8083df056c6bf415f82be35a20ebc15f1acd07560af8d6483a7057c6b141d182be35820e7c1471ab107360bd8d02839705ec68041c582f633fa0e1c17b19f906ee0ae8ce082c7058c66841b582c6333a0b2c165198506260b28cc082b332cc0c48159194906be0c48ca082e72d740b940a996c202a20d4c96116e9068e1d8812683432dc42b3819f862e0dd20cec77d0efe2e120cdce991d36066618c8b70832f39e40008e7a832b22cc45a88b7117204b44d389ab17090606046808682d7336466d81618d5a2da20afcd5d0266357a0adcd7b1afa1ef20abcd6b178635b20a8cd971b3206d43ee8b668297362409b8d8a829335246a38bbd1a39051e0a38d431a61051e0ca815102f634140bb8cf702d6339c0b18cd702c2052c0ab815b02be05240a3903f207a319a0a3c14718e905260a48c8282bf057c646415b82b6326a0abc1571955052e0a58cba82c30584664415182f605dc0ae816302ca346468d8d091a0633cc67a8ceb19c63344661818102b205446518ca5193e324c05b8c90830332cc6578180832b05ec0bb815d1a5a34bc68e818d1a2a340c67a8ce119b22e9c66d418d9a3a341c5da8d0883130624647812f192106260a88c9283031d3c5b2417b99f204d467d417782ba05ac672415d82ee05ec0ae815902a232d465b8caf1946329464f8c93016a32420bdc165198905de0b18cd282d705ac0b28161198d05ae0b18cd482cb32f40018cbe82c7332c0988ccc82c3052c0ae8cb88297055c0a58ca882af056c0ab8c9882b7057c0ad8c8a82bf057c0b0903d207631920b0c14718e5057e0a48c8082bb052c0ac8ca68297055c0a58c9682af056c0ab8c8882b7056c0ae903b2072318a0aec14718e1056e0a48c7e82b3052c0a88c948297055c0a58c8682af055c0ac9039206e31820acc14718dd055e0a48c7c82a3052c642815102ae40d48198c5c82af051c6354151829231e20a5c14b02a240dc81a8c5e82a3051c636414b98f605265b08c76828f2d7463441458012303c00541438012303400541418012302c005413f80123024005413d80122ff4005413b80122f740054139800a2e540034137800a2e4c0034135800a2e440034003800a2e3c003400180022e34001413380022e2c001413180022e24001412f80022e1c001412d96c62d7c5c0412b96c22d745bf412996be2d8c5be412796ba2d845bd412580162d6c004412380162d64004412180162d5c004411f96a6002a08ecb510015046e59a800a82332c4c0054117950a002a08ac96d000d044e4b58006822325a4003410f92ce001a086c965000d042e4a38002820f250c0014105927e000a081c7d1000d04063e7800681ff1f2c00340fb8f8e001a07cc7c5000d03de3e0800681eb1e7c00140f18f32000a077c797000503a6369800681c71b4400340e18d9e001a06fc6cd000d0376365800681b71b2400340d98d8e001a069c6c3000d0336360800681971a5c00140c98d26000a063c68f00050316341800681871a0400340c18cfe001a05fc67d000d02f633c8006817719d400340b98ce6001a05bc641000502d631f80028167001c31e80048163001c31c8004815f001c31b8004814f001c31a8004814b001c31980048147000c3188000813f000c3178000813b000c31680008133000c3158000812f000c31480008127000c31380008123179c004408b8bca0022042c5830011020e196800481030ca4002407f864e001203dc325000901e6191800480ef0c6c002407385c20002038c2dd000101be169800880db067c002406b833a0012034c1990009019e0cb800480c30584000405f82ba000202dc15b0001016605a800480ab0214000403581060002019c07f000100c603d8004805f01dc002402d80e20012015c06f000900a60358004804f00cc0004025805a0002010c0270001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3aca11cc4291d8108ce119823903363a8a11cc42d1d6108ce2148ebe841f083c119819b1d4108ce2168eae841f10a475e41f583ea083c0cd8e9e841f10b475641f588523aea0cbc19703ea11cc73441f5885e39da0e9c24d03a611cc73341d3885e39d20e1c24b038611cc73241c3885e39ca0dac249036a11cc73141b5885e39c20d7c1af047207146b9820e835f05446cf4189831208cc0fa81d31ae106260a88d9c82d7070c1fc816b036a06240d784308bd31edc5b445e796f2175412f446d9e7e3d041d6846c8bcb2db40d9843c88d32ddc2ea84688bbb2b942edc57316e10fbe00083ee87c72d9c42583e287af04bc1eb44fb96ee2c4415484fa8ba704c404683a1010d173e09981b90306059a163c131058d0b2e1658b648463089411843b796f20edc13145cd9a921dd46a345b9949230b4528429996da0c6c5e682988b4b2de42d48bd70b450c261848b648b3f167c5bc45a18b522de2278c4f116ed167644a8b688b37224c5b4459791322da21f2c3e516e5165600089488b232aac5ba4143828618522c3c8e716d916164718b6c8b0704d436a458193ae2dca054c2e1015115f600082e28af727645b94565933a2dba2b1c13302cd0f9e1f38b7287d30fa45b943ed87da2dca1f5c3eb16e5157e09b87d28abb04c4043435586aa2dba01bc12f006d0d4e1a98b6e89e713cc5bb455189f62dda27bc4f716ed078e0f18b6683bb07745b341d983b22d9a0f0c1e116cd153609987a085b304ec16c437786ee2dc22a2c35d16dd0d6e1ad8b6e8a7f2ab45ba453d955e2dd229dc80b16cd14de4068b668a6b201c5b3452995622dd2293c99516dd14760a18b4e8a3726645b7437f86fe2dc21bac37516e105160a28b548a3323a45b6451191222da2287caa716e914262d08b7889fb0a645b6429b85362db2139c27316d913d63b28b6489df04c434c44ed8ed22d92275c75f16c913a63b38b6489cf1d845b244e591d62db226dc76316c913664728b6c89ab23845b64379828a186a0eac13310e21e843dd405196ea2c141bc832a809f01440278b6f0cc62d9a0e2c1d5038a3544268cd471a921dd45b244c39a0e1bec68441db83b62d9a25fc3450696049a256cb770bc22ddc0c381ba894f291c6278a4c8927372c4278dcc89232b946288adc886310c465843fd87fa4012242c3fd200505ae0b58cdc87f30fe46764483932e2dba23fcfe11fc615cc5bb447b8ada15845c144799dda0e2c77744779c3e22ec71044759e7e282c7a044739cbe110472e446f9c5a387c7108bd888db286c5c2446b923e2382234c31709f511965038a031709118e2b581ab0a71114632a899488871f843f48128888324b45b2443d96da0a9418d429596da0a9414a8439845e08b4093437b8d7a1d7a0ebc671039f0dec5b841cb89ea2dda0ddc57107290636097864882f71fd43f6812882ef2da444c8c351129057e4dd89b9025105765798a8f0761056e208840d1705055e77683991ddd052e5258c57148d051e0ab81d70296056c0b18d7902be072c0dd814702ba05dc0bd8d591ab606340e78d091a921c0466d41cf99c233d40e78d091a9233ac39f8b64839f340c6788d011a2e34a46988d3e837706ec68881cf029234920e5c1cf0292072c6948d41028e356a0ebc1511b45055e6db8db503ae36940ab8da683af058c6ba8227048a05960a88da082c7075c21c81651a82058c0e58d2a8873355c0e2c1651a7634c20b2c1631a4e34940c681591a19058e0ac81bb1a2505660e28439087a058c0b2843102b110f60b58cde88730fe4677443196ca32bc3388cac885f39ac09d8e6c885b3a9c09c8ea888533ad44bf8eb6884f3dcc16a8f748817102c5ba8fd9160e3f5a205cb6f08162dd47eb8b091fb1102e5b38fd70ab63f621fed00107563ffa1fdd0210286408a0e6d029028a40aa0e5c1bb1a2e07341fc817719e506ee0e583fb02d606ea1fdc3f919e105466cb815116da1ff46cc43f999d20b8467543f396de25dc532865313290fc65b78a6516de19744b8899487df0c441a282e287c7195c40743df8d4a226a1edc89716d10f6657a8ae287af1b64328864887a72bcc57143cf9f7614347de43c796ea2ab46268aae878b2d9406c80e30ec10f0e4e98b728783223c5b443bf843e2e0a07bc83b01ee20fa1d6cf3f1e820bd45118b7283470eb40d143b195be30fc57343ab86f22dd21d2c5a516f10e5618b84f0871b2a2c546812886fb20245b34379964e2da21b8cb650ec6034c1b7c76f02590db606780d1024d0dae25384a5024d0d9e5b882d506fd0d8e4d289af02590cf65b989d9189a276a069cb650ec6034c3af432d93aa2dca195caa916e90ca650f8a2502590c9e56e8a8f16e90c96579897315bd0b060d3827285530c5c5b8429d89f62f1427a42619c3e0984710403f92e204a201ec8c1117a2e1201dc843182e210201cc03b16ce00f45b78039007e000c0978b6515f60aa4160829d16d10c8e4b9899486430de45b8431f9ba2379a18ec9dd16e50c6e14a8b6c863315c41bd4309819a036c3b243079fd604fc7f6430597a60a5217acf3f082a3d02176c12d12aa2772173c39f0b490a765b78a650d4a0a72170c6bf16c90b7e7888f26827b3dfc09e8f8085af402c16b42dd8932167a16dcbf30b4d05060a0901485af050480942d588ea2dc2169c6dd149d) (ReplayFast.packedGroup 6 0x2d04375478d808200da3c4c0b7016a13aa3c3c4f5017613aa3c2cb7516de04b433f8957022a15923c1c76f0cb21ab460c87348f031dc43b98b848eff2d943b686b109d91df6355832c8ed3306c18e467d8ed2306433e477b96ca1db435884f48ef315a429c42c78d6e0b1a3bbc9030cba0a7a33ecb69116a19f23b4cb69116a1ebc1ed4767960e2dd23b2cb67160a1ec414b4763890604342934761862615f23aecaf316e91d6e5798b6e88b71d6c53a845b16dd1d6e5398b72812b011401b4089812a02223acc7790eee2e123abcf0d0e033c9479b87008eab0e3c09540db908e04b2066c0db019a139a3a9cb69116e1aa40ac47519e3e06267998f4882b32da42cd8c310b3905260ac814903111d3e04786088e3b0a9438e8b688e9b3bdc3a5cecd1dc11d267dd8abf1f7908166e582051b991d1e79f84251e811d0e7ce8fae8e831c0c29d473f9b9621746e6472f9bea37f2194cf3f06523d0206cc0d9019a15ea394c31d01be0cb2392c3490686049a391cdcb10aa3732390ce87059a3a22380c6470c0219247af866304961c02385c8b30e151c4e3898b768e3b1ec45b34713862a0a7207fc0ff07b51c3e09784388e1722e45c2455d9e6e3d32044c0890ab91c2674381a91d111c1e29a80bf0a6d1c162218ade8e0730c41be47018cce3e4c37c86ff9f421bf67d98fc28df317ac21381410c361bbe0e282d704891bae58781448dc308943608c2304611b5e45b812c8dab22dc2c146d385862e0a368c349068610e2367c7d50fb204a2366cdfd1c251b2e45b86b511551b2600084388d272dbc32c84830d26031460c87388d8f1a7c27746c5865603fc29446c396da0a3c5e584fc8c9f193c0c646c18f7222d445646bf96de2bcc357c95b0183149c060856485db2dcc13482670d520bb2356c6590ede1ce234ecb650eda1acc27a469996e6256c592832c8d2f2dbc32e8b050a4d1a565b682a3056209ca0ebc36303ad08c63dc82308bff2dcc35485fe8d270314060873481bb144406e83da8d231db4352873685f32dd42a48b670f622c2429e41a983520be45b9468f8f5e2afc287411b82362e12346c65303191a2e17084ea8d1319540c6468396f2128e2518b768d032dcc3518b250bff2dcc4ad85fe8cff2dd4294853d12ae1ebc09641118a7a0444195467d8f5e166a103c207041609c2310c2e90af9017e18a857c80b7017c02d859e8c3307f410082708c2b128424f81268c2707645e481da8c1307f4100812a853b0a745bb46038c06298422d8b728c07299c5b746019e9a3d3c17a8f331e2a3c7a2ffcb7314b60cb22fdcb770bc2061427845f99f363eb2124cf8f1ed609222fbcf1b1e6917c678d8f2e8bdf3bcc78445ed9d923b72217cec91dc510a621784288b7f389471d45219c4a390223ecdf91c1d11ce6fc8e148447088c6f3415182a2370a216cdab1b85091e0a88dbc83eb36ac6de41b5836a18647ac41b5836a18547a341b5836a182479841b5836a180c78e41b5836a180478541b5836a11cc77a41b5833610b476f419b833606d40fa82471d1d066e0cd8eca836b11f40da85ff1ca511f623e85fb1c7911f612c85f91c4d096611585f71c2108ae11585f11bf508ae11185ef1bd1088e0f7822b1ba507be0a881ef1b7d0606098801304b206020a8c1d102a236b2043c131019e02341118086860711f418143018af20c020bac57902e9102e30985be87f7184c290415982b218820c4c1591a6e06242f68d4e83a305640e883fb1a710ff620583fc8c3b102c30e45eb8bd6187233ccfb91f9119d67db8fc88ce73ee47e346679f6e3f1a332cf951f4d198e7ca8fa48c933d8c12646479e7a3d4a322cf3b1ea5190e79e8f508c833cec7a8463f9e223ca231ecf131e4d18e67748efe8c6f3bac77f46359dd63c02319c2391da9065e72381968c6339240cb462f9c3a38c2316ce1b1c6118ae70e8e328c5337bc70246279be2381a0a3c1471bbd188e0a38ddc8c4334dc0e841598c42056468746219a16348a0e6d0190399091680b81cc844f406480e41c5a02e40720b1c1631b8d06be0b18dc4828f058c0a38dc882cb06bc6d741638c4205941228227038a058c6bb4621835e36ca30fc1af1b61073680d81cc828340340a043fd9ffa0ff230ecffb07f912167fc84848c373fdc242440b9faa102a2f5cfd30815109e7e785ea87f33f341fc424d9ee20932125cf6f049504f67b6813d084e3de209ec13d1f0918667a186159e5a182678c86039e0e180677884739db610b60cd8ec684733a5c11c42339d2a08ca107ce91041d10a674681f48337091c214842d1d16066c74e442d885a3aaa214c4291d71065e72d819683a739640e941c39caa070a217ce510369091e2ff8247085e393c2398e60885f10bc73745ff9c7217ee71185f99c1a17de6fb85f19bca17be6e7822b9b7607be0a88da883a335340c441518bda054411581ef1ade352c0e8415182a2366a2f6cd3507f7342c68f416b993e05aa127cc9d02d5073612781cd07f6409a0e6c1cd205d093e12785ed07f640922f6c1cd2059102e1838fe908163f7a183c3071fe517ae2188fe708163f72218c3071fe10fe61fc8fe508163f6a1fcc3071fdd093612684271ef9093609e8f888497092c2138f7a849704f47c342498492109c7bb4249827a3e0a11cc2390492066c7524249885a))) (q (q (ReplayFast.packedGroup 6 0x1b7c5b246fb8df62d924c0c90b16d125b61c6896c92d700544b54939813e24e20dec6db03791b863f386e0918b119c16a899f16c91f66537898e8f831f643e0471d854a0aac38e85369033029c40c457396ee2dc418b857309e11d7615282ab0e3a14d233ec67d16d10bbe1748b6f05de1d742b24181801a06022dec3ab0b7920ce1a28980893725e441943a9893e0ea219dc33b093623121ebc66f07ad23ee7dd8fbd079e23ea147c28f16d915d60688574936b18341d583a485ff06a45ae82fe9367227c21649a78882246c139499f94be1b74526499d87361e4a4ccc97d12f604a23b1cafb0ec5265e4ad8af30a4d07560ea8b68893b126c24e8126931f1aac4ad8b2513bd261e24c8b769307256c5b7498189361d824b8cf5f109925be031803692db04a40bd87bb10ca25924b5c6150ec125a6073812692cf2d9c32888c292cb1ea42a648338cde20ca36cc66f0db1241e591851c87832da41e085108f1b2da448387b107821e3238dc71b16e925861c683b092bf228442f494b9d8a3b324a4c937072e2e0a43cc87910f6251e18f82051b7125167a4894390923d6c09e4941956e3ef206dc84b01b524fe080812c927b3e5c7ce8fb50cf217ac0a087cf05ae186c4078426926324d45248a5f126124ee26c8c470b090e5e77683971ddd24e61c689530b2924de7778eed07262dc21cbc39716e124d64de893092673bbc23c898116dd24c61cf8b72807f25dc01f460d8c1a2d245b6492d96ce078c5ce81e08a332db426a8c270a3122ae4558c37115124a6488812912f6291a376c6ed1a1221c469846bb8dc61a7c43386ba924706b40d881268e371ec457a832a8e232da41d5871b0e22096c1e0cc4307810206040812a9243382423b8e131c51247621388d7906e1bfa40bc6ed11ad098640b8b7284af098412b8b82922f2da445a8158922326fc4e081288d77270435d84ee87530ea4237c2e906621d821a0c1c9001a0d04021890c864338bc2378e091c250a3e14d8bb3051d073e5b881cf17ca0c82167c2cf16c92436093836d006d24063ec8651031923ee2898b8291ef297c52443d78fb20f5a414ce1f10523882478cb67054a0772475cf4d1f863d7c7d9884d11d320dc7d048e797be0fa22f4c51516ed10165ba85e90a1d0b362028be5080506a60d482cd16dd0e465b983ed174a0f9a03cc079072204aa471c45d000604aa46fc003083e04aa46ec04d03b5236e0c184f091b3287c09648d794ca292246ac2170436056a469caf30f0923464b88594919f17a45ba48cb8aca030446548cd96de256c57985650d7e232e089812c84c72de411282628f2f0e6c06a84670f2d13a66e58dcd042a0874095436f8eda0dba034c1db00d2077226dcb6509b6307c27448c994ca292a463c7bd039523161ce83150c41020e041812a91872d9c3d88af50a69230636f8736917b2dd44a88050917704dc096476996e61da42c046f9849e3ed433c880f0df11d5e12787d10e423bf47878ef70ead1c0612787d10e421c02458c24f0df122863e8864884931c843e8824887f3093c1fc413d8fa204f244fc47f0c3d226e3848428912b1c2410748938e1208ca448c7090c65223e23f81ae911b11fc0b2488b82d611fc0a8488188fe058a43fc47f04b305ac12c487d82d611fc123487b88fe088e0b5822290f311fc0f7c16b03dd21de23f81d182d60742438c47f029305ac0a4486f88fe08ae0b5822b1c2921a6311862890c3188c31345eb849e17aa1fec24f07f91876127861c884f093c21346658e42199242fc7210cc521363e8824a849b1f447b2824c90931c847c848378e423e4a41ac1850ac5207618a83fe837b23d440e41b9837206f4093446b88d62db236cc6d90fea0632419c6d90fea1a32415c1c70392049a40ccb65015e19b41b843e396ce0f8c32b884b103120a646788cb0259209e16a8a7f16e20c5c1ff4823916e05da40ec91f0fe223b240ccc3306f9205e52f877c867f17745bb433986720cfc093481596da06b421e475196e63c5c17a875090270ae414d480f9f8a3eac7d748099f7611747de480782d611fc402c1ef09260c7a326c6690c9a0632400ced916e23bec77e87ff88f23b847618ecc8ffb3bdc77c84791d8617b23fdc1410c361fe616b87ce8fdf229c62188a48fcf21a45b447e38a2e2dda3efc46707360ffa3ebc2d506e91f565798ae68f97254c195462388fe051e31187d51b721f4c3e581468fab06bc0a347d3840a3692390cf8b0d063e3223fcd6b16ea17a46b6424f88fe2dc20b5c72102d6197c127472196ce1c840b58661049d1c865b7824f00a605aa384c7090e422dba3e8cf6908b63d9a3e7d01f03991f2e0b281628f8f1bc435b84ee8f8b06cc3e1c5670a711f0637a866f0d111efe1b1828c8f6f124c6d347b596ee0c5c3d3c56709e11e36155871d0a2115d60d8878c8ad32dcc3548057944a0f0a01cc057007200da0ddc1bb16ed117655f8abd0259114e2ba856915c10706229845d170506fe0df81c115bd112630184490b711e865b286f10d6e13b218ccb71062e0c623cfc2e10d7a100a3cec12902f61e623cdc2d514fe1022347c68f16e91e6637a866f031904565ba8b6f12ae159408a850e83ab04a43d4817b16d204a41c681d48f2f112421f479596ea1ebc4a8832a8f270c5c23384088f231bc437a81288dd7) (ReplayFast.packedGroup 6 0x13c0268526976b1b8c47b47c790ce1f1a557caaf141523ae79186671e6e23aa5d9c31f1bfd2ec618f847c975f3bb4777866513522e125d6cf3f1e821d1c3b34485890a2c225d5cecf1dc11d9e5128766975311f41d04ba79e662e9677b8ba1960e3c7a5cfc7fd160d03665b2876d01b213b2539c95b14e52e766e58dcd09d22e6e09a8b4a972b3cac70b872f1c8628844248e131c5218dc7728e3f1df6223c57f8ecd0c7e3b843ab48eb91d622c2015c91900551fee4748ff50ff52e4e7958f2517152e467998944971f38fc4474b8d863e37fc7094083881201640414b8b9e6e191c300895f171325c433388e90ff73ecc7e184270ff515162a28b6e8afb0c442be4b8780b2094a5c0c74d160d15162a28b9d06b52dfe33388e916fb1bf44584b7b8cb2120a5b5cfbb0b223ef25b1c7b10a792cc67908f330d1a2cc47a44b2b9656049a5afc3af089a035421f446b923e11ac62284d896bb2dd45adc95b15e62c941954b5988f23b0a5abc5ed0bdd2416482851c8ce3219443381288a632d9c3ed8af50ce114be5b48b250a571ec41e0452396e214c4296852b0a5e148c3e18b7695d32ba44b64b4f9b722d3a3a6ced916e22dbc76284790e992d563f687bb12c92d4e5bc85d500be2d4621c859e969f21f45a746998d561a625a7c31f0f6e21e23feced916e23b3c77087fc969b1a7409648df9e7e3d043a388df06510b1e35082c680af1a9c02b4b4b90aa21740964b4986de20643368b47984213b259ec99914fe294a59dcb390e7202e405f883e967302ec061883e966f2db415082b105352cd643382c69667254c1304b3185ea3c52595c25d07dd186e30d8b08964f28446298b1f94be26c458bc6dd162b29fc5274a11936229fc4cf4a0b93aa218450846f990c211fc37c8a0a90f32a745448878836b27545448a9d036924f6430893c8eaf27544308756900f2a7454488068e03218438048b190c222c22f7c9d50bdd18fe4ea863e9627275416f488b9512222a43fca89153a21fa43eca8910f921ee5448a9d10f521c65448870863f2a7418f486f953a2a244374869953a21a2311ca9d0c462c466f78e06961721840a04b0990c20b5a583c9d51e192c0e54e8dec96032a746f54aff93aa3c3a34cca6f0d312ba633789c68daf22d436b4ad994be043a561cb430dd223b23fdc8610c3a1fea2c8c5e9026a1172077c0ef01ea0caa202c8cf0b22316c2024ab18e56149a46ecaf316de1d3c57a88dd16cd19a6334864e955f14844474aad8e9e2b7a555c35515532fac1a94aa785aa29fc200447188e20de2552c65b025901b6036806b03c505e64ad897682d305e40b4856290c32ddc80385e320110c8654e8ded10c1082670c8320840f081c104815a81ff040c07f4a9f96e626c452f857a953b37843f38de2952f23a47d94a919c2e28847168e428cbf297c4ef43a18b7e226a029c65f00a62d9a043c0a10742021a203c407175e1022375ca810dd52a3e09489110b2921de43b8a8989862d92173c5d905cd2a1e52d8a8582be16e2541c8491dc929de5b98a6f0d560f0a468c9bf11a125ce4b98979025129d605083fe94e72dd4579852887930f242044a7190d621b40944a6d96e60f0c62b858090ef21dc4388a6b8b9a34ca4bbcb7314b60c723e0c9770f81299e4b48467073529365728c5315c5236e5bb8615062e236a2e7c6150b9d1d9e20f8a1f0ecd29064478a319c5238fa513c3ff17e210023a8c7511285288e35589de911f220444741b5910206d244dc8811135288644081d28c6322043184a199102065a4f0cb73025609c417883ea9177026c2014767917604aa3a7c76713c22dba1f6c3ed07d20bc43a74a1596ee0c5c234806709e1284e2d9814281030b543cd805901010156019805507fd0166204805907fd0e6e223839b087d28467668ee7141e18d4787863d1e46190479b895f1e9a199c4b888d71161283e7738800941b1b6c47a88ec92cb2a344b2472f9c5a0c8423b872e8bd317a43f1812a94173e5c7ce48e38fc6238a49fc707127e14da2a5c54b0ece2dba4feceed1dde055c3aa48e38bd2238a3d3cb770f4e159c4f6c0670aa11e9e3d38b7693d73bb41b18eee93cf1eac45a88470abd27963dd854c84072ddc2b8820293c7094c5b749e18ab62dd457a8b6693bb0a945b38b250f19220672689811c951c26384888113b3275c6e04881910237624ebcdcb1b9a2f446dc49d59e0a3c0c1d1c3a3137a2dca28cc92516c900ae3f88518805300ac01481e284f3314c526420396ee175c13c41ff840607fc5c149d395ce30ec56e49cf9b4e26cc4e5cb671baa375c10289c99b7207d2182cb6d060a0a4247bc15f11ed271e0bd883a8d1b3d247a584751e5617c2338cb67108e1eb429b462f8ce22d920c6c18d0d1a18ba4e2c36f09d926b65b789510d2d083624d8b648413082410682708c5f014c5b744a396ee175425181ba8c572bd4382411d8c5e18ac70f8e211c2e2f64704411b823a046a44acb651a62130c43846659dda3bbc23c89ad16dd09361268664911f070c44a4837911e3762384c8811bb5199641b866488ff20dc7d1413d827a3d147ae41b584921c240b5847f0369224e4498709047308e476b49c391263b4a424c8931da104f609e8848936f3d84426496981ca25a242bc2f516e60ca442d885708d9263e2ed8b768dbf)) (q (ReplayFast.packedGroup 6 0x1ebc2af4c4b87721d821f6cb7308b20fb246dc013001e236a2e7c22d0026173a5dac09317690d06008800f0681224e3188892988f286444948918c622242585ca191121089e5858226838b2c2c0e24c4395fe18fa620caff1e4930f657f8f22906f20dc58147098e122c0a61dce45144130ce6eb8b009863178c5bb4a678666299a617ca7f01011e764cc879c97ab2f545b64c0d981a2db2616c46b16d90b9e1738b789273026449c496b802225aa447c88f16d91a8e4dd86a296ab21945aa4b358d3e2cd2497c69916e51bae49786ea880b10145ba4173919e05ca615c3cb0a89139648c84e49773390c71f8a2117712abe424847d155d24f67a68f3312792e264af8f4d17112d265b280af169123ae57f88ea98531aac59289530cbd30364318c0c984f2dd4579895b0655308652d8ba194fe09e25c9c6e30dce04a25a3cb6506de2d1c1b84b7d8cce2df2483ca6f15ee241a5c3c31f08e5241e484890694a3296c4ba8a50967b297c36e8b3c96bf0cc42be427984f2293a0c4c189136d273e4e78b0095d33be4583488f8db6246c5ea4515911e2da428a88b190c623d448c8ac2911f1fc428a47018c162d7a37cc4771c5114563808b7886433e5c33e8b6908ee369c4468709160637cc7008e091c2e38b47218a211d8a21245b78321023a28644498fab16ce2dc476c857108f23b946dc86371df637045898aff11623c8c7dd8fbd1e6e2af428a85170c8e2e7446f895f1baa3d3458089711bfa1be449089431c7e3d244478f330e9a2e824e2c317170d22c66f98b6916ea3e5c33e87579dca3bec57f8f231e6e191c3ab895f1dc2199c76688b1111e3f0c71f8fb3124223a46fe897116023d346ea88571b991c065bb8701138a2dc256cc4090f3e0b5415a49c5875e17545b48793138a2da45fc8b74938b15c45b6898f16ca2dbc610860b16be1aac59a892506660ebc2ea879308ce0c5c24f84a116ea299c52f8ae90dba2c945c9833d15b21ee40bd8a25138930865ba8c1f8c160ccc1d7831708ce17545c98bc9025e2d4a607c66d09d92fe634c8bf90fb1271659d812c8e032d945ba8b7116ee17543808b6914be0c5c2b88c1f18a61b7452782d5172629d45b6898f138a18540978bc8938b303c5b48b2514be1aac08786dd124a2ba45e488a30f7219bc4e24c1f96e22ddc2ea8b6914be0c5c46285b912fa2e4c5e44c0f873e16941ea840698130b84413470196ea1c0446ecb6912ea2ddc5b8889b862e296c2ea86990fb22d941cf8bf90dba1e6c527470196e22dbc5bb8b6d16d22d9c380889b035a06c45e6822f183204c452f8b650b72303a44dcb6516ea2da45b68b770ae21c0444d8b6716de302460782a5062e17544c788dc983318342f348dd924a2da45928b67009a1aac52f86dd149e0b545c9896d02f619bc36c883f138e1cac46383c100da233c46e892d15c6087454c8083073e0982607cc1716e930263518b649137347443b8b691c6e37cc4e78b011bfa248471f888f08ee38246048ff51b4e223438483211606380408e8e371432385c7168e431442224c762884916de11e431b8ecd141e2bfc31f8f551e563f2c3a68b071e4a3cdc323860112e2093437c894316622fb444d85bf08fa2fda604ca5f0c1a2fa43868b7497d316e45b24b9394be1aac592895304c2277c1cf8c088e1b1aac60b8c0e8e03369c446870906422c0c6f98e01023a38dc50c8b6908ee382470b8e2d1c8628844498ec510922dbc23c863716ee3d547d58b6d1e562d9c4c78fcb0d06135c24f8fbb16ea3e5c5c9804d0e021fdc4918a4d02621d3c60b835f064e3b6422c860d1fea3b9478a8b130eae3b847668be88e032ddc24f8b6d09422da46f98fab17260db45b38f9709ae3eec795870116d237cc5bb8fab17262db45b3898f0c1a0a945b48b75164a1a0c3558c0f182e2b9c38688cf11b91c0621e87009727369c446870906422c0c700811d1c6e286423b8e091c2e38b47218a211126347443b89cf160237f44908e3f111e38dc23b8e171c5a390c5108ec510922dbc23c86371d9a283c57f863f1f2e135c7dd8f551f9630647cb84d71f763d547e5860d1fea2e4c5c04c199fea3b645ca4c1792fa25ec4b64c0f966a2d925dac09d17691c365b486ab14be0f043868a4895d324943518b2504c2254c57445878c5e15d2272c4e50b0d303647a8bd509cb31042724c0b826e27f2604cbf90811301e0f188cf06552ff65b6828f04e6034421c4bfb85c222ba5fbcd1d1b4e2d9c5b28d310b9a21e25f8c47f1f652d7e233833316bd2fbe385859a97db3b145b78b711db211e45ab47019eaa3b1471b84771b4e22343848b031c022de45b682251c12385c7168e43144221245eb8ff50642047450c889116de3f2c5b88ed908f23b9431b8efb15fe18fc3808b070e9a2fa64478e3f124237f458089cf11292f965b6836d08792f8e5b680d508791f5634187d497bf296c4ba8a488fab1f545ba4bdd9e9a3c7c4b88f33049a251437c4bdb9c8628825eccfbb0bd23ef25eac86311ea161a40ec5d5024e097440e4bd39baa2c021afc35f06a92b765708c5b15b92f4619c805e979b09ec5e24bcb91be251249ec9711e9223a44a1893c94eb0ed453a4bc992da1a8e35187c6978b09744b5812697873bdc5834bbf809a23c21afc35f06a52ef60fa831e977321244478a0a976f) (ReplayFast.packedGroup 6 0x32fe5b889c5062e0dfa2c2c58516da32fa2c2c97b12fa290c37d87e50b0a32fe5bc80e701ca18545bb4b4f969e2ef21a1c6fb0686290c5b6897d12f61f942c2c58516d12e8e3c3812c92772db447c893a850b2dc41428ba306fd0d0e1a18b68997b0ba43b0434396e20394073869f0d560d0c5bb861516f10d0e4bd897d16e610dc094813312d225d45b782e906851c1e38380dc805f00bc0f143e583520f92461cb671206230a65dcc130a352dee096836316f530366068b6c87d3104c1f44cb9811a0faa0fdc1270372018c0fd4cb79e72191c4af86670bd6073430d84271f863ecc474897105ea3d3265ac64b0f3932ce57983b099632f4c24989ce977b36e45b38da509262ef24f6c9ed09e121be532878287cf0f9c5b7461990de2e3a185c40f06161e6a1f6cb85157611a207fc61907d9037606e80ff02592fae5f5837693472dbc4ad829396de2bcc14949a196f2175430a85a4894b268c4d0819487df12941f74caf96da0db4361822f17412a164cc8a8485832db415282c0987f049c13d88e693a71a0c4e98c3f12df329c5ba48e7837225ba1f3cb7311ce0f9a62dcdfd1c321cba464c97511912e865b682a518b514ae5b489030a550f2636e8ba0877b0ef41e44cad88ce32ae18b805894e729cc5ba486f90ee227c6e08bd31bfe21bc37cc6f916d132a632e8b051021329e57a8ade93bf29bc4ef4c0796ce08040238c06984f1a0c613468196e626ec3404ca589d2124c5b34ca384e20e42650c5490f89268e38589a303291d565b78b0513050e661cc8754993f1a2c2e94c9d96261902369c2b10da50d9e1b38c72927f2dd45b4852f0f622c9435483c7022224fa29dc84b0a751abe3578b6e993724fc29e45df8bbe11c264cc51318bf14345c14c5792862e9c7a44b899d9a283c7738c3d0c6a3cdc621864717112ee64488bb8985f00fc4654a1596ee175450a494192823eea479cc5f0bdd236e32681288ad72ddc2ea87b486cf2dbc62b89bb02be00fc22841a185aa15ac5bb8367034117462e884708b0b23cc538858486cf2ddc031805d0baa0c5c46d8a1506ce09746174c979366124c5e94c9596ee175446d41cf80ba0e240e74c9388ce10fa122cdf31bfa09145b44c9191ea1ba42c24c8f9c5230ea558ca6f15612f465e88126981b1b6c6064c8d9d9e31da077c0ef19172ddc2b88b7098ab315453b4c899df6310a643c3a1190b11dc5b44c7f8e9e0caa5dfcbbf16cd260e4c1852681df03bc5bb4343868615f263cc66f02bd0f4e60b8adc81df03bc1e9875790c62da21e9cb69124e03ba190c9fd026a27aa077cb7918f203bc19080cb0c1a2dc42b385db16ea0c9e4dc817b064d03be19087e718f22de44de8fab16e2159c1e984791db23fd40658e370bb6369c4468db91b821c244d889b902f617541d2859f01de2dd47cb8c851eaa159c0bd85db0d062934578874f09ae3eec7628f2b1f9638243118b691be611dc4328c1712da38043168c7f15ba385c5858f15168238b431c8bdb16262d9442489250cde03dc3ab43d396de31e41908b79137a032c3f38b6d0bb626e42ea8c0302f625d4077860d15ba2dd2077c7e7074a167c5ba83ab0d06256c57980ef07a5300e60186070b3d0c8663c852306422dd42ed8c848e1f1c3c0ea4c85947226e44dd8a3d02f62b72190c32116e9320e1b289c486432de463c89b9137605ec29185db06423206306832795ba305c5b4432196d22dc45bc8c79136217547fa89b916da0c9c5b789bb02f63cac7aa85231f9626f471b85db164a2d544b68c17025e2b7459f8b410faa1a0c24f8ae308721d3c1d28c7f1e2a0c8249ecf97187a3cdc322895f127931fe5b783dd06be2d94029879c8fab17542cf8b53045e08b413d432798f2176c5bc852316da0c9c5b88b6916ea2d5463f8975147a1f5263fc60b17ba31f663d8439025e057a193cc7916f226f45b685db137226ec2ea8c7d0c1a181c0bd8975050e0c9c2488aed15ee16941d5810b96ca2da4355897513761b7424d814b021629e45408bee98fb2de463c85d5137626e44de8b6d0bb6148c0bd8b7515e62cb452686830b3d2cb6116822f03aa256c579812f07e62f345b84a7d9bfa24821e9c97307a5249e48c87f11585051653e8b2d124e051263dc343189531e628a8b7487fb38241fe4c779dc22e92113c6b1115d073611381cc958723d45614c75842204aa639c72911960c72638c7e70cf92d260538b48936f3d244db45158a461452605c9c31dc92cae60589ea8d831ee445a86c086d70dac59549df8d4e28244ef4c6f8f520caa122c4730df107160e28244972b2dc476c8479172931b62ec8a748d8322bc61186c090a724845c7485190a2214c5c24c6b980a1422634c87103e9319e77d8c3c97bb0ebc2fc4aa195420f02409cb6d034e204a242cee51df6310c320848497531b5c2cd451596d22d9428a8a05924a28122fcc5d50b3d12167708c3d17863cdc5ee43fd96d237cc23b8ba887f33e7c7d78fc5084e0ff411381cd090a0fe47e08f970bf131967618c60971731045c54c639e723d3210ccdcb04323732630c42f15d32ba462fced90bd93176431802a98b7248c1394c4f9f76238c7de4c4d9b962d2c6e6493d9e3e24f2502cb550d462cf45a08b3f0d7a1b7453f82b5103213d43378771179230a4502846504ce1b5c42987b9156a)))) (q (q (ReplayFast.packedGroup 6 0x75e61387a902bd03265ba8b6916aa2dbc5798f9716da1bb444f8b79126a29944ba8ec3199e188c6f98e01023a1b7c7d58b771fea38dc5b28d310baa173424d89251222057c7958f1705ea0324013802501a23474349888b1962316c469880903ae26b45fb824517723f2c24c8a0b05b9075e5ba8b6f03ae04b412289570d2e2fda0ebcb6f16ea2bcc7cb8ec3101204b45dc8b7112ae3f2c18b877906c60b22064cb6908ee2dd45b686ed1d862dbc5bc8ccf1be6380436f8b771c6e2a4424f80c919ce1efa064cb6916aa2d9424d815f1e2e24444928b7916ee175449a8a6512ea333c3118df31c02047471b8b0b1fea2db400a8001002e127c18a8a9912da179c66480cb018e032433e852b139e2dc476c8a7d1dca2e3c31a8ecd03ae1dec3b688b70f3610542c141d796ee0c5400b801505ea3cac49289eb090a3f2c2b384bf10660f3417781d715b12a465ba8b6f16ca126c4928af316f224d453289750dbe331c21c83ab0c420b7434184a10c2a05741b6813114661a4c4b6877b0f2a0fa2505ccc918e126b63d787db1206211c65448d396ca1dec3b686a5116e1ac45b882d50b060c5c20a84088f7f21247048a908877385c716443380522dbc5b486df16ee2de45b68bbb01ce03941d3820d0c2a14645ba85d50d9225d45328a35087610cc16d8cc9019603243bd84eb087219f4317805f0f7e0bba014cb6f16d22ddc5bc8b6d00522eec07380e5041a18545b28b3519e500a636f8b6f14ca25d452782d516f2205c3068f5516da1bb444f8ccf0c4637cc700811d1c6e3b0c5858b691f562ddc7fa8b7100521a0c24c84a1093e30147e5836d16ea3e5c5b28d311a3a173453f888b1e56015465882f5073e0c5c4c784d70ae2316c3cd830b00b20f647dd8db917b62fe46528da70c322124505402996e21b7c5b78a6512ea293c16a8b79102e18347aa8b6916ee2db46738e0908ee33b41d58bf300522dbc4ba8a65162e2d92014cf2b0baa0bd43108317144e10243f3822d006a0b841ea86c71e2e00a47e58567097e33c2014cb6d04d60a0c5bc822d16de2dd45798f97199e37cc7008e171c5a29944ba86ed0c46047471b8ec316163eac5bb8ff516ca126c0ea838d000225444d6843906da030419589cf17ee009c46788d300522daa364cb790baa25b436482da99e72de464b843916ea00044b64cf199a21e9c677c02d010533b65b68b7719d72de42ea839f0b492ad655a8ab91709329e1c68ca68ed71c5c3b54ce98dbe205c62c88c899c725d4669405596e20c5c2ea805519c52ea64ba8cb297131aec5aa892895332de41cf89a093cf1ee44f34a939f763ef44718a9301c2166a4e4c89f18b638b46588e171b8238242568db8822b2da47cb8b751d862dbc54c856513921b5c2528115110614724e4cdf316d23eac0ac859b1b4e273c5498dfd18b63ef45ed884917122e3c1228921063e12b44e44a9996d2255c54c8ba899cf2de41128c34869f3b141a78ec286f72d94492837a99cb29fc49286bd06de19b43b54ce3894218540398375804a0dd263acfcb09090b1e049815f058d235620788d518e93386230840d080d03ae0758d1c91772dcc13888bb13c1337e0a58a5f12fa057c13c4b6396ea0b9c5b483ab16c533764bf833515b9336e16e8b7891a737cc12288d28c432de42ea82da85d30c4431041a381ca039c4b482e903453366025820103b9335e62e8b6899ab255c3bc403180622d9a61acb790bae0b6a505cf1714152ab61b78abe8a4b1a0c2928aac85e30e0c1784aeb961a2bac5264a7b96ca1dcc53d84f48a5314a461a853e99a7292c62c8a48955f1ec4408407380e6009c09348d398762aba40bc975102d00c632e8534805f194c4cb402980520a34018802e8a9312642a443e991a62dd2047cb73011e0fa2478c12b0c12011c47840ff81fe07721fcc67907f11b3e36789e485e30bc41ad4b8996e63c5c17a8b88878b1e4401f8a4a819b0f1406683c299a32ddc2b3849908d10b762ea82dc8b0b22bc2c288a68eab19543aa476596ce19743b24aa596ce2a943a04ccf8e12333644f889480870344021887a8ba317f42e84a7d844a2da46f98a7c8e832d9c3ed80db0e81326e5b38b750f622bd46618443193529464d88a509997110448c82908a93152419a87c299930eac2d04cc796f210e45a742658f7a22ba0d5c54904ca06aa662c4bf08c5330e5ba87b115ea044238ecaf50e3933065b68923087932ee4a182f51e9131ae35e8788969f2de463583a4914b1ef40c388a48ef32dbc65d85648bf72ddc18b85fa835706ac3bc487990ee2d3a403c80710f22d9a65ecb67008a01a255fcb650dba29fc16747ad8f5a2afc5594bd1930223d418d4837906e372c384888d179f369c6d28bcf1b992dee1b38b72927f2dec5b748e7927e2d9a0d1c1a317a121ee00888e68c3321ec30c4ab195622dba648cc9116d9073e0e78b70992f2f745bc4c5d90c6249a41acc5d16d905e60bc8b7284531284114883485b72de416d859e98630ed411780cf01110fbe1d983ee8b9f003c2e7493b992e273a3f2c01d003232921ecc7db07b11f1e0ae8b74805b0dfc01683748c27184c5b345858fce30c42cf434394861bec1a18b6d0fca24ea1a1ca39068616145b28b7112ea2dbc21b897f16d21f1c481899902661e944b48b77078232f45ba8b2516e5) (q (ReplayFast.packedGroup 6 0x9dc13582831f2e1bb444f80c90dbe10e4657812f004e009468e8b651a621734492888b11a632c453e8b8f1386041c5b28b6916ee3fd45bc869f058e14ac78b8bf716e23b641fe84790a9218e47678c74820f305c387838d020e15245b841079be637f40978f5516d211dc7048e171c5a2f6c4498fab16ee3fd45bc8fcb077a0b541468b710712271400f8a1517b2263c5ca83d9069e32f201acb7516da1bb444f80c900522de466786231be6380408e8b690dbe2ddc7fa8e37169e1f9c112822d006a09dc704847716aa385c7168bdb112633ac3418499093e18547e58969195e04bc7aa8d1d16ca34c42e6888b196229f45c789c3046e3cac17a81070d3e0b1c78b8b711db211e431c84851d9a3b3c76283fd14ca1ddc5fb410796da2de436f8b6916ea03245bb8b4f005233ac341849f045a00d430a812f046e0bd41128c0516ca24944698f2b0dda227c6988277195e34742e6888b196229f46f98dfd12d23d5424c8fcb00e6333c3118e01023a11dc7048e171c5a38dc5ed889304d60a0c3f38f971f563fd460b870f020e00945bc8b7709323f2c60286831f563fd416a828d00aa2dc44c784d719060f647dd8cbd069e2e52083c819077a202433e8b251e2e2ee47628a6512a2293c08382ee877b3cac6f98dfd16ca24947aa8fcb16d211dc7048e171c5a2f6c4498819101204b44a682ef020e09e45ca8a651d890bbe5ed8b8f13863f2c4498b6916aa2dc42ca847902be18dc78b8b130c82257c5be88e912e23d3479b8c3d1df60a2e76c8ee4846f2d944928b550d7629fc3708b49182e1c3c34e812d01e7258c4a68a8e81db2cfc5348cd281932db45bc860b0dda227c7aa86071f9618340148ccf0c4637cc700811d0dbe3eac5bb8ff51c6e2dd47cb80c9102e3b1458580ed1e56175417a839f01e62dc476c83a908f20c5c31c8b651a620db42e68d1d111632c462d8bdb10923b9477d8c43046e37cc376889f1a6234745b285cd111632c46fe8b710c1a181c5b48921048a2fdc43c84ad13a62cd460b4237971e2e0449e8b8b1e2e3eec7de8a5f133e23143f18a490f3627144bf83d1185503ce5bc81330c1a2db430580c916d21b7c5b2823716da00a45ba8b7901da0e7c5b28b7716e20c5c0078013153216bc5eb828b094205a42ea860d0c16032440b86070bfa17d45b486df05aa2a0453c882706161e6c4e28059077a04ac20683cd009615141a9897f0e9e153c52483b1170629a4545813b05de2ddc25080130baa2dd44c78b0d09f617ec1f680f285df33740bd8b34846f291c4cc8b3481e702a428f83fb015503b60768a7f16c903b65bc8b6d0c1603243068b7516d21b7c523897d1711032601480c901da2db45bc860b137e27044d88f1718b2333c3118df31c02047471b8ec516161bb47aa86071f96183436f8fab16ee3fd45b280f3139e316c5ed884905de3b1471b8df316f2333c7008b6d0c161bb407989cf18b62f6c4248b6513623c5c4e08c590c4604745858f9716ea3d543038fcb0c1a1b7c7d58b771fea26645b88ed902660ea423c8ee506da18e477d8bf7162630f41228b8f170208da177ccd316e23b641d484791dca18e477d8b1305de2e045c7824517ee0db439681330f390bbe61e8b651f2e2dd411bcf1f196e3eec7de8749157a0dbc4fb82ce81e72d945b68b7913822dd4303860d16d22bd417740ed96da2de45ba860d0c0e00a45b48b7716e20ea45b280ed15ea03cc5b487b115ea240c3ed860d0c0e1a0c25089d315d62b941b68c1714522c3c06580c71182144411b859681e733ac1d5852b0d3e0bba076cb770dbe2da45b68b790c1624d42ea802916ea2d9449288d3199e188c6f98e01023a38dc0648ec516163b645b884790c720ea45aa82f51e563e5c3768f550c0e3f2c3068fab1fea273c62d8bdb10923b9477d8c4301da12841b68bf7048a2e3c5c0893d17163c5c40489b9137632d40af40ed96f2333c3118df31c02047471b80c91d8a2c2c76c802916e211e431c8b6d0c161bb44e78c5b17b621247728efb18862dd449a8b6516ee0ea417a85d51eaa181c7e58bd70c1a0a2c5b486df1fea33ac07689bb182e0452076cdf3139e37f46d38b7716e20c5c7958b691c6e2db478b893d17022e3c122892117ee12b407980ed06da36e40b481f511761f9418f42ef982e0f5c4b042378ee62c84385411587aa2dc40a583170f3503ae1d58b7507ba057c4e683e106aa1ea45468c7e81932da423b8b7916da2ddc305860d19d2181c4ba8b7502ba33ac2d783ab05ea17546598a8d0dbe232416a8f2b126a1bb47aa8fcb0bfa17d413e826f0052333c3118df31c0204747fa8e3716ca34c42e6849b104e2a1c1c68b711db23c5c063846f062e0c2c4e484790a561e6c02c8bdb1b4e273c2068ca5112618e458980c9048a2e3c4e18ee51df624f45cf83fd0742090411b84ad09e236e423d887f11aa03ac16c40c99b4e2ddc18f8bf703ea0db46dc8183094500a65bc8b6d16de00a421989750192181c3068bd70f8e2dbc6748b7716f2175436f88c91f961bb449a8975199e38dc7fa827f07562dd46598b75151a2dbc5798b770baa0b54795893512ea3d543118df31c0204747618b0b16ca126c5408a87071a2dc406580c7062e0c2c02c8ca516ca2dbc5328925022a19b43b787a08593249435e87ee819310cc7aa80290191) (ReplayFast.packedGroup 6 0x20dc7004717906e380a311c8370c451c263848e008e231c24701470f8e12188a376c80708e51bae403847c8d9f201c6ff46c990ee26ca35cc877113d1ace43889b28b8702c42e140f381e604a234bc1a711e113c643584f08a3f19c428f4395872a2dda177c2ef16d90b7616e8b6c81d703ac5b64043866e010a191c32316dd115e22082e109d90a9e22b82a68c331ec45ad45df92e625822e1c0db0f5620422cac11d0b29165e5ed8c468b2b0f74623458990e2227a21dce0908ee10ea1ceccd7112a227c38486231c6e2c2c08e8df31c010ba61ce82e88ad72db448d8c0c820721fc64340f981f2040c457454996e60e7c65143958baa0e5229bcb5116f104066e58dcd0fca21745b540fb81f604041e345318d8a31ca294c93516f1147e09487a50d9d13c63f58a0c89af2d9453f837a893b049c0228c3e890b1ef4237c9870ad510ce5bb849d0f69100e76c8b71051618e45ac884887fb0db409384bf008221ea0cfcb7108ce067a1fdc99716dd0fb63fa897d0f310f8e6dc849304b50f7662d8bda86472bcc4a8832287b3040407c8840877b21e423e437199b22d9a1a7c01700222de424f85e6854f0a9c2fa855914250d0e3518a5f15090a2e31a828a867f34c443889cf04ee0b1e5b2891f058d0c0e43b81f485df2d0c64842dd8dd22f52163c7f10fce2b0c5b442bf99d62dca141cb7302be24ba13bcb6d1c6e29f45c7407780ee01ec204425b9b822f4a122c52916e908de3418adf130d075e5b9815b0721068e2518ade820f26f41d785b881d7089440940e58812100c16a868a81930abc15e8b8280e70c0c2e1405596e626c418e403396de19743b1402996ee15c464a40259f562ddc5bc8ccf0c463fd471b8b6d0dbe2da46f98e01023a00945b38da509261f6c48186ed1276316c5ed889300663cac5ba8f9707c61d944618af50f622dbc7628537005221247aa807301921a0c24c84a1093e3f2c4e9833f15ca0db45b88ed91266015440f881b10422d946988d1d1dca18e416a8db90b9a186477d8c4301a62e044048b8a81932db45bb8b69004a2d9c4818b750f621f6c57a853712ce33ac1d580c9071a1a7c29540c996ee33ac1d58b6916ea1ec457a811101b61a94295407396d200945b38b6d16ee2dd43d889030fb6259c1f18b790baa18340398b6d16ee2da40128c5316f218340198b6712062dd43b28b6f00523d5471b8df3199e38046d286ed1276316c5ed8ec510921ec43ed8af50a6e0f8c29882f51e56188c08e889309261b7c7fa86830932128424f83d906da263c40f881b10422dc476c8b651a62347402a8db908f2173416a86190c720dc413b8cc3164a3c5a039cceb05b60eac3f3825b07b61a7c36b838d198500ce5b68b7716d200945b389030fb61b7c5bc85d5073e2dc45ba80330a621d944b38af50f6218346298b6f0a6e0ea4039868309320f6440f881b046e2d1c4da8cc280e71b7c5bc82db0d760e3411b403396da2ddc0128b6916ce00cc48187db0dbe2dd4461896700e600945b48b6712062dd43ed896716da2ddc01986df18b22e22039c07316ce240c5ba87b10fb62bd429b88c3013a028c5468b65079229645348717157e1acc5008c9b0dd62c6c15f407396ca29fc1e489290e2e1ae455f4035982e2582019cb791776039c07283430c2a2d941eb86bb0d922dd2014cb7901ca039c30a8bbb0c4208b40d1402596f20e7c5b686ed113e03240148b690dbe2ddc5bc80350b5e16cc0128033004a03245bc8b7700e6127c310407396d22dd435d8b55020e09aa019c6210942127c4b4836d16ca34c468e85cd111632c41228f1714be2dc41ea84a10baa0eac5ba8317059a1e6c01982790c2a01cc097802103ae03aa122cb79199e188c6f98e01023a316c71b8bdb11262d942e68f5516ee0b747e582f51e563fd45b88479058e2d945ba8b69014a02bc4378ec505de09145fb87db12062bd43d8828285df2f6c44988490c6e3cac5c782ee858f0b1c5bb83171be637f468e8d310c421a0c5bc85d516ea2da45b68921048a33845fb887915ea069c0c3857105722cdc5b184f30bbe317a163cb8f138618dc1a78ec51fea2da479582f516f22ddc16e86210d062d9423c82771b4e2dd41638b650b9a34746988fcb17ee21e43ed890315ea1ec45268ed910421214654894a858f17346988fcb14ca3b647cb8b130c82257c68e8b751be62da47d58e371dca121477d8ecf187a0ff479b8f4d12e223a45be8fbb1f7a2dac4048abd0fca1a444148981058e0e821a7cbdb11262e3c4e1863705df3b3476c8484858f204c6dc887e84ef3e5c589864112be3f2c7d58ed91dca12144008ecd04ee3b1453287768507036c32b881084ef3e5c5ba86a50d56202478b88ea84d702645b289250f3a29fc635410796d22dd435d8c1716aa009401a8b6d01922ddc488826b0f5e041a135cb7516d22d5435d8c1712da0e34079826b16ea2da45aa86bb182e25b41c680f30dbe33945b2426b825a1ad45568b64820f1b7c5bc8b650baa29fc35e82db157e12843888969149d00965ba802916d21b7c5bb8b7916da009435d810708721c3c0978a8b046d00965bc802916ee0094083c3a916e100965b6802916f200d42c78b77045a068c7aa82f51e56333c3118df31c0204745b4822508ee382470b8e2d1c6e2f6c4498b750fce0eac33e8b550b12))) (q (q (ReplayFast.packedGroup 6 0xc262b882d514fe020c469805d06ee0e6440d40f996e22ddc2b884690baa06ec01484ad18ba2db408d8b73073e167c3038af50bea17f4305860d057e1ec438d81110a7a06a407c897f12ea15f45b7887b039e041661885e881f32adc55d8b770a1a00a457a87b116e62d9462e8b6d037e2b7c08287e90fc2110c3c8867102621adc49d8b6f120a2b9448a80f8820b06a45b9839f16da00044a8810506da2dbc224869510f6056c65c41d58e4e14aa08dc11b16e906764d88c2082371f6c62e8b6d045a2f5c3f38b770baa2d940ce811b0d462c943a981d50d062a2c546838d11b604bc22e825d0611075662e8b6d02362c943d88b650d462bd41178b770e3a18543e581d48e3b1f9c08d8b250ea62d94351819d15ea1ec45bb8b710ae211a44f2845d0f96236a184c7130a6d046e184868302350c265b9839f033a2bd462e8b6d044a08bc1168bd70fce2ddc5b2811b0932163c24f8a4d06da06e44c7869516e20c5c1848bfd134e0b0c0fc88311266089c289850d11c60704047430998ba2db4184419d90662bd43d88c5d16da0894117822d0fce2ddc5b2811b0d06126424f86150a7a0914526836d03722c6c5908b7110f62dbc4ba895112ae2b7c5a0819d0613208438e419d934e075437886b704622bac4188839044e13b40ce812c83ab04bc0ea411b98ba2db45bb8b75057e046c4528308823731745b68b73045a08bc5b8869716de2dd45b2811b15162ab2452cb651669046e5b98b7718ba2db45eb8b750f620afc5b8822d045e1a5c5b7839f0baa168445e8b7516de2d9408d8b350613031c295411b96ea2ab45b240f98f7a03e445288af14f222cc08d40f9861203e45d1470793020a943834b8f8e4a1e5a184c8b706112e2e7e584268c331a0c30c8b7491b7266446d4b898c1a182c53f8a5087cb2dbc22c83e492571b744644915922a24ac5c247cb96ea2a2c3e544f581260752149cb6f0dba299427a8719052517167cb874281172ddc2e285a101160a724b7c68312dd236e3c888da955b1f040ea491d98163b345568ee112be2f0c3338a9912392e064cc862a96ff186c0e64b7d8bd62df23fdc9a91e66257c58b87fa8fd71acc3e987ea8ff7199c4b887fa940319042ae895f14012df65be81c4923b17ac4b8891d03892df6213861a923b247430d413d9e9204f25b1cdc118652d6e23f8fb48ce723a43394b179e723d3a4d4cf370c89261e79b8f4e8e1f1c3c31646238c4618b245fc70f0239201e311811c8bd73fd42f5461d9fea187230dcff50c351a5e13d8b168b9f005440343e5878e0f922e3c5cf16e9016e02d8b788b8702cc2e144f18d2e2d9a092c39f0b8d04864818986807b049409089a9117e00f41b1426b923e13c2049c093012e09aa4a6c94d16d923ae4758b648fff1ffc5b24879869621e2376c6cf0dd90ba619882e896a3003402149c5938a2dc2367c3030d9d1fae3f58bd28d8b1b143c24b479626190a1f2c3e50a79037632b80dc962f0ba443d4a0b8006020c50582d505c21e1a275c79b0f3e13aa509c94111aa0674509453196de2dd43408b7312b62c9452d8af3071a265c298494d8fe22d0c4a64ae594f2295c5254a999e562a6256cc2d508ce052a192ca8b064901b65bb817d00da24ca1cdc46706660e6a54cc60115323cda556cf2b0c8a190479b82f51e2a26b254cc87f0f7d2a464a088d51709298e3ac85828827026c20982cc81ff2dcc5b3804d01fd296605280a7118528a600c801b118120de41b8b6e86130c242cd4a139f763ef44a08809141b2aec3ac4a0b873e09c41664227916e089a500c9711fea2dfa0d5c499035524ee1d4887a8faf2dc416a8beb0fad19fe05e893a8b9f117433f42db8d060b6a2c2c6b10b0912761d4849c80b7016c2e749eb970e21c24e7cae91e3d21a66e0886887bf1b5c1ef812c939b2f0c3df43e5848a0eac1f249c995e60e3456f49c598161f1a4d6cecd1359270e079812c8cbf256432f49b397662e1a4d6c799111500c65b387b10061265e5ba8b251376057c1c68c6e930f1ec4654496796f2175424c85a081b3043c06c812c91d7205c3ffcdb91a6234742e6887d11d51f1e63387ff0f8d258e4d882ec929b2db437b8c2c8b8f171c2d785a4929710ec6fa8c5a8ec73b343b1493d964a098215fc3ab164a0afa415c22f105510be767842e927702e428d43f988fe3ecc1fc493396ee13cc60284f685e30bc45b74905960a2cfc5908a63120923c61d58b4e91d72d9469885cd102523567dd8abb1f79234e2ea8caa918727ac5b7847916e123064fe8b70917721fc3da489f860622561f18da6902f36e440b488b8f8e21fe76c8ee090f7010c0934879839200e243bca65162d1b262948cda80632d9c582803086071b245e98c3313ae0c0a438cb69148211da435cb651a62173443e486997a61f4c359441d8c12105c20e81fe8eab1d545b7484996f2181c673476592061d9241bc95b14b61592419cb690d562c94295481b96de197453284828d671acc5e98c3313ae31a240bc5891b8230cc1f18da718d120464088b7290271b3c5d987b69023256c5928c55125d165643485948b2f1c3c388811d0876165a403c011035201c419683ab13410fa61f48b6e8fd7162444547c79dfa30f23dfcefd18811ed677e8c428f43270c145479993863b9a3bcc84905151d8e4248ee68e5b) (ReplayFast.packedGroup 6 0x2db415280eb034e2d94160843d134e1f9c52d86bf176e2dd45bb85d5062e06ec14e87bd03ca089c0f1845d08090686321894512be3e7433a8faf1f8a2df207fcb7118ba2db45a880ff022b00a412e40ff80b62d9435180ff16ca317403c8b6716da069c380805b0df606740678b51009a0a945bb80290baa268418b8bcd0ae20db41d589ed053a06a41a882e516ea13c41b8861311a6233c2028ad916ba16441c68ad50cd103fe62e8b6d16a201e4036cb67034e0b0414a8b5f06a22efc0f581e50729016e5b98c5d16da01e45b382a5034e2ddc02d897f12ea2dbc5b8804d08b22d441d480290ae20c5c03682f1024e073c618812a80b7317403c8b6716da016c0d382a5022a162c34186070c1a2dcc1cf80ff18ba2db402d811516ea181c306815c81ff2dbc07f874f0761016e5bb8b7318ba2db403c8b67034e016c4ba8b6f16e22d441d4802902c30db414a411b96da069c34b82e916a2033c14a405b98ba01e45b38b6d16ee17545b9839f16ca016c5ba811b0932336c4b3822f035614645b8831707fa12fc1f781a103520f343cf82928237317403c8b6716da2dcc5bb85d5073e016c0d38115093e2f9411781bf00f22d9c62e8b6d034e2dcc1cf8b770baa016c08a849f06da0a540208be50b1e32bc15882c308820a945ba8b6515e6046c0b0800316e215c418b806d0a9209c40d4879b0f3e05740608a2d0f0d06fe5b7893b16e1058678b8c5d1c6e333403c8da716ce34c4359871116da0a94075843b17b6165c5b98b770baa37cc6fe88530f422c4c17a839f00b6045424f8caf05860ac40d38be50b1e046c76189ad045e1f9c2208fcb1f2e2dd47d58b6516e22e3c7aa816115e61a0c1138825106229320b0c80914023cac53f86bd05261aec4a884f482372dcc1cf8b67054a069c15380ff06a2153c0eb411598ba2ddc5b9807916ce17545b881bb004a07e416041059452315a063c57703a9023e3768a4080f3023c03c8b6518ba2db406380f9876a0ecc5b8802910f62dbc4ba8a5b020d031e62e807916ca1a8c047811b16ee17545b680c70d06167c3058b750d062ddc2ea8af5151a2a2c4cc84430f22114c0a58b7105aa29fc18b8a1508d20164041805d0fae0ddc1cc8836818f2dd403c8b650d46023c08d8b770baa31745b687b1164a2bd407c860705522d743e583c70e362dbc221862b170206a42ee897f026621945b881cf0a9a25ac3de80c710f503e657a8b250f6231745b6834f00b6336c1b687cb078e330c5c0829908862194383408f82362ddc306834f0baa31745b6808f0d06167c1da81b9051e2dc40fc84a2811f2dd407c83b500f226f408d8b770c1a0d3c629808f18ba2db45928af516e200a42b8887b16de186452d895b08d21eb463940f980f22d94351811b16ee18341a785d518ba2db44da805b0e360db45ba895305322bd42218981054a239a047cc5d16da2ddc2ea811b00f20e7c047860b0c0e18345ba8af5164a1ec43e58b650d4603e43418a8d04fe1e444cc811481f301e45ba8af5164a1ec43e58b650d46110c5bb8c5d16da2d741e38b810c5617745b7813310ca09d44bf8b710f7a073c18b893b018f0414499408f98ba2db45ba8b25069e016c16d836d0e360a644e889dc80f331745b68b770baa046c5b9839f061205845b88571018e2dd424c8af50f62128424f836d0d0607c426e80f916ee031c62e8b6d0baa046c5b9839f061205845b883170ae22dd457a87b10942127c1b68683075623c42fe807918ba2ddc063868309322db4250849f16ea1ec45b881610baa046c5b9839f0612137447885fd0ae22bd40478207082210342b88c5d16da0db41cf850b0fc6056c369869503f606fc046897507c9023e13887db15be25fc4ba831880f30e440d4853f0a261f8c286807916e606fc0dc8975011a0f9a03cc69519320704230808f0bd201e402e837681f314f438d85130a1a06a407c8af5081a1b4c2e8820703f61f6c0988c1715bd03e61c8858b0532075415180f90f190c660e78b6e861317d42d983a483e32ddc5b88571062e24cc0fc8b77018e12640b081f110ce21944cc89d283e331745b68b77018e128424f836d0d0612645ba8af516e205842b88317126607c413987bd04ea1f6c1b68adf0eba25d44cc804f16de04c461f41f182fa06fc0dc81f112fe25d461889e30631058662e8b6d16ee17545b885710c1a0754063868302362dcc1cf89b50e3606a4250849f06da0a6415183a50b5e16cc5ba8af50f6214f40b0878d0a1a03e20b0cb710c1a046c5bb8c5d062e15c4499816116ee2dc42b8831703e624ca0b0c1f9051d03e60b080f883ab0b0c23840f996e6056c0e083ea818f2dd45b98c5d16da2dc401480f9151a11245b28c5d16da046c5b9839f16ee17542cf80f915162a343c88b71095a15c42348a15062e00a457a860b0c1a0afc06383170ae22dcc1cf869708b230c404689e100ba1f5c0ea8a4a818f2dbc18480c70f8219c2063cc5d1c6e33346f9870908762f6c76c8ec315062d943068b6d0c16181c5458a8d0f222dbc57289051e2e22fc449840316262ddc18b8f551f963e5c2ea8fab148e1c745b9839f05ea3c5c06389c102b2245c79588b711720c843208c6712be15744b88a970cea17ac0e6861b084e3f0c4a08809122a282a38ecb6f16ca1f041c6444992ea26645b781310d2d)) (q (ReplayFast.packedGroup 6 0x1b0c15e82af129223ec06f40c7818e2dda090c0db0241031e5ba8b6905262dbc53280c716aa0b4e5b2809312220f22017c9b1005d031e71b8ec31c12347435c8b6908ee1c3c58582a9052604643068df30e1210ec5ed87791f2e2dd46298f551db22dc47e58b6d1e560bd42ea839f06122d3c2d782b31e2e0b7478b8e371a3a1ae4384843b17b62a0c70484770e1e2c2c3bc8b6d034e2cdc06389491912319c1698bc31dc23b3442981b485bb2c4c0458dfd10a63b344d68ee105a62f0c5148a5916d63eac50042d38aba25c47cb8f171e3e1d4479980fe85670c5c5b78b7515e629941fd895b07aa194c4cb82b188122d9416a82d285532da408c8c5303110a4e5b7829316d207545ba429385262dda047c9eb092611dc6d3808e85272dd408c860d192e12845b6834f12d21b0c220868316d20a4c5b78af314ca290c5228693146e28f41d388f116de2bcc5b2877b09362cd41f482a38f2a25b2149cb6f147a24ba08cc11916e109ae35a88b7115507ae6f98c5a83132dbc5328b7516e614c432989a282773cac17a8188805f2dbc5378b75164a256c57986bf005e277c362411996ea04645b4813b0297181c0f5413b827609ac0a5811905072dbc5ef86c916ed09ae08c8b69027607a65928b6f0d561b7c37486e716da181c0ea81b317a20f043d48283040d052e08c811f8c0a0ebc0fd411996d204ec08bc29316de2bcc4ba883712b60fcc4838b250d56045c5b78b6912ea09ac0f4411782962ed447b8117005e1ea44328ae70232047c5f7429396de256c4ba8af307e61b8c4b0426b8c1620d209dcb730276335c5b68607040f0e7c0fdccdb16ed07c63c18b4c83d72db448c82dc83ab1d945b3403196de2d9c32e890300620c8c22141cf8d3e0aca09dcb7516de07ac4ba8a651eaa2dcc0ea839f1e56073c71b8b6d1f963c5c5b48ec31a3a1ae4579815d16ee3eac6f985d5062e1884384817506123e5c2fe8b0b03f6104c2568ce11b72022c3ff8b651a62058462d85cd093624ac36e8bdb12c229e4540830b0ef21a7c6528b130eee27ac6d38ecd135a040c6328f1f0ff623ec627813b03e21a420fdcb6f12ea2ddc7cb815d057e2d947aa8b7305ea3cac78b8ec31a3a1ae46f9817516161c2421d8bdb0ef22c4c320895f16de2ea45bb83170baa3eac545897515e629941cf8fcb09360aec49586dd0f36258433888d310de105434f86b70eee369c1818dfd10a626b42ae8971152e025c2f581cd0c36109c7e1880915261b520f8c909152107ae5ba81cf16de2db4305897503d3057464b8b7683ab07545ba41e7825a1a9414f41d78dce1b8c1c641d583aa2da45b781e7039e075c5bb41e794ca25d435d8cd30dce27220ebcb6d0c162dcc5b7897502ba18820eac7f516de2bcc5b489750d7625820e7cb6916de2dd45b28af3037a09ac24d886d0bbd07062fb8cba837f0d8c66a893e827b0bd4631405780ae2dca08dcf1f1e662c5c4db824d0be204f408d402f96de29bc5458a8d025225cc01741b596ca17346988d1d1bfa1fac47541ab96ca29fc34e41a19e6628a45d241758e1222fa0b9ced91389058668e886a82b325141908ba6823706d41fc40ff9f3a2d6c7d581a081bf319c50040979f5619d2045c6b9113d01e645b80df02b1016e02d8b7880e71cb421d405b80e6016c5ba8b650d46305a039c08b16de01cc341805b18ba2db403c8b67054a069c52d8b7516ba2c94579895b0d5e233c5398c070d8a2edc2c8813503c618245b68b770942127c187836d058207ac0f28932811701cc07f85990b2631745b685f50bfa18345b88b51012e016c03c8b6716ca2ddc18b86151862046c20e879b0115046e03c8b67009a31745b682a5034e01cc07f86070c1a1a0c0ee855b076103fe62e807916ce2db40398b7116a22db40d38b770052127c03f409798ba2db43808b7080e7016c62e8b6d00e625fc4ba8b7116ea2c945b78b5112fa25ec5b28b77005217542b881bb039e11a435186710f7a26641c687a912ca2b2c195853d035217a46188bcc80e72ddc2ea8c5d00e6016c03c8b6516e200a42b8839508d2285418b86a301fe016c5ba8b2518ba2db4039860b0bea17f4306807916ce0a940d38b651712296c4ad8af3020e16e45db89970b4a26e404b86f5078a2b643cd805907aa15a420e88e3080a078a07fcb6f14be2db45a8825d062e15c42ea860b0c1a16e44d880ff019e1bec13d8ad9197d03fe5b38b6d0c16183416081f70fae022e36e814a80e7317403c8b6716da016c0d38b6500e625d45b786a312f625f44cc8b710ce204cc5a8825d00fe2d7c5ba81a9164a0e343d4832b1596279203fc16116d901ce62e8b6d00e62dbc5b8807916ce2d4415281a716ee00a42ea83170ae2097408d80c70b4214dc0dd808b13da0cc45af807f16ce15641a685bd0b8205d40b9892d03ce07fc230838080ff07a45df407381fe01cc1cf8531025e09740148b7080e72d9462e8b6d01fe2dc40d580d500b61bec0ce807916ce2dd44ad8af314b61afc7aa80cf01a22c947cb8e37199a369c69886b3054a03ac2cb871108762f6c761877916ee3eac01485d5062e15c42f389a103760a7404589ed0fce0cfc3de868f1d9a0c843cc88bb1db201cc4048925044d01ce48e8fcb198a0dac2a383e100fe0bfc03985bc83572dd4579805b12b62c9462e807916ce) (ReplayFast.packedGroup 6 0x25147998ed90e962e9478b83d119be109c67543ef96ce36940ea88330dda3b1478b8ed9080621c420e874b193a0ba45d2897107dd109e1ea879a883b1d8c20e43d196aa1b7401786a30686337c60b87f50cde06343cd852507a20f2c555441d939a0efe76c874a86a33eac17a83511f2e09341df43fb82020ef21f7c95f1e66075a1f4cb6516f218341fd41d7928a0fe20b0c4051e2a2dcc5bc860d005e2dc423c8d1d0d722d942e68d3101161c447d58b691be615ac62d860b1eaa28447958c5d1c6e3b642ca8bdb0c720fa46dc816116ea3e5c41981b503ae0fba202cb7916ca18341fec60707f7223c5b443f997e219d41cc81cd07e3186c2e283c687df3b141f743e996ca2dcc76c802f16e211e46f98d1d0d721734698808b0e222da45088c5d1c6e165431c8c5b17b63cac7aa8f151f560fc43418b751f2e20cc6d386ed10e227141c0895f07d22e943a58ba91d890fc65b88b7716ca2dcc76c8b691422317471b8f2b1eaa0c5c5bc82031c122dd40178b7108f237cc68e86b916ca1734698808b0e22165431c8f1518b62f6c5b484770d9a29044e2838116e63eac4198da71f2e0b744af83a1191a0fa21f7c74b138a2e941f5c38112be0fa20dac1b509362bcc4ba89bb12c10fa679983e9162e006c00f897117b20efe54b8673077e0ef45bf43e99e662c5c4b88a970cea0e640e6861b077a0f1c3a48bcb0e850f9e1cf896687bf330c1ef43e5873225c40e28a97077a186a063cf33162e25c454b80970732071430d83bd078e313c063874282232d240888b64879b205c2c48868878f3f145c543bf9f8618721decfc317150ec6767879887333f2c2f54391991226a21c0cb1313510dee644864086e31ed432043519912190a1a6c7b50c850cee367820886572ecc104430f95d21efa047c30f011d037606e8b6881e7305c07942e5967e0b92103c607040d03fe07f8b6880f301e45b4430986122de218cc49912dd0c2e558802e824b2d041854123824a2de201ec12300790c3e045881286172c3c0a24303893217541cf833b0a6d0be647883c085df009436142e594d22bc428e42b18fb62bd44818b550d760f4c4cc89610dce1944480881f155d0aa65aa86bb182e29fc49286dd0d7a334c494866f0ed61b6214bca6519c50a3608d83de8513049c2e78bcc850b2ddc4f68cbe840f126409d41f196e62c944dc8b3283af37cc68e8da7060637f41548b68837f2db443188f50dd2139202bcb7314be29b402b88d8836b2f7c0eb8ba88357372c6e68219077d04464cc81ab07ae270a06ecb6716ea1ec4481802f0a960be408880dd052d046e481811a82eb19bc1bd408b8fd6022a09dc3351941046e4258657155d0466481865d14ca073a017c02f16e103fe3528822818f1d1c4a240318d62081a017c0c700622da401740c796ee2de45b4803102322dbc4ba85d5062e29bc0c480c701fe0e7c158411988ce2de42ea8317075e10245b4803101ff2dbc4ba8b750312031c20a87d881bf19744818afb0fb6170a017cb6f12ea1aec017403196d2037c01880ff05120bba07fc0df00622db45eb8b7881bf335c5b68b7901be2da401886bb16de25d45328b650126249436e8a7f0dc207c45ba80f396aa03ca06fce3716d200c45b68b79044a347435c8df30e1210ec5ed8f171d8606d44298ecd135a2ddc5b68b791c6e0b9407f831716f217545b9803116da2d9478b8e3716d20e7c1728b6f0da2119c4ce8cad0fbe103c20a82e1194a081c5958ed91dc22f0c5ba8031044a3b647618b6908ee37cc7048b65124a08c406f8da705ba0e845ab8b6f12ea29942e68d311a3a1ae40ba8b0b0e1210ec5ed877916263cac17a86411f962bcc0df828d050a18bc6dc8fab056a28dc08d40ff9eaa2dd45b48b6f16ca1b744378031044a24942e68d3116e60bd47958f171d86347435c8df302ea2c2c384843b17b61de458984771c123f2c3f380ff18c23e5c1d08fab077a280408c880881ff2dcc1748f171e3e04ec7958f3305ea1d4407f8f9685e33b0c46188f285cb2da4172803116da0bbe3f387f105dd0b965bc8031044a0b945ba8b690d7600c43f38b6f16ca1af44928abf0d8225d424d8b5506de03ce1c680f285cb2dcc5bc8031044a12145ba839f16de2994116822f097e2da43f38b7708de334424c85d50ace0c5c03382bf15e619f45b28b6f12ea2da401887e70dba21bc49282270f0a33bc56b82e480c30d2c03084be85d33cac17a855c80c3018421942e588ce0aea16ecd1d16ca34c42e686ea837f06fc5b742b396de2c144a883f0806300c45bc42a99a3a0aa206fcb6f0dba21bc532897501bd0aa604784d08527126c4b642078d4a1db436a411996ca089c417877e806304645a1803083cf030436240318062046430682a9040d037e5b7865d120600cc0f340c796de2dd45798a6507f6256c329899680632da40638b6f14ca2d9c481865d039e00c45ba40c796ee0a4c06f80c7023218341548c3516ca2dbc5328b6916ea0f2429488f1138226fc36e8a7f15e61a0c5a08b3f093605ec012891115d61b0c3d48441022214f40f88ab90f0227dc55f40df96ee38dc7618d1d0d720aa406381190c1a0b9c6f9817516161c247cb85af0b660e7c17a85d91e560a4c6298f551db22dc47e58b69062e0acc0da8ce11e2e08245ed877915062c4c5b68fab004a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c4363408b8aba0412028cb6f160a2dcc5928a5b12b62dea01ecb6516ea2d545b78975160a1f040748b6f00b61f04795828d1d862d0c71b8db908ee38243118b0b0fb62d0459f8b750f620f847aa82f500a22bac7d58ed91f2e2d746f98f170e5a10ec5ed8779150632744af82b30a3e19c40458b1b007a319c1748971152e025c1cc81c50c360ef47dd8fbd157a240c07f812081172dbc3ed8b050236022a074cb73164a296c4ad815f18e500f635b89251dda3bbc4618baf007a1a6c3ac858311fa03a20accb6f1db20bd47958ec302e61d2c1748971152e025c1cc81c50c360ef41e38fbb0e86145c0ac405180b624945b787c116f21f6c1f08ad1090a00ec425805112ae25440968671044d01465bc87b100a20f9c5bb428d96ca2dd45bb8a8b0d062dbc3e0867116de1f6c4ba8b050f620afc532890300660a321f8c2a50366179466586e087df196c29d43e594b6258a0bccb6f16e61a040bc8a5b12b630ba039ce3717b637cc03943e18c1a2de21efc39b102d0f36492858487631b0c660823f03010eae79582f517210e6e43b8d32872f1f04094437b8fce09aa047c909011d03be1f080ee86771c5c40342f9879a1c5a177ca5f136209e20ebc2f51e561d2c4e281d685cf26cc43842e592e209341fc42dd9c121b32169c3a9198d075e1748ba503ad0ac65b286dd124a206460482b082eb05d45b241218fb60482165c66712e22a5c1cc83bd0c360af60e28b450399095e1b8837b0e9624dc1cb82571481075e4b88f33049a075a15cc42f139d0ade30a8c9685631dbc60741a3964a2dd208cc56d057a1742088ccd7004904164b88a970cea0e640e2861b077a0f1c5b581050e85040e220891f0d8502ae5d280ab027a068a06ec2f50699023e59082e48117240c3d883de805f023c5b8808b16ee2de424c802f037e04ec5b383350ace040c1d483e70c420c0c5ba83ab0fce20ac5b4812f0a5614e434f838d01b9040e5ba8b7301162de45b88b77011e126401781bf027620cc5b340ed96ca1af455f87710dba249453d812501261aec5aa82b1071a044459f8ab513cd02ae17a8b468117022c1d88b6916ea2d9435e8abf0ee21b744928a7b024a024c5a486bb14fe2d5460b80f305a603b41b786d705960adc3dc87af156a157c4288b1b0781022e055808f005e2dc423c8d1d0d722d942e68d3101161c445bc8fab16ee3cac2ea82f5073e2dd47cb810315ea2da46f9883303d6317448187b11e2e38dc5ed8595035600943ed839b02363b642018f55101232744af86670732071430d83bd152e25c41748c67138a2a0c13b8ec505b62d3c08c88bd052506ae5b486a501fe1f9c17c41038156023c5bb8b71018e00bc18b8b79073e0bd42ea8f2b075211e468e86b916ca1734698808b0e223eac5b38da706760ec47aa81bf16d237cc23b8c5d0dda38dc6478a410b2a1e841f28f17193a0fbc71b8b7716f237cc01782a7062e0e7c5b285cd1a6234741d082dd1c1208941738ce105de16bc15e82b90356040a1f7ced902c10f965ba8b6916aa249435183d1082a0f54663812f12da057c61443d194be1e6c0728c7904f10ec65bc80ab073e2ddc2ea802f16e20ea4047839b037e299c07384a10a6d06fe0df8b6881572dd414480c70155040e6dc8102815702ac26b862f16e22d945b980ab164e26c4017833316e62ddc0cf851503520aa649e8b688157031c055828990662dca063c6dd16c902ae68e86b916ca1734698808b0e22369c19d8b711e56249478a8b73011e00bc23c8fab01563d540da89bd1db22da46f9847716aa07c462e86a3125e1bb40948e371d8a323c520866f0b2a2a0c20189c50e961dfc1c88ba51f2e031a0dacb7716e20c5c5bc85d516ca24945b98b6916aa1aac59281f10d4604a43ce866f0c961dfc07280570f5e0f0438a84ed1812136a02bcb73025a256402b41a392be199c1f240ab96ee2de42ea8b71062e0ebc23383ff05c232b43c98b65124a2dcc5b48b550d562c9405581f10d4626640bd81290f3a19bc3c484ed146e28d438a823715420982055cb730d562d545b2856b05c22dc45bc83af005e0ccc5bb85d5124a023c1318c970b4208bc1168091015202ac20585bd0896324c52f81f10d46039c094879d051228d43c440c792be031a0b0c3b118ce15744b8824d17562e94799894517e219d41cc83f10389023e5b28b790c1a0ff45ba8b7907d2182c7aa81610c1a00bc5b884791a3a1ae45b285cd1a62022c3888fab16d237cc62e82a918b638dc7958bdb0b2a0bd47cb83ef16ca2de430683e916d2058462e80251c6e11dc6f98b711a3a1734698808b16ee00bc0da8a410dda1b346d38e0915ea1f6c047887d1b7200a40c3849d034604c460b41b59a3a1ae45b285cd1a62022c3888df318b62de41f4860b16d2317471b8bdb0c1a0aa47aa8161005e2dc423c83d112e20ba420e8ec5036a3c5c0b943d19be6347435c8b650b9a34c4045871116f20fa43058b6918ba38dc2ca8c5b17b61e845bb8b710c1a0aa418b8161073e0bd42ea8f2b16aa1b747aa802f08f23eac1e88df31a3a1ae45b285cd1a62022c3888b7907d2182c5b48c5d1c6e165462d8bdb0f422ddc5b8860d05520c5c0b0839f0baa1b740178479058a21bc0da84091e2e105476c80311816271440482e906a10f46762841d0ec60ba41c8824d07f2) (q (ReplayFast.packedGroup 6 0x36e45bb8d3105f2205c62d8bdb15060cec44887790bc22de41cf841316ca25d47d582f51e563d545b38da509261f6c3e08c6905ce26cc1438a8704ae263c78b8a151182075a053c08b16ee02865bc84991091022e5b88c5d00b638dc5bb8b7516aa2dbc7618db908ee38243118b0b1a620be440b894b17b61de45b2892512ea00f47aa8b79073e17547cb8fab01162de401e8b77073e175418b84990f4e181c66d822f00c2159c6688b6516de0aec677408b9966057454585a50f222b946f986cd1482027c6d38c6901160bd47958c9d135a257c174897105ca2a5c4a286751e660e6415c81cd0742186c1fd8bb0813f25d46598a8b02ba24943e089050fb6329c3388add0d6e2c3458785730e160992045c0f31e2d01ce02d8db900e500f65ba803d0116027c0458b79044a2d0c01e8b6707c2021c5bb8025069e330204fcb6f16e6296c4d1895b164a2de41128b4315e625d45b383e100b62ddc1a7809f019e03441b689230c2a08a41db88cf023631ca04fcb79044a0d3c2ec8b6f16e6256c52d8b25054a2d945798975060a20540818cc10362179c12e80a10d06209c29880e90cde033204cc31719c1022e5ba8b6f011620445b783e116ea00f45b38b4316f2022c7d58b771d86016c6dc84771c12188c71b8b0b1b4e223407f8b630e2e252c5ed877915e63d5404c87490e461ebc5c68a410ec6027c6f98bb1074210bc18780dd1f2e257c3338399038a186c1de8a9712e204f415c8f1716e22c944ad8c270d1e33ac0778468813f2de401283f081330f84045803d16ce04140d68b750fee2dbc57981b3014e02645b78b750116029c4a880aa813322dc35a8b7916862d545a08b3f12ea02ac04f809900022a2c5478caf15d60914571819913fe27e42208b65131e229c3de882d1266283427340ff92ea36e463480ff1a6626fc43b40ff9b720562055cb55020209ac3388092814f2d0c71b805b1b7200f45b3810516ea2dbc57981b31be61cb421d8bdb1f56022c5aa897508ee38240538f970156029c5ba81c1011502ae78b80ab14821b341ef83f31221029e02d8db908ee38245a18e3707c200f45b3810516ea2dbc0d98df30e5a10ec5ed8fab12ae256c6268f971d8636e43118e3716161de478b8da71be6075405389ad01fd04160458b4316ea2d5401e8b67054a0f845b7802519960c6c3f38105051a1b2c4ff810105672a2c468428d820a3e5c5a18b7907c200f45b3805b16ea0a94045802506360cfc6dc84771c1201cc6658fab051a2de45b78af312ea2b4456d8ad716e22ddc24c8b6f19a2121415f85c70cfe20ea146c0ab03823c5a055cec31b72188c5a18e3716161de45b78af312ea0f844d680ab14ca0302055c8c31d863d5440480ab077d07065b78975164a296c4d888cd144506a65b78af312ea2c9407441059f2e2d0c5bc83e1007a2d9c02d8b6f16ea0a9404580251be60c6c19f87e71d8636e423b8e090c4638dc58580730ef2332c7d58b551b4e255c4ad89511e2e26b40e0803d07c22d0c5b382a5004a0c6c6658b7915b62b440d4822f045a016c0828b708383070408086ca83833c5c6dc8c4d014e03fa0accc691a661aec149410196de25d44fd89f514ca2e4c52740ff9eaa04f44b88a971e2e0bd45a3895f0cea0e640e2861b078e1d0c0e08d3118d22ec41d082f0814f230c7618ba5077d022e5b78b7515e6016c07f87af02b23b0c02d8db908ee38243118b431c6e2c2c01e8da7111a03fc391825b0e2e252c5ed877916ea1ebc0538b7916ce0f847aa810103662ddc7d585d501161a0c16d82bf18e105665b98b2514b6256c4d1811b96e62dbc4ba853116ba143c3fa80b5159a0f6207fcb7516aa2dbc579897501fe2dcc5928a5b12b631cc1f9815e81ff3cac761805b1b7211dc7048623168638dc585803d16ce0f847aa82f501fe3c5c08081b316ee3eac7cb8df30e5a10ec5ed8779193a257c0ea8ec3135a0ba44b88a970cea0e640e2861b077a3ef40ac8b70820303fc78b8b431c6e016c5ba84771c1200f45b382a507c23b0c7aa8db9023637cc396843b17b604020eaca410d9a34c440b41019f2e0bd479586231c6e2c2c3bc8c9d12be2de46f98da71f56009418d833f135a0ba44b88a970cea0e640e2861b077a0f1c0808743128a3ccc15c83a1176231a4698411b96f20e7c02d8b4316de2dd45798975007a2d9c15283e115a22b6c56b8b7709320afc66d822d045e00946658b71090a3344082883b035219fc2e38b65116e0f32082c48506d612fc2c3883a81ff2dd45aa8b43007a2d9c1f080ff035a06c45bb8b7116f217541cf8105093e331c657844101e504165bc85d5073e1694079851881ff2d0459f8b6f12ea2bcc41b84a516ce256c5a182a507c2009418d87e70d560c2c0bb40f3862e0f545b286dd07a103a65b78a5b12b6079a01ec03d012f037c5b7408b96de3b647618f2b05ea3e5c5ae8f171be63274366895f1482022a01ecb7116de2dd43d883e1007a025c0748b75168600f41f08b7702222dbc5bc822519ce127c0438cc103a903a65b98b5c812f2dbc4ba8683151a2ddc6738050807b1f6c5b78b75160a046c5b7828d16ea2d5401e809716de2dd43d88b7712ea2d5402883e1013e02644a888d1117a03cc0968b79073e27fc1bd8b4e812f025c5b2408b8e9605cc04540978f821af43c889110a3e) (ReplayFast.packedGroup 6 0x4241708775059e13b43cd862f082210343eb898f08f60f4c03783e10191016e5b88b77062e2de42ea8057073e00f403c8b67054e0a9413980730bfa016c04c823f047a0abc13682cd02b611ec2a78933010a2efa02dc05b014e2dd45aa8b6516f2015c1cf8b770baa01e45b382a504e601cc1f080870dba0d0c66f83ed0cde209c38c8456810f3c5c76c8f9716e20c5c7d5803d08f236e4698881706760be417a8f2b1b4e223423b8e371eaa38242cb843b17b6021c76282c51be6016420486cd082a290401880d280e7015c5bb8f9700b62de41cf85d50562029c5b28b71062e00f41d48fab08f201e46d38d31102e0bd479586dd124a22345b382a516ea2d5471b843d060a0a54039833f0b2e04bc19b8095007218bc5b5877f01ca10541388137025a3b640668f17164a1aac0af865e80f301e40538b7501d901e602d8057014e2dd4249803d1c6e36e40478da5111a0f8c38b833b16ca027c5b884791a6231a41958bdb188e0bd45bb83e116e203a478b8f2b0806327476c8f971f562bd43d887db09263d546f982e701de075c7dd8fbd0e9223544a08ec5157a25d40ae8905064a2ea43e0808b050e2a9436b82bf0ce20e3458786b10d3601e4531409f80b62d946dc808f1b4a22341f1871700ae029c5ba8b7716f2175417a839f1e563eac57a87b1092611dc01e8e371eaa07ac6f98bdb0b2a2dc423c809f1e2e34c463482e70f42327476c816107422ec4704841301b903a618b8b790baa0e7c57a87b10fb62d5459287cb0d461e4460b8ad9063210241ea8cea81bb2ddc5bc839f1f2e0bd47958fab0f62240c0d58ed901a7313c066409f862e2de449285d5073e2d5459287cb0d461e44094812f0cde0b4c1ea84ea811f2de4053805b16ea2ddc02b802508ee00f471b8f551b722d945b883a9011e0f84698881705f20cec06980dd07c22ddc2ea8af50fb62d544ba815d064a2ea43e082870ae61e441c68ae5026203a404f40dd9d8a021c080408f807a2de402b80a700b62dd45bb802516ca2dc41d484791f2e0bd41cf8f2b1f5611dc71b8f551b7234c46f9881705f2165462d8bdb01a63c5c76c8403193a257c06e80cd138a3eec7de82e9157a25c454b867507320af430d83c70e860eac5d2874b1d8a1ec448181ab0241021e78b8ed916f22ddc1d48479054e0bd41cf8f2b1f5638dc6238403193a2a0c0eb8c6714820ba44b883511f763ef41e785131be61b3470480870132023a074c23d1741037671b827714820ec416e40d395ea1ec45aa8b250f961aac29786a310061e72064c28f035a32ba047c0c91741015e5b98b75164a2d5402b808f16e61aac5c98a9f13d20bba047cb73136225ec49c895313de1da202bc05b014e2dd45aa80f31b4e11dc5b98e3716f236e45b286a3182e015c1f08b770baa34c440b8c69011e29040f8879112da05ec5b8812f15ba0c5c56c810301d23822047c05b16f2029c0798b7516ca015c1f08b730d46305c5aa8da7007a38dc06e879112da05ec5b8812f15ba11e456c80e91db236e469882f9102e3eac4468597087618e45ed808f01a63e5a074c98f16ee0c5c2ea8c6d0c2a15cc2fd82411039015e02d8b7516e62d943518c17124a2d5459280f31b4e11dc71b8b791b722dc4698881718d203a45208b770baa0c5c0818e0903e21aac36e879d12da05ec05a87190c961dfc27684db05c2228c5538827138e211402b893115822b3407d410396e61a8c4928b55164a2e34391873f03e2297c35586dd0f3a25b405a87190efe036426d80570a521e6a074c05b1b7234c417c88171c6e03a4080cbdb03d503a65ba805b014e3e5c7d580e9167e36e4698881706763b645b28e37188e100c06980dd83e22dd2069cb730d4625b45aa879d016a1e4449282930c963b1406980dc81d3016c6dc80f31b4e34c463482f9102e00f45b884791db2029c5ba8b7316ca1a8c60b892516aa2c9478a8e3716f23d540748b7302022d92074c3d316ee3eac4c785d5062e03a45b88b77062e2de42ea8a5b02ba2a1c083812f0dea14dc56c810281d33b143a58ba5073a3e5c31c80e9135a2f6c1958dcd0e461cfc40f8a5f0d561b743bf810700ae0f42081c331050904063fa87ed068503367aa8639138a0e042ae80cc81ff0f945b940f396ea2dcc5b286a3182e2bd43d88b250f960f5c4b640d396ca202435880d309da2a0450940ef9eaa1e8464e895f0cce0e6415e861b077a2a5c4b8855d02e503a67958f1507d62dca06ecf2b1e2a3d544e2874b070202ac066c95f059502ae7958f1516e615744c381a11759029e5bc8607007a2dc4053839f16ee00942378cd1062e0c0c2ea8067068221e41388b650c5e1e7c3cd89250569029e01e8b7116f2029c5b9883316e9029e5b3820716ed00f601e8b6f12ea0622050cb6f12ea2dcc52d8b750eaa14c2045c3ef16cd00f65b88b7716ea022c01e8b6f014e02845d48a8b151a02aa053cb75011600f45b780a717522d5454580ab97260a5a053cb7916ea022c01e8b6f090a2d545b282c914fe27d44ff84a70f222544159408b96e2016c04580a716de00f47618b7516aa31745bc8b770bc20e7c1128309013225d45ba815d024603346598df305b62bcc08c81111c6e03741528ed9015503761128b7716ca0c5c2f082810fee0a1c2b98241058a289a066cb77055e08f423d83948157))) (q (q (ReplayFast.packedGroup 6 0xc1e4a98ab28607240c29a430182d6024440242ff94be1b9c52442fb870a0e1c5c142e3849e3ed417186790236075c17cc14102e61fe2164cafb0e090b0e0328036828f051c048cd6b1ada0b0c0488b68858705c45b3427185862dcc164413784e22dca086cb6f0caa04dc086848285ef1ee442a884285e32de42ea80e881af035c06a8a48857f2dcc15f8b6e82f32d9c42587db02f1002e00580c309cd0bbe5b982150ef90ba65b78afd09050b9e0d88b66856b2d9435e82b485cb211c3dc8844852f3c9479b8296856f0adc2b242e39f863f140708fa91f5d0b767d78fbe85b72d9c09586090503011c0ee418b96ee072c5f3818a811b196c0468280800f1ee44218007115d0b4e3dc88ad000e210a168c04103b90b3e3d2812885572da445a82aa85972ddc7d580e10cce3ecc7e1829285933a1c17e8e8885873a1c10a8e88851b140414642978c8e18043248f5f0cc6092c14b42bf92aa1594089831c856f30540c742ab96d20aac15283db0f562d9a159c2c30ade0de2158cf4d1ebd0a9e04380b909cd0a8e5778af9170905e60bc8702852f199c7c986ff0527077c0eb814102e61bba146c4ff17050a1605e80c509cd0a065b7865b15f6120c624851a84ef196c241808d811a0df2138c267025a25540c9426d8a86118a135ca6f0cba097a132c76f011d097e35589030e65095e3ed87f7087a2d9a122cb73025a099c3548192847f2ca42dd8b7283c712ac26285a083bb2d9c0ee8bc103c508de2ea8b76830306045f0835a81d303a45bc422996de01145b782f70aaa0d5210ec5b50b55085617d895d16dd081e4d2838b16dd079e5bb85010b9615420b0cf451ead048642a821502c1046e090811a83bf077c08dcffb023505ce7fb817282433f5409041df9fa604820eacfd103a9075e7e781d482430c1c7f481211fbd07562188fe702423f720e0cb790bb2097a0accb6d123e05620b3c133091a05b40b340ef96f216d407740e596f20e7c2da80e517ae16a20d5c0e516f106a600082eb09160b8a049c09316cd068e39a8c1b0e7506865b48899183a225a0ccc5a716f104fe09f8b188327276c5b940998f7a02620c8c0030d0d063e4cd8b6e827304e4197418b89f22dda03ec00300f906260ef8b6683030d5c5b7417996ce1f6c57d880a82eb23d435587368237046c80241738236400a0b0c85d043a04b409c812a82b70d645b741598dee238209ecb6f06ba2e641ac413792f21142091cb6f010e03144c941219fae04047ec411b96f240042db8ffe8233351c6a4878f0f1604b2088c9250f7620ea084c91f0ebd041628185050255040e5bb848916f104062ab8afd16dd03fe282816f099d03961cf80e481f701cc09540f392aa04b2074c48901d103be24785a881db1f6c57140e98b6a16a2072c5b50b45038e2bc818e81c33eec2838fbc811f0384047812c81bb20ec61c883c81a7038c09640cd923e2392064c94f132901ae26584d300d6140c09540b5891216aa053ca5d14aa2e12050c3b90776049a04fcb290b4d02665b0818a8127211c3d5880c80cb0194492875e812335ac3d98d6c800f1f34003408f8f92001a046c685000d021e33d8006801719dc0034005800e18ec00240098012189400540858c2e002203cc57f001101de240800880eb0b4400440738326001202dc191000900be03a8004804700140118006804b2da40178025006325345b24025804a00c401ec60b16f100c60128b79075e2ddc5bc807316e600c44d885d5004a2dc4233831707fe1c045b78a3f145628d451c803d16ea14c45798983016a1a2a018c03100ee218c5bb807316e600f45bc8b71004a2dd45928b5500b602142ff8af30e02119c18b85d502f20ffc45a87b917f501de0188b430fe22de45b88025044a01dc51c83b7046e2dd4380875a80ef2ddc0398b7316f208940d18b71004a2dd4380808716de17fc0d44073804a2dc45bc805b12ea00c45a187f116ea2bcc11b8b7700e61b4464b4073804a01be3cb8b7080ab1c045b7403d806200d648f8b64806300945bc83af16e21c045b7897508ce03545ba80310fce0894116822f0da21e5c649853116e6113c22d812f164a256c35f8439062200d407f8055116a27c44f988aa806b01dc5bb403196e22de4012870116de2dd457983af12ea119c03782a501aa17945f184fd036211045bb83170baa23c415b8131010e32cc5178031004a2de41d78b7116ea1c045b7897516ee021c6598a2f11e22bcc01e813116f22dc4012870116de0ebc06a8b770baa0c5c57985d305b6024c17083f516ca2ea44b6879b006a28bc1918719059d00f65b9895b007900c620483ff16ca01cc1708415148a28dc64f87870cde01e4018878480ef17545e2840900ee0bfc18089a10b8202442de403d807a079a043c683192d02164088b7480f32dd4579838d054501ce5b98b7515e6256c2b481e680df2dc45b3802516ee016c5bc870100de2d9c050406f8baa00941d787970da20d245ba8b550f620b6c5a782b7117a04c41cb8b6480b72dc4012805796de1c045bc40358de2291401a403d96e61aa450483c2804b31745ba8b5516ca009453f86bd0dba05d455f89110e3e0f22012c057004a029c5b28b7116f2015c1cf86dd124a00f403c8b67054e01341528b7508b22ddc2ea83a9062e016c3fb81b1124610e4098808d0302) (ReplayFast.packedGroup 6 0x8247218a2106f62dbc5b884790c6e3b647728efb15fe18fc5b38f2b1c12248471f81c30e9a2c1c7928f370c8e18044af897109a223a41ad82e308fa3e742df845e8017002c0c843d99dc22f0a1c7c40700b20fd20abc157071d0f3e79f8f410836108c5c1438f9e563bb477783d9071e26bc5ce831f07f238fc0e18bad079d054e0a9814e893b231c41d448d82f61242245c4e109be1414041429396ce15541494425884a1d9a240c0d108c511c60d68184887b1094200435581ce118a090c1211b990cfe21e833f06a9118e5b78337006d085e79f8f41084e108c20d821688bf066c4a185ed0bde2cc222ec47d07ad0e3e776838f1ddd0fe66ff83f880572db4015445988822cea17cc8e91fea0be2149c29316cd0fe670489211c260fe222bcf2b1e4a114a22ace3f0385012e5b7804b0712056a229cf370c8e18044af89710cce23a417ccfb31f86075c17c43238cce23a437e832283431eac0d0445196ae17c2225c23f082614240b680a08893296c4ba8a52888b2c8c58e8b84887b2dbc226835488670afc09641a38cae1dbc0d143fb89a6133c11f83fa8863256c1e1442f96862464476442d875e24c2150cdb9054110a604387368543091c15044278e8e04ac157cf3f083e3d02150c31f0f6e0d6a14dcb6d05420abc14d40bb8176210209fc85b027d108679f841b1e81107637386530e65106645b88b5026d05ce11f809f09be134a01bcb6f008a00dc1b4815a80f305cc584407786aa056c03b8078882f2de42d685c9033110562d685b11705104e11f8b2509950f5654e83d4879f275443083ce8283275443081408657218423f832a86b72a74544835a832f27544308196849f218412742e390c20b8a125c9d510c2092a180ca9d15120c0214bc861052d0efe430832a86472184191416b953a2a24440816a82a32a240a8425995122a7412c42479512091a111ca89153a088a0f7ca8903dd0526544814884572a74544822a86232a741884147953a051c588417782ee0efa208c5b5081b0e9c205c4d309be16821f3c10f07cd023e087808e880701141aa43fd82da158a1dfc59d034208fc1df43fb82e2144217cc86102360be21fcce2b1bea11f21fac41702550fc629081c287df2d9c026836396ce05b42aa81da85fb2a746f682fc82eb0d8c5b88567068e0c5c233837e82471cdc609873a818b2dbc09180c518a2063a047c88902ea1ccc043808e87d7194416743e78a22023c2ce43e596e6255453b43df96f216d41d3850887b72de41d785d907310f6677682071ddd0e665bc83990b3d0c765bc85d90355029e053831c81db2bec07643d78b7e066a1eaca8909262d9c268835a85bf1ba416f43d195122d9469885cd03dd07460e88a88878f37fc70983c6874b0dec772439998020e920e8c1d1029229aa16fc8f909b108a60e18a3083a70ce41144185830a059a0e1c8810385065e440811d1c32065c71683191c8618e40e982df06f61904772895f1df6199c78783990645066e440819a80e716d424484d280b701cc02d81e082832204701811d1c2e065c3978140879f3b347738a0f0c6a3c3c31e8f230c823cdc4af8f4d0cce25c446b8322879b11d4795432f85220c1419742d38e8e0ca40018104800f001c61182d286a324641a8812907931eec45743c79c5637cc23e43bf899605c60b88b68861f02bc002813684d32dcc1878268877b2604288434188be0d0211ccb7906062da411f85b504c1058e11c89d902c637621d8c9030a210eae21f844f088a2e0a1d4c6a109dd0e865bb81bb0ae20c5c5ff84f2873b10e41ae856287333c8c7e18f371f663d344b888e88717369c1bc89ca84e32dcc530857a841f2d9469884c3029100be26781e103b600bc08241c38386083a0d7c1af1bb108e60b18dda846708cc1388238870f08cc769437b84663b421accc5306b10b9e47a8b6d1216240c173829084af1fc412b430b86162dca0c0c18116dd0de6048842c86d708bc5bc407980f22e0a061c0c3017621121aec495092e049a1accb6d123225f43f8835886b707bc111894686b30d4426a43578e6e304439c435190ea21cc09442b19e6e0ac4426424981c22dda0b0c16104910c0e5bc850917ea066211fc23f16d105565bb850502fe062a0a7c28d029e055408242d796ce197418141418632390c31c81d305be08cc3208ed111423b9442f8efb0cce3c3c0ef8f2302823cdc3e78f4d05ae3d7c0b9884d0437075c46b40cd819a2db210bc21704362e0a0b8c1710f662d9a1a0c45517050c3e353812c81f7078418780fa867f180c524433b91ea1aac399432f888222b2165cb67031205c2149c0450362076a066c6f70199093e1278fb50cf2203c149424b849e1f443908ee70c6a0b7c32086490cc60b2c7d08f9304963d7c7a68f371e463c3c43f8efc852f093c3e88721052d0cae12782ca8647093c14940918122187a0cdc271085105ae048827102d6066c771420f84e2083a119c27104650c661388632835f02440d74165812205920a8c16b012205420b1c09102c509660488258848f05ac04882468447024411141ef812207ba0e8c09103a105260488148845702441154311828e18a217ec1470c4d077e12781de8237093c08d41d5849e07520ebc24f03ad085610a82fd16e50c3e0ed802f03c10c2e2c08c490af50c2620c84211705)) (q (ReplayFast.packedGroup 6 0x148c1714355870e3b9218dcb6d025e107421c831a81a71ebc069433b9d9a0ce64908454865729bc329833a863f19bc1c643198d521ad42c1430f91fe119217ec14903e90bee5938d3282b32db406a8b6f089a0ccc2a2836506d210fc2ba815885c72da45b2802114090a7e5b48df308ee1172138cc4108a5023e2968b69011e09c430687f10c1602060408b6485371ba45ef429794b625dc0c9cc1d0325023e010808e824304846e5427d894a17b2138c02116da182c047c60d14222d9200bcb731106023a009c01700260e72119c631046509be50c823284ab286418c41af835e2c0a0b1c163160505060a38140810302045b64251889e2dca127c44716e50786059830e828725ec1ac40c58be6050a043c0870189074e0d88354838702842cf419b8cd6193a0c4ce2907e106162da830282b729fc224415987760ee4491829480ef250c03b413996ce12bc25a809b83c22e5c0c4409596860562042c38b160101de7ce847f05c5008603b8b69004222c2040c6db08d501de3f8802080d723a41df402f851a00ba034cb67054a06b41f7405f8fe210ba010c02116f1012e19c809480432d9c5bb802116e20ebc2ea8b69062e119c3c9805907fe012c5b282e116d22fe43558489124a119c5b6860b075e175436e859f0da208b4117845f0462017c4b48923007210fc08283cb09a608fc13884470ece0dbc607404b96da2d945b786ab0666119c2ea83af062e01643c9848900be307c0e9855501fe012c129812b00d6151420f823f04e100be20a84d280432d940108ff516ce2da45bb8b6d00d22dc42b882fb1b7215b42b083171db225d452d82251eaa3eac2ea8e371b4e05940b18b031be6380479582fd1f961aac36e889b149e3e6416a80e109120c741cc841714ea027c18182391e2a0ecc185810f0b62248c0c2829b17ca11ec4a4820f02721e0c210841b071612bc25a882908022c0404d8dfd005e065c4c08ec3131a0a7a01bc923030a2f92010cb6516e200dc5b68069044a2ddc2ea8b6916ce12240aa809f00ee2dbc2aa84890ada2db411285d50732105c18183b5076616c44918185004101de3558a5f16de15542448317044a1754462899f0b7229d44bf83f9009606145e6804502b60204129839f013610f42bd40218536118c60c827b004201da01bcb6516ee2dc418b80690baa18344628a7514be2db42fa808516de08945b385b912fe00dc52f860d0b7225ec4be8b69179100de24481550aaa0fe40c28bcd006e011413e826f06c2056c2c6838504a6134c146809b09c60954128406996ca2da46f98b7700d2093c7cc8b710ae236e417d848901c225d452d8e371eaa17545b68f2b1f9616e47fa80e516822cfc78a820f1db2369c0b2816305fa2c0c700811d143211dc7048e171c5a390c51082331f560e2c0fa8b011bfa248471f81c3070e3b9431a880116262bfc14b8f23160e3cdc3fe86470336257c2df83bf08fa23a418f89711b9a1c8c42b8f4c85f725d452d860d17d1093e03488dc8323039478a4131896e1692034c06916e102260bd8ae280d32dbc5bb8e3716da37cc5b48b67041201a40d681b1179a0974098822f1832064402680cf01120d7c17d8b64832304c423b8f551f96347452f8b651a6216e460b8f991fea0642034c20916ee2db4127806906550d7e5b7897f182e155407f825302790cae5b382a508462dba034c24f041218341958b6d17ae01a2195ca5f17d10bee5b785b90c060d7c2aa406992fe2dbc5b3804d054a15541f78407090204f4034825d019e0224129424f96ee369c68e81d116d238dc6f9838b160237f44908e3f038611dc0b28163160638047048e171c5a390c5108ec506f63b345078aff05fa047450c823316de11e431b863f049e3fd46d3816502c60bf45818e01023a38dc50c8e171c5a390c51082331d8a0dec5b784790c6e3b345078aff0c7e3d547958fcb0e9a2c1c7928f370c8e18044b8824d0656250c5988bed033616fc23e84ac849f297c3068be90c1a3d547d58fcb0e9a2c1c3868ff51f32038422b420996ee122209ccda702ca058c17e8b031c02047450c820f07162c046fe82091c8628841198f1516ca296c4ba85b90c1a066404f8ff51a623d547958b671f96347425686ab0b9a1b7434c84730616043c76c86ad149e3e6441482d5082e16c420a8e291292108420d8e3f0c7210040e18b1301360e1c3208ee512be3bec57f8f231e6e3d344b888e9049e3e744a18f491e663c7c58387fd1dee066c77085bf1d9a096476184e905f604e2231cb6f030a1554231825c888f255450f897683a72dbc305821d088e08b411781d30871134e2698bc10999108e2aa83ef0902108c2f3444f8d52289418542ad847e16d419641438aa616c422782ad02850f9e11f85b507cd136e5bc83af07310cbe19789810b39130e44e8b3b0dad128e251819a8637260418d44ad9a3a369c5b38b651a6217341ad436196de2d9c0ad88c506c2016453a825307f201a2255cb79044a182c1cc43f9835a06c41fc8922894f01140ad44a583362e74251cbb10b7d117e117822d08720d741fc43d59a3a369c18f83d4885323fc0bb4423845a08bc5b7827b09020fe421c440796de01344bf813d16e20da4240890d07f309742be43f588521cca0c8cec51b4e05940b182fd1606380408e8a19063205241c58b011bfa) (ReplayFast.packedGroup 6 0x1dc13e8f49016602bc194400996da001c5b38b7900e62dbc004860b16e212242aa81d3137a1f52004cb67000e2db45bc807316de148c7e58ec5137a38dc6d381651b7237047048163028e3d544d88f2b1fea175403a8f9901c212242aa80e516d237cc07f8f1508ee38043168e1704aa38b45ed837b16e23b6423c8ee50c723bec5898c8301121f543068d31029207d46198dfd1242115476680091f5609c2044cb6f066e129a03acb79000e26e44dd817b0a46176c6408b6916e22de400389b916da01cc5b789bb137a25b409784890fa901ce00389b116f22db4039860b000e26f424485db0a4601d45b385d509b608bc1168b7117ce31ec3688467038610e44b4805907fe00e44ba89b9137628f4245817b15c202a4080818b015a03fc071809880eb2de4039800709122db430585d509b62da45aa8b7118f901ce0038b79137a2db42ed89b913761754039860d0c0e05ec143810309222bb457b85a5047e042a039c5231f96001c4dd89b902f62de44d885d51fea3cac7aa89bd1c6e2db42ed8da702ca36e46e08e0902c6051c5b3848901ca0e642d28b691be63c54117822d047e11dc3558e010c5a385c7168bdb04662cb47cc8b7100e63b0c5e6827b025e057c1078b6502220da40fa862f0cda0ca461985751bfa12b4490829108aa0e1c767824a80e72de400389bd137226ec24485d507322db42d28b2d1f3238dc0728f15047e2dc476c80e10bb62da423b8e091b4e05940b18df31c02385c7168bdb06f6051c31682330d56148c7e58007137626e40bd8ff513623cac7aa8db91b822d9c5b28d31093605240af8fab03ea04441b48c330cda0ca46fe8157032d005e50f83e4800f001c5bb4013832209a2004cb711db211e41ec400780ea0b8c5bc808f16ce001c5b78555069212240048a5f00e6005c5b68bdd16ce2dbc2aa848900262dc2039c48916de2da42aa841306c205b421a842b08060282009c1d318f610e2003c52312ea176c14f8013020202ec5b380750a460b8c5bc808f053e176c009808909122d0c5228b3f16822db4003823f09a6137c1d785a4800f2da435d810112ea296c2448261129e2dc40bd8c7b15c6001c4328072800f05ec5b48555020203a40bd8b690d5607845b68555054a035409f80f1025204bc0cd8439061613f42208006827f2da41e0859b0e56065417440e98d260bb4003851881772b843f68b690d762cf45b2408989120e9c2da80e909be134a009c52312ea296c1718b790912023c2ed8075053e2d9c0048b690d561aec0a2848916d21aec15a80130fce21941ef8261129e01ce094820c80272d0c5b68b41167e29142ed848916d21aac52d808915aa2b1403984df09c6141c009848916d2176c0b8816d096a0f042cd840b116a0e9c21b80a105da11641734013899616d4156857b129e280c5b88c7b0386004c0f08b690d7602ec18d84c3025203c42cd40bb96d21aec05d81e116d21eec1b4832f05da065409f870a817704a4168831a80e72da4355848907f6133c03988ff02e215ec232859b0832196459d885b0e7230dc05d408996822cfc52285db09122da435d86ab12ea296c0b9830f16822cfc5228b690d761aac4ba8a5b0912176c0b884b50782166c20588ff116a0e9c17682610af602242328aed0d250c3e26585b5055a15ec4a7817b15c62bb44c4846511fe1cca0b9c48916d21aac1fd84d300e623fc156857b129e11940bd8aed15c50516483814506920d7c3f3886502e60cec2bd894f02f604a4570841d15da0c3a1afc2b50692176c0a28b69120e1aec355897514b6122419d894f02f62b84576857b14061194385842886931224208433b89120984156840c8027039c0098968838706c40d6843903850b465b88c7a856b12241d78360832325543b4407596ee335c6d381651b72370403a8d1d03a207d46198e0902c6380c70b872f053e2de42918b271a660f541e38c3b1c6e11541c382e305223b3c5078147023a08cc773863518862db47e5808f173e3e647fa8f5508ea3104321895f03223d344b8806a8113253c4c5808883232de4244819080eb0a7c5bc807516ce15545b78b650dba30820c8cf391e3e17540c8429f8a460082148ce09053d09f67a4868d055e09f42f7425796ce109c10b804703b108765a5855e82b325d45a18ae0818b37f419d40758a460024010802f964e2d92004cb67011e335c0178cd716da03545b382a505c6148c5bb8b690042023c5b8800916da0354152848916d20d2436884350896095c27e8441043a01d43dc83990bc61fbc35e8b6480eb110452d8b69131e0bb403a4009801212246258b6d01aa0a941dd892305220d7c220857516ca18bc53f82b48013002427e821d088203145b287b90d7a1fbc5978398818b148c5bb8a5b16da03545b382a505c612245b4898f0042023c1b082ed0012095c27e844100eb2d9459c82d0805f05645b840098912312c2b0856d16da03545b380c5045e10e4491857500ea0dcc017800907550876244807309be0872168c6bd14fe19b4273407596da03545b382a505220d7c03a82d08617099c355830a870b2d0c37b815a86d32da445a88650f46166a127c24f04a204b20bbc7e70b3d005e5b488630d5623d437483c1002e05da140cb67084e085c1404361847e102a0c7c0b9031d0d7e5b6843917c50d661f8847685c7)))) (q (q (q (ReplayFast.packedGroup 6 0x193407a40438086043204dc4c109521682026cb6716de1554064809b009a080412982db01fa060217acf2b0c8a190479b82f51e2a0b7a165c3ad05960c8a0b4c4a102d10c8e42888568403094c100812a86372ddc2448468800b001405988c2831f02245d540bd817a063a18cc9711fea0c8a189cb8706110bce6e082f2861f0264074430d86aa1f1a16fcecd05bd061e5bb85e1030d0c2e2ea84890b410b7e16e888a827b2ec409e42c79be62ec2035cff516ee01ac13e8f151115091e117822d097d06de5bb85d50c2a15420c8c1891b7234c468e85cd048e06420a2c1c9036e2d9c0a282c716da00d416f42c783922d0c5b641798cb605e210fcdcb1b9a086410f8ca48403080402e807c812b248c04a40bf96ce0b1c05f429795a62b142414265937a167a091c59d0a22099409141458fba05145b3419196ca34c42e68190842f074444a41899b72085a09ec1890e9503265b78383027900fe5b7803f019204a20abcb790bb2055a0cccbdb074905ce0b98b6483232ecc3db81fe82e72ddc2f08317090e06442b385fb16f205cc14b8607044a07040cc834b095e0c2a0b9cb6d16861fc448f86f702e62da2185c607091e14e2029c66100a507460e88bd31866275c0fa430996d208a423b407396ce1554039430196ca34c42e6824685e72f4c3e9814885e329e452b8a5285d72ec43e9824a83232ddc2b3819085cf1b8c1d44187830e2dda0a4c14917a630cc4eb82fc842f08446e08c3307c6369c17e42138622084a038c25904e2047421d82168023004410a8071065a08fc4d0415184220542145c38705150b761c38ee685af0dec1454197832e380213dc1971c05051e0cb814682c7058c700427182c6380a12cc163028d066e0cd84728497066c23e41ff833637fa0e8c1d106f102460e88090829305241bc410d84f607fa081c10d020507f61388b72819303245b741af866207f205ac39f016906961d7824a82cf125c0d7414f834a059a04ec09d029d084e08e8212842f2f6c137421387ba09ba108c1490121061e0c383a0827b0bcc09e4183842e084410983ce82cf060c0b3408984b20222158cb6912061aac12f83eb0a2101ae7cc864312be0ac40354271964a10c20e5c86311de09c20bfcb7702fe14140e542d1838a18440e642cb9e7e286c7a042c796de29bc01942b79db22dc4145863916b20dea10fc21f061101ee207807b00422dca04ac09516d9064e0c9847c804f009c1ba42b596ee0c342818190810b34c40a48085053e0b1a0fac1d103e90a860af82e2812b1fc404a429f96da38dc53e8454852f2de43038225038e072429981c08523087c4278b6681cb2de42ea848901c9083e19a820e81972bec065427d96f20e7c17842778d560ec2138c90f11d909a652f86ab0e7909865bc8c970c4217545b9859f14be0e8c13c424b87460e7c4cf8b72845704cc2f3422396e23b644fe8638819329bc06440bf817e04b20c2c18516f102d62da80b4841f15043e1420d87ae11da0ffc35d024e09740fec2eb0af902d62ea80b483c304b406d80bd1081038e13589030d56309407141d38dae099c18c812c83872f7c76c8ec5074906be11683fc835308fc2d0415596ee175c244815480a7014c5b7409b96ce05bc0fe809a832707440c9419b86020d6c5b34197835e372c0b18165179d029e0538b72822300fc088410382062da2009cb7314de004a056c0ad16e50436111810c817f02fc5b3415b9362056a0a7c0a3029d025604a8b6c82e705cc5b64171866205c2011c49f18f5007e011801f194901ae7cc806a832b0a5c5b9419385422ef20c8cb770aa22f1c27b41538be205020a7cb6708862bec0c8410996ca19bc3798108829b053c0a9814d020906463d282d681e7121c307834701e505f64d8838482e7136462284d482e30c4c0d4415796f20ebc255414583661fcc5b640e996ee03a409541419e96250a053c465014d03c60788b78827f1aac52f8736822304a43c88688821b07440488dc117a637fc11586f8821728745c2410384b20d6204dc09b16cd03de49a85d50b4103d6086812c81e7150c3e240f18bae09fa074c105061a1542071ca6f0cba1cc2065c65d06f903160798366817f09dc5b740bb89463182057cb771f56038416e40ad85da099c0c940a9856e2dba04ccb7702fa14140c5408f8dca0caa003c0071915007623081fe8033006c00c801d05b502261eb8c8480ef2de424485d504fd01ce0ee82cb0779002654a8526800f2ddc003875716d2249c003cb7909122de40038b6d00ee182c4d885d50012032c03989b902f63cac7aa860d16e2159c7e584791db23fd471b85db1b4e05946dc8dc11c12058c1938f9901c203945b48f1510ca057c4cc8ae116ca34c4492879d0cde052407b883f132202fc0fa8fab06523b14619814080ef00243f3800716f226f403ac5d5073101ce7618b6f000e00245bc8ff5137a032c3f38e3716da176c6d381651b7237047048163028e2d9c4d889b91e5617546018fcb02f625d45b88ed917ce01dc306860b050e12242468add1eaa040407a8f9901fe2da46f9815f01ca11dc7008f150c5a385c12a8e2d17b60dec7728635162601d477d8c3d1e6e191c4af807303ea052424d8d3280e711dc7048c33018a01ca03bc7e7073101d677689fd06ca0162039cee117863c7c3008f3312e2) (ReplayFast.packedGroup 6 0x3e64704847704b2095416b8b6d01ca3c5458982f512be08141e880bb9d860c8c4b88df301762a6201fc03f16dd032e5b780c712ea10b404ec399046d00fe5b3809d0cba2bec01f40c58b86046205fc0bd16d2052c04c80c5017e02f414140c5817a2da404c81e8817f047c05ecb690132045a050cb6f16ce1974019833a81332dcc1cf85b500ee2dda025c21b14b23c545b98f2b04360b7c025408396ca17346988d1d1bfa0cac0c8407f81ce25a4050817080db1fc4066406b8dba056a026cdcb12e2060c2ae40439a3a0c02020c7f115da2c340ac4013847e099c00940099536002200ec091042d00060008b7880332d9c48180ca8003082462e8b6d000200644bf897516e22dbc5a88b67034e013461880c4803331745b68041013200045b28b7116ee0c5c2b88a1508d217542fa85fd0c1a2d9c15281a70032010c2808b6f1712296c08385a50106007409c404198ba00045b38b6d0132069c5b2804112ea2dbc351899916e204cc5a8825d035e01fa021c02916a22ddc2ea8b67054a069c00c82db18620432020c04116de31745b6800116ce0a940348b7100862d4414c80cf0219010662e800116ce2db403583b300820db407e8b76808331740008b6716da0a9403581a707662ff414a804103da0772035cb7118ba38dc19380011b4e2d9c698814916da0a94075807104e210ec5ed806d1d860b5c04c8b651be637f419c8ecd05ba22ec07b80d50df6067479580d514b63d540678b67054a2ddc01480bd0baa0b9c1368747017e3f2c03540f798ba00045b38b6d16e2069c1608b770baa0c5c17381bb053a079409c40bf96ce256c04d8af3098e02fa036cb7118ba2db45a8811500da31745b680cf16a200a4086406d98ba2db45a8800100d90316034810c817f2edc30940bd96ee17545b382a5034e006407e81050e260db204ccc5d00fb2db403acb7716e60392025ca29175a0c62024c19b0451005665288c10626319c7668c7700e90006025801516ca31745b680f918ba00545b286a3009600045bb85d516da01f4341859f04fe182c2fe85f5047e16b45b8857108d2053425784b3009225d452d85b91372110c35586dd1206232432e83c104d21e943a2811080fb00545b286a3009600045bb85d518ba2db41cc80770b5a16c4303860b0bfa2dc42b8831b029a12bc259804912ea296c16489b90b7101265bb8571063613fc2ea8489013200a45b7817110f630c416d825300ba02f4024807d04160d0203acb7701c23e647d582f91e5611d43218c63066d012e62e800116ee18341a785d516da012c1da81b9051e2dc40fc83a0809700045bb860d00e900565bb848916e600045bb85d50355000662e8b6d044a37cc1938163087611dc70481df1c6e2f6c119833116e2010c76182d717ae2dbc4ba8b770ae20c6c27f84890baa06ec18b81e7142a03140708f991f562d94142827d14b63c5458981d703e63b641d280010766041c56b8ad51f9600545b78b6d0fce260415281a100960c8463380f6802b07e45fe400198ba2ddc5b88489062e15c40f3831b09fe2d945b6804317ae2dbc4ba828503ae07cc52d86a315f6141c2ea87e70b4208fc13987e718ba2db45bb8489050a2f5c2ea85a1047e2dc4021857106362d945b7897503ae296c3518afb0a0e03141168ad5017e07dc37d836d00020052139c5b91372110c05f81f70df600564f38753002a04a43d28276817f1f9c3a98b6f14b62bec4c082a5055602fa0f9cb6d045e08b45eb85d501aa0ebc23387250d2a0acc1d541d796ee12242ea81f3037503de3f3898103420ca40eb40c58fb62d941428c5d16da1a8c5b887e716ee12242ea81bb0f7a09d44cc804316de2bec1168bd704fa07cc07b823f0ea603140fb836d00020e5a07bcb7718ba2db45eb827d16ca0a1411286a316e21f9c24485d503761ef413a899900862dbc57d8a5b0ae20c6c283822d05ce03dc12e812f0252253c0ca892513ce089c46541f78b622ddc2b8831b09fe122418b81e70baa06ec5b6827303ee1b4c23083770726206a062cb6f14b62bec4c082a50556012c0624043845e08b402141d78c862db45eb8f5512be199c06481c500f2075c7e18a9712e215745938f2a866320cc142432f96ee09f2193c2111a610a165b98b7718ba2db45eb827c83ab3f2c0eb40bd865e2dba043c1d5064d002e14282a7017a021c005426d897e09b2193c08d0661086e1aa8ecd05ea3b844af8bc30cce2a6410d41a1916a0682168cfc31f7e023419382d086772bec3a0433792be25c4191cf9916ee3eac0708322866b01e40e6433180f2071217cc9a91e66257c58b82f8865f01241c48352865b3ccc52c8ba4865705243e9815085f3199c4b882f8864f075403c43198c8215744af8318843703244b8821b03890c8e33982f88437086c03c43118cea19cc0708fa886173e744748fb484b309643164147828e18b20efc3110c59047612c811c8237051c08e40c99fea077a046cff5023501e67fa8078802b1fa40644011802a0042025c08d16dd0036006804a85cf0c2c5bc420f890e083a0c8c19116c907fe4dd82e6833707fc0cd4167835a059a186c30d16e107fe0e881fe8197032c5b3408d95f60232187c885110e0f0a16dcb770ae20c3a0a8c15117a506063d4859a81fb08b40a740f5842a1332077cb79073e03ba064cb6f15f6)) (q (ReplayFast.packedGroup 6 0x297c76c8b691422317471b8f2b0d463d54355856b16ee2dc45bc85d51e2a004c23c802316ca2dcc5b486a30ad62ddc5bc85d503e2020c60b817b0a522b742d2804389f612da011c04300461f6c1ab834301461eec432851f056208fc2d281a5020e1d14567883a80872ddc0708f99008637cc68e809116ca1734698801d04e2084c31c8c5b17b63eac5b38da7004e0c341c0895f0cce02f40e6807901862a5c4b8855d130e3cfc1578f33043e063c5d2402996f22ddc2448b7100522ddc2b88b650dba2dcc76c801308f237cc68e80910b9a34c400e827116d2284462e8e37042618e462d8bdb1e563d54355856b08ee0c5c5bc85d51e2a3eac101829d142a1694704823f0d9a08a41868381096e3e64070895f0cce02f40e6807901862a5c4b8855d11be109c1b4805d0fae337a031c6670aba02f44b880cd039900a65bc802916ee15c418b8b650026069412e80630fad00ae5b6802b10ea21cc5b286db1236284466f8a5f02860b54542893107fe1b6433782e10e2a13b2046ca970ce60234061833481d7199c06cc55d017a034e4b881c5019b2a5c06180788197040c0448ecf02d503260c4821105e503167e281d4811b3f0c04640c39f86075205fcecf05b902f67e580c881771ed44d440af847e2a8c07a4017802e2dca036c06d16d9003e1758192801b003c0064099844211c2043cfab1f3e3ebc7e280af010d020e5b981f1182e0bfc4b64011845e08b4008403f96d2240c52f86ab137a26e44dd826503521f9c01f4011824e00445e640279be634746d381d11bfa009c5b4407d898a12dc00381b68097297c5b486ab078204fc1fa80d2807f0f0415887a5172500ce0c38e088047194412f401d8656007200ac76f01b1004e5b8801300fa00fc5b4401399ae00545b68013044a2de2009c07d16d2004c5b78a6f0d5600cc5b24013804601f45b6801516de2d945bc8bd712ea26c458f86bd124a0ebc5bb823101ca004c17340338dba1ab2011cb7716da00545bc8bd7045e08b45b4807d004600e47e587e716de25d407280831f3238dc7618e091a3a024423b825904aa37cc0b1843b17b60b5c78a8b1301c23d545378fab013234cc025801500662dba04ccf5516d200547618b6f01c60214025ced9009500e625f80808047119c5bc85d5062e0ebc1ff82e10812234c5b6801517ae1b44116822f16d201f43558b6f14de1f9c4ba81ff091203941738083047e005c0118b6f16d201f42ea8467062e0ebc20480e5002a2f5c173823f002e0ffc1708a3f01322d92011c2ad05de15ec128894f00462d4c20f817b12d2248c097803902520b6c212810502561eec1b4865908d213ec07f82e903c2001a04ccb690d562dbc53780150fce126c49286ad02be1b5c1e4408f859611b4489884281071aac5b78a6f164a256c579892f03fa20dc35f83f302be044c36b818080fb01f466b4033810a2bec2498b69002a2dbc68e8085053e197448187db006603140a840818a86121c3e2404d9a3a2d9469885cd049501262f0823b07fd005600a8b78804f347402484d0802b00545a1804d002a18342478185009a009c5b48b6f14ca2d9c32e8903039e123c00a860d16e61aac135841d147602ea013c04d004e01ae0b98b70804f00540268b6516de2da45bb860d091e06145b68c97004d01365b4804d007e2dcc035404d809a01ae00a860d065d01365bb804d16e600bc78a8e371d8634740488081003a09c408e8255002a18345b4804d010637cc62d8bdb05ae2c4c5b78a6516e612241db86ab0bae027c08780e100d63e647aa8ed91f96031c1358b651a62369c2e686ad033620a41148fab009502060268b69002a314c3068b6f16ee0202041cb77009a2da400a8b6f16da2d94013c48916e61aac6298a6516e2183407186dd0d46126c1308317069e17541818a330732027c15683b505de043c4a78923000e19c40948027045502065b88571029e12245b681a716e61aac53283170baa0c0c2f3809f04ca0ab4097810f129e19c45b2802794ca1b74527812305aa009c5e8406b96d200545b98b6f0c1a24bc4de809c809b01345bb40498626124c23b8da7009101365b6804c802b00545b840598f76030a01fcb6712062dbc32e8a65039e1aac20e803e809b12243058c96802b2da400a804d0fe20202026cb6f01322da400a808f00b2013430583da80b30a6c4dc8a71037a2d9200ac01516de02640358b64802b01345b68b6f01322da468e8975017e02f406581871b720074104831d1e2a2d945bb831702aa38dc7618d1d012209c408e825516da181c7e58f5516de25d42ec80e30dba0aec4958931104e369c76c80591be607ac12081f50446020c5ed818b16260e942818014819717641cc842d018d02f604c80bd0c0e031c14140bf809a2db40ab404d96d231740268b6d0c0e031c5b78975085a07ea05dc9030d560c0c11c823f129e0b3c1e0404d96d231745bb8b6f01322da4063826b1b4e34740668db903ea29bc5b680cb0c1625d4704809108ee09647618e3704aa0744138894b17b60b5c6698b671eaa17f42fa8fcb017e3e640728df31e2a37f458983391d9a0bd416f82dd12be3cac191804d017503365bb809916de29bc5b680cb0c1625d40638cd316d209ac6d38b671eaa3f2c05f8b691c6e34740e88df31bfa0ce4048827112962f6c7618ecd05ba) (ReplayFast.packedGroup 6 0x57c78a816516de25d423b8a5b1f323b0c7aa8db91186018c6338955129e0e44626812912be096c35186cd1a6608a417e874b176200cc5d283d712e23ccc5ab81530025017678a8da702ca3cac5bc8ec316de36e44618c670aba25c400989451e662e943a58229010a1b34181825b047e372c6e68c4d07ca216450b810a80333cac5b88ec3000236e423b8e09028e00b45a18e3704aa2de45a08b3f168a2dbc03a8a5b1f323d546f9819708762f6c16b8b771f56038418b80e50baa3c5402e868305a6231c00c405d993a257c33380bd038a01e40618a9712e2157416f804584521b34049401995aa2dbc1658329011e21044d580b9052d00465b38b6f01be01d40168b45167e2d045a18e3700223e6423a89b11d8600046dc84771c12051c71b82551b4a05945b3849304b609c44a58bdb05ae2dbc57d808d16f2082452d8f551be61b341148b771f56038407285d51e2a02b4176809f05be2d1c4aa8b1d12be074c33380bd00c2318c06940119db23b0c6d28165000236e45b3849304b609c44a58bdb074a11dc7048b6f0fb63cac6f986cd04521d2c00882cb0031004623b8e09000236e46d2816516ce124c12d8df30d9a08a4761814704aa09c44a58bdb05ae3e647aa837112be2ddc7d580e101ca199c78a8010805b01d43088b4315a22b6c564802d012200b45bc8b4316de25d4308807514b62dc402e8b4300ea3e647aa8ec3000236e423b8e09028e38dc12a8df3032e10ec5ed82d71db22dc40228093831234c2048cb7116f22dbc4ba848500fe150c0d982a516f2123c5b78a5b00022ddc668846f01021754281834b068a2ff429b8439088214a412e8303013e210c0b68139057e2e6c07d405d936201742f2836b045a00e45bb406396de232c0ca402d96ce2de45b88b77005a279c2838cd0805b01d43088b4315923e647aa8ec3000236e423b8e09028e38dc12a8da502ca2d9c249825b04e2252c5ed82d716e23b6402289b116de023452d802c80c33b645b88db91b4a05945b3849304b638dc761829f0e960ae45d280630cca1e04699402d96e22ddc2b38b79091e0c5c07285d5142a0bb411f8c1d001e259c09b836b07ee04d4030802d01d101165bb856701c23eac5bc848f08ee38247618b6f1e5633440728a151be6141c0418f150d9a279c64e82290642257c022408d82f22d9a044c36f04d1020e28389e705a501fe0728b7680e702645f2406d841a0ae2032cb6f12ea299405040639b72369417e8b67092611dc70483d7058d017637d8b1516c9011616f86670e9615745d28f3312e225140224053832e046a026c27b0235012e064827a808b0c2c3a182d0807f26cc18440338aba261c79f8f410e8e3ccc5128121027a2e92014c66712e22a5c05e80c300f20af2013c495076606ba011c34d079a02ea00ec95f18ce018a00dc22d045e0432009cf9900250056118809c80270c2c18880bd038a01e406180c501c23ea43a1401185be0362007c489013d0036011800d16ee2de42ea80ef16ee2de42ea802316e2003424c8013037e04ec5b38b7314be2da410786ab038e051401f80110bcd00360068023065d00365b28b7916e6003459383af018e00345b28b7316d2003c5bb89030d7a1aac5bc892500462d2452f89b100ba2afa007c00d16e62d945938b79075e2d945b4801316ee2de4011856b16e600345938b6716e21b745b28a7f02e20ccc35e84890bf21f9c117822d0872025403f8045058500365b9802916d21aac5b28b7916ee12240708f99124a3c54011801316e211e468e80910b9a34c400e82711f563cac2ea80c714be31746f98e3718b6084c5ed800d0fb6240c0718357007e097c0d18ec50eea1dcc3b8805305ae01741d78f5504f22a043a28ed9074a319c1c8895f0cce02f40e2807901862a5c4b8855d0e8e0eb41578bad06520a8c00d809304020b92006c02916d2004c5bb8b7116ca317471b8d1d01221734698801d04e2008c6f98c5b17b6084c795847701c23e6478a847916f23eac6d381ef004e0a2c00683af1eaa3b64186838112be199c05e81c500f2030c54b89710aba261c3a382af1e6632945d28bab01120f5c6dc8033009900360148b6900262ddc5b88b650ad6317471b8d1d01221734698801d04e2008c6f9821318b62f6c6d381ef004e0a2c5b380c716f217547958b730d5611dc24480e11f323c5423c8fab02e20e6417382630a6e1f9c11f8e0903620114039800f07ae02fc6338391009606c45b98a5f16ee0c5c5bc85d516ca2494009846701ce0ffc00682e10c5e019411884ed146a0052025cf5512be199c05e81c500f2030c54b89710aba261c3a382af1e663294304804a80bb17541cc82e70fce0f9a025cba51b72032a014c289005101261d2805c8053031c01484d70c5e2dc45b28b7300522c9c4d8801306662dcc5bb819f05c608541544029818e0a245b28b6716ee2dc418b8b790baa2dcc009804914be00a40da83b3137a0ed44918b6916aa1aac59281f10d462664087833d02f604a4025812f0cde06344c0825d06c500a65b28b6d168600a2024cb7716e20c5c5bc85d516e6008c1d784670912136c0f182e70092001c25b855080bb319c075402380462ddc1f480e48057257c4b8808c805300ac0364023880a2de43068b6516ee2da42b585fd0c1617d42448b65005224946dc86dd16e6))) (q (q (ReplayFast.packedGroup 6 0xfc23083c500ba0a343d180b1016622d410e82d880570a940008db90012018401c852916e22dbc002803312ea01fc5b989b913762ddc6988ec31c6e08946f9805304aa065c0c48c5b17b60b5c76c83a5003a12242ec839901e22d940bd8f5507a62b847cc8101058a36e45bb8d311b4e0bf40298255032e062462d8bdb05ae2d94492831701c212247d585d91e56234c1ff82410316140c08284b5194a011c01f81d905ee00aa021cadd008500765b789751e2a2dcc7aa80511f32007201ccb6f12ea01fc5b98a5b000a2fa2019c06b00132de45b7803912ea3b0c71b80011b7211dc704814704aa018403f8f1516e600147aa8065007201fc5b98009137626e40bd852916e22dbc4ba800500663e640ae8add16ee263c2ea831702621542019c0011b72001403f8e3700c200e476184771c12051c12a8f2b1eaa37cc0cb843b17b60b5c0228ec31c6e00046dc84771c12051c12a8df3032e10ec5ed82d7000a01fc030803916e200242948b73137626e40bd80671b4e05947958b6f1eaa1c8c124825b1db22ddc7d584890baa00cc2d282fd047e34cc24d86ab06d2057a022ced916ee3eac070802b008901965b38da5092601440b2825b16e23b647cc827b12962f6c16b83a5003900ae78a82df00ca0e04015406796de25d476184771c12051c12a8f1516e63d540288afb04123b647cc8b7715c217544c784fb142a141c4f38df30642065c31c843b03320072004cb7116de00e44ba8ec31c6e00046dc84771c12051c12a80611e5601fc5b98a5b1e2a00147aa8bdf0b7200246998f990312012c4a58bdb05ae3b641d2801d1b4e0bf45bb8fab01c237cc01940659e2a0b7c3a5806480673c545b986cd04520b7c3a5838112be199c05e81cd00f2030c54b89710aba00cc032874701622caa032cf1516e615744c3832d0651007679587db15f608245bb8fab15c21754070898f09f62854283808313ce3274190801c80732ddc032860700ce1b24116822f00722dc2033cb6f12ea2ddc032807f16e6296c00280d700462dc2032c06116ee175424c8e3700022d9c303807f1e2a2dcc00280670a5209940d487e70ea60192033cb6f12ea296c7aa85b91a663b645bb80e11f5611dc5b38da502ca0f8c7048df30d9a08a476184931b720bf45d883d7057209ec4a58bdb05be3cac7998b17028e095416b838112e209343338b6f15f6023406f8fab1e563b0c5b78329128a2fc404381610be22dc45ab846f19a2019c190406396ce196c4258703011501865b7800500fe2dcc4d88a5b12ea2fa2004cb6f12ea2dcc52d868117522bcc00480b712c101767d582df0e962d1c4af8667017a073403c80c3152e25c46318ba5142a0c82028c7db16de25d45b98a5b0d021d54192896c805b0bf401f40238c0e020412385e48027090c12082cc8023263c5704005802200145bc822516862d9c1f08b77069e004c067803680272de411282a5060a20540d885e7091100165bc8b6f000a00445b382a507c201fc5b98013035a06c400cc25d0031004e5b98b7715e62d9c52d897512b62edc0098529125d00665bc8b770baa122417383990a6e08bc18a807c80272de42ea82e70136131c0ed4011812e00145b7897516aa014403f400587c200440028b4316f208942ec8399076a0ecc04b8b6712462f940b3828f047900465bc8005044a2d142ec839907660ed45a1801316ca01d40028b79044a2d142ec83990a520e7c5b78209013e0042009cb67124601cc5bb401194b61aac36e865d1206043c0444005805a2d0c71b8b4516de25d423b8e0900ea3e647618f55000236e476c8013136211d400c827b12962f6c0028fab00fe3c54008824900021c8c1d28db9028e38dc12a82d7171a08a43a582df0046257c33380bd038a01e40618a9712e2318c163806c802336e400880df1b4d004617d82fc800b3b0c0008db908ee38240a3802d168638dc12a8b6f12ea004c03a89b1003209ec4a58bdb05ae004476c89b116e22d0c71b8b4508ee38245b78a5b1f323d545bb80e116f212247d58ec3074a11d45b780e51be63c5436682290e960b7c011895f0cce02f40e2807901862a5c4b88c63174a29640028321048a0bb40b78505015d00661cd8188802700b45a18e37000236e45a280191be6065c21d8bdb1c123cac5bb80e51e2a3b6476183a5000236e423b814704aa0b5c39180b11f323d5404b8da702ca096c36682290e960b7c05d895f00262ec4024c2fd1a61004e7618ed916e22dbc1eb806d1e66261c4b88013128a05043a38b2b08a100667958ed916e23b0c0008db908ee38240a3802d168638dc12a8b79168a01d47cc8b6f1eaa00644c7831b16ee3eac28282d301c203941908df31e2a18e40cb8c9d0876257c5ed804880333cac0088ed916e23b0c0008db908ee38240a3802d168638dc12a8b7916822cfc5a28b6f12ea01d47cc8f55003203b46d38b771f56038418b80e51be63c540cb843b17b60b5c1d2805d0fee1fb43fa8ac700c202941948c9d12be199c05e81c500f2030c54b89710aba319c16f8321010a05a41a78be480bb3b0c1d28db908ee051c12a82d71e2a2de42ea80e109122dbc4ba80ed1e56296c7cc8f5515c62bb40478c9d12be017433380bd038a01e40618a9712e2157463382df1dde02144c2826500c5023e16988c7011d018e04f872880c3) (ReplayFast.packedGroup 6 0x1f9c3808b6f00160b9c11f8007002e04b2003cb73044e1d4c2b487bd042a001c1ca400b800619b408284fb093900265bc8b77000a03545b883af00321b44649845b0f2e2dcc3808b6f1362002437082e7047e0bb40078b65000a03545b88b79075e00643688c9308b61e5c5b9870116de25d435e86a314fe05ec4a7800a801f2d945b88b79000a1c045b780190da21e5c06a83af1926116c0008b7700121b845b989b105ce08fc17689750d7a1a8c3368a7f00160a9c273894f00b21e72004cb7116f2001406a8019044a0494368879716e626c424483af1926116c11787e70e022dbc4ba8011054a11046658913186e2e840d88761042a065450389f113e622a445a8009001e2bb457b80a6803300145bc8b770027122464b401196ce004406f801880232dc40028b7700322de44ba8701003a2dcc2ea83af16ce2bec18b84670fb6296c26d82e70fce1b4411f8753154a004c4aa8a3d0152081c0ba801106fd0076002879700371b4405a401996e2001402b401396de018c219400598ba01fc5bc8013003a2d940028bd707c200640f8801c80332dcc3518b5502f61e445bb8c1716f224c45bc85d50912010c03b4005800a2dcc00d801d16aa2dc45bb831716ee2d9c034802916f22ddc2ea8b67054a01a42448019025e0a4c25d84c90542154200cc01916f100765b2801d164e2dca00ecdf3000200145bc801316e6006c5b3806916ca2ddc00e8085091200ac1f080930bfa17540708fab08ee38dc1148f2b004e1c8c39f83291b9637341488219003e1f947cc8f151eaa36e40cb8c5b04261b345ed8e0916e211e418b8ed9056e327436e895f0cce02f415e807901862a5c4b8855d18ce0e940e18ec50a520b1403b838f082900ae2f3834f03622f9200ecdf316ee03847d58f2b16e6000401387230e7e0ca40028f991e2a004c71b8db9032e2dc423c8d310312316c1098bdb1db23d5431c830d003900a65bc8225091207041a780d10055009e5b9802f000236e400d8da7004e37cc0b2825b1c6e00fc02440279be62de45bb85d501c2122401985f50bfa3cac0008db90036369c0b2825b04f62d945b380051f320a9423b8f15002638dc7aa8c5b04262f6c1458b7108f2009c18b8d311f5600b4704817f1db20c341c0895f0cce02f415e807901862a5c4b8855d084e0a040018923005231b41628ec4805b0bf40b2825b04f6084c62d8bdb05163cac78a8f5517620f5c05f8c670702257c01640339e5600046dc801b1b4e059412d827b000a01a47cc8b6708ee3c540098e3716f23d545bb80e11be6316c1098bdb05162dc423c80271a620db417e802b1c122ec41eb80bf18ce0e044af8fab005b199c05e82bd00f2030c54b8971130e3ccc5d28ed9175500761c0855d003900ae5bc82250bb233041da83988037004c0158b7316ca2dc40008b77062e2de42ea86a3182e1f6c0028489003600b41f08bd7096212dc25c8ca700ee0fb43e086f50a52041c027833f0c062aa200dcb77062e2de42ea8af50f622c943518489005a141c25b8303003604bc4b6838d060d00b657a89250fb613ec4638a4d063e0372015cb7316ca2c9c0158f99000236e46988189009a2dcc5b2800516e211e40098f151c6e2de47aa8f2b0bb200b45bb8fab0912038418b803900662f6c137803716ee12241f085d90fb625d457d8a5b050e041c2b98241058a0ffa01bcec505ae32744af8667017a0af403c80c3152e25c42ae8c671db20e92016c00516f22dc4013802b0bb208940008d310312124c71b8db907320ed40168033809607aa016cbdb00662ddc01b8df3005900ce5bc802b0bb22dc47958f99000236e46988189009a2d940098f1516e638dc7aa826f05162ddc24480e1062e00e464e895f1db23e6478a8f55061a15744b88673017a071403c80c31f562a5a016cda5005900ae7cc80011b7234c4025818904222dcc5b2800516e211e400984771e2a38dc7aa8e0900e210ec5ed8b771f56038401583e1006611d453f8a511db20adc76283a518ce2d1c4af8667017a0af403c80c3152e25c46318ba50e9600ea019cb790002004c5b98b6516ee03842448fab1c6e36e4698804b08762f6c7048f99031201345b884771e2a3cac18b85d5007200cc01dc2291be61b32015c02b16e600ba015c00100262dcc5b28b7701c22de42448fab1c6e36e4698804b08762f6c108818900e238247cc8b7108ee3c547aa8f2b062e17546f986cd04520a2c01c8c9d12be199c05e81c5005500e63ed8f3f1e82020c5128a1f09f6231c06d803a806709bc7aa828b193a257c33380bd057a00ae03c80c3152e25c42ae8ed9061900a67cc80e11e563c547aa830d0e960e04055801d92be00a2009c00516e22ddc5bc8607041e071c0e4825d16f2009c24786070baa083c0e48536801f2de42ea823f001e0b9c1d98438800b001462e400996de0304056400596f23b645b8807f0066018471b80051d8600046dc8df31a62065c029818904aa316c5ed82d7074a00745b380011b72002403080390a522dc45b78005006601fc5b989b913762ddc6988ec31c6e08946f9805304aa065c0c48c5b17b60b5c76c83a5003a369c17e8b65091203c418b80e102aa17641cc85f50bfa296c78a8f55054a00ac4c7857309f60ad43de823d048208d40098507096e12d4257814d043e0ffc4138f9904ae)) (q (ReplayFast.packedGroup 3 0x3cc24480550082002c0078b73000a2dc45bc800300aa05f45b2400b88ce0c5c2ea801311a60ffc20482e104622d944ba8b4316e61fc437b800b0892072c178824f1502111200bcb7716f2175c00180090fe212240bb8ac2801f2dc45bb800516f2006c002806e801300d4001c00501aa2dc45bc83af00321b443cb8b730e022dbc2338011054a2ddc01183170912175400488d30f260ffc17085190462003c3ed87f70fea1fb40af82e7047e093c00181050636062c03d8021025612f402d400f96ca00645bc800116ee175400283af16e2119c18b800907fe0b8428c82310f26234c24480d50da2324c22d8797044a) (ReplayFast.packedGroup 2 0xcb69001a00c4002803d000a2de41d78003001e2dcc0048b7916e200145bb801710c6000451a8a2b147e26c44dd89b900be1c0423383170baa2dbc1ff840905c2122400a81a910c62dcc5b287870212001c096835112aa287c1874001800600045bb800f00122de45b88011000a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 18, ReplayFast.get4 done.1 0] = [0x4084008004000008080002000000000000010008000000010000040000000, 0x4084008004000008080002000000000000020008000000010000040000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4084008004000008080002000000000000010008000000010000040000000, 0x4084008004000008080002000000000000020008000000010000040000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 18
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008004000008080002000000000000010008000000010000040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084008004000008080002000000000000010008000000010000040000000 (by simp)
  refine peel_all [30, 52, 87, 100, 157, 175, 183, 206, 219, 230, 235, 242] 0x4084008004000008080002000000000000010008000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008004000008080002000000000000020008000000010000040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084008004000008080002000000000000020008000000010000040000000 (by simp)
  refine peel_all [30, 52, 87, 101, 157, 175, 183, 206, 219, 230, 235, 242] 0x4084008004000008080002000000000000020008000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
