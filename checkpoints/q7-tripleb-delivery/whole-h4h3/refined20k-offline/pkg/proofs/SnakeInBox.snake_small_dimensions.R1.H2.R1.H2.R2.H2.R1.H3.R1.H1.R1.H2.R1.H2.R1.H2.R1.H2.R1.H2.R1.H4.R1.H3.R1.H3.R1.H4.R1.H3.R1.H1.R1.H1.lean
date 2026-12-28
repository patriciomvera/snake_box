import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a66d4d8)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1508f0)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15269d28e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145683504)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x10aa13) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x185703604)) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d239c64869)) (.fork (leaf 0x10f1a5) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846e8d1)) (.fork (leaf 0x110197) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f45682d) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x142854)) (leaf 0x17a2d459895)) (.fork (leaf 0xc21742681d) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f879) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17aeee2a4)) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a6ad292)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1151dd)) (.fork (leaf 0x16a2644a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21d439865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd619431823) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63746d89b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2bf)) (leaf 0x1da374668cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15229c52889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x168eca29a)) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10c159) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 48 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1418d2)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x176ee62a2)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1566a5290)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18c7112ae)) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x109151) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1656c3298)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722844c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 47 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14267d4f8)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x180efa2a8)) (leaf 0x1a232462889)) (.fork (leaf 0xda1942682d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15e6b5568)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1da2c45688d) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1468dc)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434831) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x16c6d129c)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc48831) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 41 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13b66f4dc)) (leaf 0x1762d459833)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x173ee02a0)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1546a128e)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x85))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62b45588b) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x146685508)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1021842e851) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14c868)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 42 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14167b4f4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e841) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17def42a6)) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15ceb2294)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1622b45282d) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14ce92522)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1d638c5586b)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14e86c)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x10114b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14227c4d897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13e675282)) (leaf 0x1e62dc59893)) (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x152874)) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b435865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee39c53867)) (.fork (leaf 0x15629451883) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x149862)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x6604c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1161ed)) (.fork (leaf 0x1d62bc5582b) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2b7)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d86a)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x106a0b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(start h 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x144681286)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1558fa)) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc35867) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14b8e6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2944682d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15069928c)) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432863) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x16f6d729e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e636c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0x122814))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 42 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 54 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13ae6e4da)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x172ede2a0)) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15369f28e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432863) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16224446889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x145e84506)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1568fc)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1626bd296)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0x420740c815))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 55 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 42 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x140e7a284)) (leaf 0x17a2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f841) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1538f6)) (leaf 0x1111c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15b6af292)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a25449815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14c69128a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0x10716f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722a453889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1696cb29a)) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822c4578a9) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 48 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13de74282)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1776e72a2)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1576a7290)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x5b036))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2b3)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x165ec4298)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 47 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(start h 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e4fa)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x181efc2a8)) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a29451825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15eeb656a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14f69752c)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14f8ee)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1d239462865)) (.fork (leaf 0x1be27c4d897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b454831) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 49 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13be704de)) (leaf 0x16a2cc51833)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43d875) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1518f2)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1488e0)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x87))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1448d8)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c821) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1646c1580)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644a889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x141e7c4f6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043c841) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x154878)) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15deb4294)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x109147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x16b6cf29c)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e63ac71863)) (.fork (leaf 0x1be2844f897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1e638c69873)) (.fork (leaf 0x1822c457831) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 49 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 53 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13f677282)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x179eec2a4)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b435865) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1596ab292)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b432845) (leaf 0x73066))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10e1dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2bb)) (leaf 0x1d636c6588b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1686c929a)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 57 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x144e82502)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d857) (leaf 0x1101f7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x184f02602)) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x160eba572)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xb214424809) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14785e)) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1706d929e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235469855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459893) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 60 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 50 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13ae6e280)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea35469855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1726dd2a0)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61b43582b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x152e9e28e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x145e84286)) (leaf 0x1722dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15687c)) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x161ebc576)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846c8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 55 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1428d4)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f861) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x153876)) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15aeae292)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda19422825) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xba56d236))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2b45582d) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14be9051e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63746d85b)) (.fork (leaf 0x10e18d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x63e)) (leaf 0x1ba3346584d)) (.fork (leaf 0x10416f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1622a453889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x168eca592)) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc56831) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(finish h)⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 52 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13d673282)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x176ee65ca)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x156ea6290)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x5a034))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x18ff1862e)) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1656c3584)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 47 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x142e7e284)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1816fb2a8)) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x15eeb6294)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678af)) (.fork (leaf 0x1da2c45682d) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x16ced229c)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17e27c4d897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c457831) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13be70280)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ba35462895)) (.fork (leaf 0x104a07) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x151872)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x148860)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x144858)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842c851) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x15787e)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239454869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14c8e8)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33827) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x141e7c284)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e6f52a6)) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15d6b3564)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0x10c16f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14e8ec)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17e2844f89b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c457891) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13ee76282)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1528f4)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1498e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x6a054))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1181ed)) (.fork (leaf 0x1d62ec558a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c619c32863) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2b9)) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x167ec829a)) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(start h 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x144e82286)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xbe16c2b84f) (leaf 0x3ec3f87c0f71cc3585b076))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x184f022aa)) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1606b9296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0x19222424809))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc33837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd219431845) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2b45588b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x16fed829e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235469895)) (.fork (leaf 0xf61cc3583b) (leaf 0x122894))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 50 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 54 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13b66f280)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1736df2a0)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x153ea028e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xca18c22825) (leaf 0x5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x146685286)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842e859) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1887092ac)) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1626bd578)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c31827) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 42 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14167b284)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17d6f32a6)) (leaf 0x1151c7)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14a8e4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11518d) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1696cb594)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 58 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13de744e6)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1776e75cc)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14e29451883) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x157ea8290)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x5d03a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2b5)) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x165ec4586)) (leaf 0x118a2f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 47 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1438d6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15587a)) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14b866)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x14fe9828c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da374668c5)) (.fork (leaf 0xee1d439833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x16eed629e)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4b88f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b448831) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 54 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141852)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1766e55c8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x155ea4290)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x4e01c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x147e88288)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x10218428821) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18bf102ae)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x164ec2298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 56 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 47 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14267d284)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x20220438861) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1548f8)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15e6b5294)) (leaf 0x1161bd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2c45682d) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14685c)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x110a1f))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722c454889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x16bed029c)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457891) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 49 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13f6774ec)) (leaf 0x1722d459895)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043f87d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a6ed2a4)) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1ac3284d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16629c51883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x159eac556)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432825) (leaf 0x79072))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec5582b) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14585a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2bd)) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1161a7) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1686c9590)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x120890))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 57 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 48 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 52 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0x112a23))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1616bb296)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846f8d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2b44682d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1478de)) (leaf 0x1f22e45a839)) (.fork (leaf 0xda19431845) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3746688d)) (.fork (leaf 0xea1cc31833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x150870)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x38447108e351c8a392c72b40d581aa38c471d8e4281db38ec0768e451cb2002c73641e1813e3ad2050cec71d8a07840508eb683c302f47438107021e03de04f8eb2817b03dc0f080eb1cb202f40768e4683c339a40758e4b1ca903ae05e8e3b1c8502fe0588e2c817b02c406a8e32816303ac0f081e3017a02fc0ef80b083c701d46ff41e183a2383a0efcdcd0cf2373a003cf79000e3dea0eecfb3000a3ed20eccfc112be3f0a0ebcc9120fa2aec83f41d5a1d2063487541d3993e446c2d5911881df450c04e91448013452c004914c81db035471a80ef03a202d470940d581da074c03a80d483a7074470840759bf2324c6fd8075191d027e754809f192e1e7c75540c19f4e030464e82a91f49074670480851c15073e04580930111073600082cd04fe09d20e5c83919250726096887302a501de3e680770fa104b643b887b025906de1a68347011106d6825904d02ee294464d41638362058a062c367018906ce5b98d4b16f506b62cc8c9e807b0ebc01e83b483472b4c56a80868343228c647803701a1067e4a88957010d067627184e50111066605380ab00f9019664886ff00ca1bea0cad0c91666432a0c8ca4d14a6022a0c7c18f08aa327a0c7cb7115c632720c6c533171a32620c5c4e5020612ca0c4c131026d061e64e829b09c6136c66b84d482bb0d5c0ae4185a246175c89241838faa34ac3e9417f95c22b7c043417d9dc23bda0bdc223192d026687f8099220105e6674822282ef412c1e2904c82eb0d5c2cc41738efa2dda0b8d01d2065025e84580972119057e894815e82c334242cd409b813644d20afc09b2265056e0ad8c9a82bb16a42cb415b872a33dc1cb4159a192139c865409ba25a026c89741578efa2df20aac7cd1a8e1f3a0a9c9b7137232aa0a8c91d1939053e48989a6829b089464b414b8442325a0a4cb8b0efa2ecc4a08b74828f08ac64b41458b2e327a0a0c2cb058a01f203ac0750d52326a09bc22b19da089209ac3c3077e0222099c871025b26ec4da808a825732542e5808303bd04a62e58592824f164c092c37106de01f2091cc8f084a01c4067412186ca0d8c03e411f86660ce4044411da2a6458a05dc0bb1f25046e05d8f90823302ec7c7411581763e3202dc05b1d4d043e02d8ea4821b016c751410b80b63a82084c05b1d3d02960528e98820f029474b40ff814a3a5207ec0a51d2503e60528e90816702cc73d40f7816639e207ac0b31ced03ce0598e7481e302cc73940ef8186388a076c0c31c4103ae0618e1e81b3030c70e40d580b2380205ec0bd1be1034e05e8dee817f02fc6f140c7817e3782058cdd3018e02c46e240cd818e3702065cc8d123d032664582aa818b0dac03e40c19f4a24747d340bb9f0e00047c440b980e201aa042c085192902ce73780911ce102967468e8f01471d6c64a811b1939028673e8cd31cfd027e75481411d55016e74d80951d39002e0058e4b1cb5002e064805b0186389405a8e170182381c05e8df70146028405280b30172027c005916122be361a005c00b1b29027e04f8da2817302e46d640b3816636ea052c0a51b9502860508dda814702ec6f4405b818602d402c80bd017e38dc71c8e291c46384c70a8e0b1c0637c46f180c50162028c6e18dc51b7e36cc02d8db0818b374c0628dce819338ec72440c7818e36bc0468db0818f028c6d940c58de23242061ce190126386a05ac0590182381202cc0c3018a02d405880a31baa375c6e78dc31b8a36fc6d980591b61031605f8de4818702f46f940c1818202fc05d8de6818302f46fa40bf9bba000c6ef40bd9bd6023c6f640bb814202d46ec40a1814a02846e440a5816602946dc40b3817202cc6d540b9817202ec8af915d1b0902ee0058d928173027c6d040b5814202c46e340a1814a02846db40a5816602946d440b3816602d48ae915b1b0502d60058d908167027c6cf40b18142028c6da40a1814a02846d340a5814a02c48ad91591b0102c60058d8e814b027c6ce40a38142369405180a522ae45546be40a58016362a051c09f1b31028605080a322b2455c6bf40a380163632050cd9b013f322c6cb400b990e3622004c0091a4e002a04ec0091a4a002a04dc0091a46002a04cc0091a42002a04bc0091a26002a003c00919e6002a002c0051976001a04ac0051972001a049c005196e001a001c005196a001a000c0011966000a048c0011962000a047c001195e000a046c001195a000a045cc8d1912329a044cc8b190e3292043cc89191a328a03ecc871916328203dc92b000d01e6472800280ef1d8c003406f8e4a000a034c7210005019e38e800280cb1b1400340638d36000a030c6970005017e344800680bb19f4003405b8c96000a02cc6490005015e00386470009015600386450009014e003864300090146003863f0009013e003863d00090136001863b0001012e00186390001012600186370001011e00186350001011600186310001010e3098008808315b4004403f8582001201ec2b3000900ee13880008067049c002402f82460012014c0f90001009e04e8004804b0264002402380ba0012010c05b0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x326a068cc8f01a209ac64c41ff991e02ac119802b0445018e0fd8eb680c3018c03081fe82b7099420a824281d3056c0748088811b1b7c338808c82af1b6c36f808681df2e2c0ab40b1976619dc4d3407f853e08ba036c07f00d901d671d80b0807303bc01c807484df3f647f6415b993601cc1e1815a83373b6c0cd8edc8427412c1ea904c80630224137803102d9029664e80a519f6084a14ad0ad217d0a4e76d87f11db906468258191209906ee0dc81bb00f90a4676d87e91db90a3e7ca828f1f2d09ae837826b20e107a67ca81e91f2d0a36270828c81cb3cbc43c8f3081bf397c72e80df01ca0222112d04320ad01b60368224851b137c654428b97161df45d68b7485073c347914205992e052c66e820485031e6405a427b982e16c464d40ad8472172c64a40a9815202b403e4275837a09d20b6c16719a205b2074cc9b050e0efc11340e781d2039c654413b827601f213ccc9f08e22b8c64e42778f222ecc5b84275815e08b20fcc45f03f109ce64f85cb0472070c0e0807c832f064c0cb81348227044c115427188de11b403e426f8326065c044426d99320a24298821c845b091411981310459080636c820084d710ac54c8c9a84d3244c000426792ba29ea132c2651522109c64d4265952a32620f4c28d1202326206bcc8f01ae331c11041d99faa3fa2069cfd51fdd02ee06980ba83ab3cd47a540b981723c7a0e9cf091e3d07467848f24813f027c77b407180e23b4a08ecebb1da504260388ecc81f33aec76640f181e2076479b40f18172075479040b98172074478540b9813e047477c409f811e0424771408f80e203e47674013811e004c09080b880e303c404f8ebc80d7023c0538071037601aa0e7c34d138627341a381ce82371fa40d481e8823331b445640c788820ab2058c0b11ca2031c08d8e6481e302c407881191ca5026604c81d283af075c0e94263a18a435a130d0c721a9097e86290d484bb429485a425ba14a42ca12cd06b0219095e823905c84ab412482d4253a08e416a128d01d2069093e7fb900a849b3fdc806424b81823f82003cf57000d07be7968f428017002c77741e780163bb2058c1e7016238ba0f3ce2b1c81002689c8008821f44dc0044107a27244fa07bd137227d02f605e8ed6819b02f476a400b817a002c76c40bf819a3afa05ec1e701ee043c08380bf017a3a220f3c0cd1d85077e0668ec0801344ec004409ba256026a0e9d11503a5077688881ee8133439c04c41d7a1ca026208ad0e10229043683d810c821741e40854097a0ee025c0eb9084812f025c84940c19f46030207fcfa101fd03f67cf80fc81773e6c05d40079ed2001a079cf6701e503667b280d881a73d8406941d99e3a075678381d19dea047676f81099d9603e604f8eb881e3398c063409f8236027c08480f91d023984078409f813e3ab208dce4f023338ac71e40759b7e01d2077cdbd00e9002608c800901de4522004c00922a1046608e811901de451a08cc009229d026604c90fd03aa43ca04cc0992211045608a90fb03aa43c208ac099220d043608681d72111043604b90968217042c0eb90868217025c84a40c1821604340608fb0821b07747df410b83b23f3207fc0ff021603047d7410b83ba3ef207fc1d91f9503f607e80ff01823eb207fc1dd1f7503f60ec8fc8817702ec07e80c11f5503f60ee8fb8817707647e340078176001c0f38f76800f001c7c240f3823603cc0f38f7481e7001c7c140d9823203640f38f7281b3001c7c040d3822a034c0f38f7081a7001c7bf40cd819a043405f8e8501fd033604f8eb0818f031c08580fd01e63a0a063c09f1d5d01d606c81d100ea034c06380cd03bd0346838906f01a241bc213907081a32a4464d40cf9932323c01b80d1019e0bf466281b6824f327c2e2812683c3327c2e5812681f7412c82681b503c1035664e85c501a902460488459020203ea0aecc9f06ae16a40ae8ced0b3909260ae8c9e82c700d40b1424394fa34e45424241993e167467685968477166c64f42398b26327a11bc59d193d08c61c88c9a80030004475409d813a1842117c00104e908ae04880fa84530e4c64d42278732326a112c08f00d5035e06b8c8e8447033c647422181a2323a10ec2ff1931086e17e8c98842f136c64e421389b23272108c4d71939083e1838c98841b0c1464c420b912e325a103c595193d08161138c96840708a464b4137826e325a100c08f0d3d07fe37d8c9081eb1bfc64840eb9126325a05fc0f501d6399c71d8c911c96394471f80bf1c4e1b8c71440eb9c9603aa0feca7b1abe2a020fdcedb0fc63b720fcc46100f907d65d681f196f235845b841df83be3742075c0eb1ca9074e0e9912083df074c88f407580ea37f20e8c1d11c1907b67fc833b1ff507ae8258a3f209907a63f881b10116001404441e79eda02dc7b541e59e7e3c8c78d41e39ff226f47fd41e1949232aa076c8c3111d035615384da81872ecc0cf8b70816f231c64b8249192902d664b823302f502ce3cd879d010d029626a8c9c811b023432b403b8f2a1e340434029805200ec03e40a193c6277c043405b87820ef4654405994fe35a453d400b8142078402d80a5017a3a2c05980ed01aa002c02c80b5018639ac7368e3b03c6389c72e8df9016e323a0f1ce011c2a078c7148e5f1c161ba464841e39c46)) (q (ReplayFast.packedGroup 6 0x66405a4331951a252453e432fa09641341e583d319510c2e01b830a81c3038406e41f1807607c2196cf5301e50c7e64c8037063d0ca6017811e864f033c15f429d9dca072210ec29d04390c965ba8d7516e10bce09c8090818b0314179430d84863242182c11b1db90bc61b882f085bf400c18e4095812a0b7214ec30d043506ae825904d060a0f4c1e581aa819305f4787403d807a0ebc0a880c8842705f40e941dfa09641341098a5303bd08be801831d2055024e76d8edd02ce024c16f40d99e9e0362107c17d1e1e3c8a0e0c1c11931083614e822e83cf2b240f341c1841e3304106413398ce1b84558832482270704089412d825a04ca192ca8d12922a1a076c2af01d7230c0768d5101d50c8605781b106250b4605781b105a2324218fcc99083208720fbcf2f03ee3cc20aac0a302a9018e76480628627254c5588a8280c70424031426991ee09a2182c2130112412c1e7904c80c705f4031809e800323dc48a800085bf1fa43f8808a80bf3cbc79c405d80ba017c3e842cf8f660c4a128c9ad1a5a26c20eec9c30115057e0ee815e813f0c14167809e830b0b7c128417185be05c201cc2cf007102e6167830501710426167810881e30b3c18280f0811f0b3c0474075859e01d20bec30502f9002e182800b1dfe3c5a04dc1850135057e0c2815e863b0b7c80c431b860a3bf20e4c3051df5054e16f901a826707240998152846f327c11b8ceb040d08ae080822a862f2ad405841ef98ce0c5c0578215043e06c40f743178156029c1388c9e83df324464f85c5047207bc16843159562254c53f43138cee2ecc3e84311806e0c3e080830b8a620592183cc990a62086a163c2c71fc906160c28c9483cb3ca40f241f783ee3252089c10102250c1677881a91de50ab678d8f2705590c0e64f83690b960bbe64f82ef04710086010808886030a3c8604087929e255404342ff993e11740eacc9f0b9609220b9cb8b02e5050e3c881f48277050c09d408383aa02ea035c08306b201aa0f9cf2f03e63cc2159c1f71e063cc478682b285fb040c0b4425984b20b3e71381b11c5106a60d482cf192d0bee33b8ab5136505d62e5817485f3172c1ab810c85ef2a3417ac0a104850bce03e82f181060eba177cd1903590bb65bc8d6716ed09ae015826a83bf0f3c52681de85d73fe40db8ffa84bb036479c8f4e8463055c1684117820212ba013c231004e089a048c1170121036612e80d88177097405d40f384ba03ca003c25d000d0ba62d48455096d077e0ef8088813b169c04e42e7824a0512071cbb301c507be1ad89e51935012602680490cee07ba072c0e5192501de33b88c300ed0b967fc89cd1ff50b8e79d8f0303a500ce01984b684bb3d7411e8f5a817b097405e82e11da102f605e8ee885c33b6c76e8ce71d910b7e808900f06b6279464d42dd8e161c4404542cf9012324a157c6d90dba021a150cb7b1a922dc20bccc97015e08cc0a6cc9702f205320f7c03b0f9907a60f78f271e35043612d85a9048103f608681e881b3036407e40bf817e3ba212ec0bd1dd507a6157825c81ff0abc85840c181fe07a40608fe2851b03fc7ef428181fe3f7207dc177193606443f787eb01f508f611e8c8e8097012c1674045808e01144ae828c84eb1e4414042018bfa09d2056cc9f101202b2009c8050d460802006c00d002501fe236807e8297052c64b41cd88ae0d9c15081cc823b041408e42db92ba256c04342d9993e17ec103410ba0ce042a16bc6770f990ac629484df096d096e231846500f9068e0d181b281a3034412d4195832a327204fc08f013e05f40cd8ec8812f414c1589065012d0b5600e801b01be323a168c953156229ea167c1a311ee0002164c1e319310b1e7fc8d051ff50b0e4f282c2858b0164161c35719350b0664f82071a1a08ea15fcab10cee26aa15ec6e70dca05fa15dc60118d6325a15cc79b15c22dc215bc941031a2dea13dc27b1925044664e84e50222029215ac139027a01f2146cbad01c700ec5b840dd851a0374071819c85673c8c79c427d95623242101c9eb13de021a03fc36304fa0b1403f414b8406332c0a542a99e5e0aa479841ab835606bc654428f855e42ba114cc9b050e06fa111c3b519f20eca0dfcc9b044e331c11440ef975a252407741b18dc632420d4c1bf192900961118025044104a664f81bd0251059e76d8edd035206c4044402f82ca00bc0b340f58cee03d201fc03f0111092e4a9824a84d704f40b242599c9601d2125cab10dc229ea0efc095011503460688258812f034404b4105820a077a05dc1e9017503f60f480fc81ff07a407f40cd83d2092a05fc105019901c608280be807300e40828070817b041405e40b9820a00e405c41098072041408440f1807204140788f4a813f041401c809e811f041401c808e80eb041401c807483af09ac0eb409984d6026208ac26b02290976147825c84b70a3c12d410b81a2042a086c0d120da0432158c28f21410abe14790a281db03b464b42ad83ca3c0c78642a990fa21e4045415185520542155c6771772269a152cbad19390a8e16682d300f90a7e64b813901690a6e122820283db07b47f68fcf1fb10a5e2ff8c9e83cf2e0c5bd400b820a079c005819b1d91002e066800a851f426413c909a820b39f40828e7e84d72ecc87a40398072323a0f4c1e9051e) (ReplayFast.packedGroup 6 0x2ecc03d82be80b73b4414e40419936016c0df4019803a007c00c85a90081050e0de8142842f08fc1238ca8804308840128020842b2ecc4a98b748423327c2e2845502b908365d9833a8417325c64780ab193e327405382710b8a05720b0cc9f037a0582103cbb305ad079e4a481e682c3327c2e38160815f02bc64f846308ca066464741f383e600f2057c0af1936087c10a8c9f0b520b020fbcc99084a00dc13640af815e323a009c013042d02be0578c9100ef319c4a9820080bb01dc02e411b9dba3b6c7978f3103ee21f408d4003810607dc001412584b601f4092827f041907fe64c853100420a14199821a80070aa464a800303e602220fccc9f0b86327c2f881bd047502a64eb80a8838b071411541c783fe04820e1c07d03f208aa0a2cc9f0b5211540a2419d993a171c22a81108327325c15a80b482f32eac5b8404b92a2012a020c4550112067402041038efa070a03cc103032601e2029c05500a605e464840bf817e3b6c05e80711d6e339476e41a18342327a0b3c45d04f21154152817281ef02bc07b4161993e058411c406d86e2071c053806c8037007c00d81668303028c0c087d281c33f444b98fce81bb327410b8cd9042101061438040807f125c0818493037e009c01f40db81ba038406d819c84031b840f1cab100b1073e64f8369061d073615d820683872b240e141c997720bea0dbcc9d036e02220a7caa9029d05160a28c9e83872eb417641c185b60bd20c4cc97046606220cbc27905422eb422a8c9c8183325c11980c0804305b40178020826b04d40cb82fc828b171c0a241b7833a0a6410b4033806612ba0d4c17104a5021e558808700b106862e582e683171b8418a41879e7203ca0c2c27916e100c600b8015003200c20bec1e31fa1026e48983168013026c004410f851a3fc207bc1b104fa2a0a045c0f7021d017e2e582f0800b001402f405d80ba022a0bcce5f05ba39720b5c7e50fce32aa025cad3009505a603a80f882a7401c0934143992e04c414d40e79cbe039c72e4137a08a415a002cf1b192a0a4c00282e2820f0c1476d40c1856a04da003c0070181033600380cc8137026c08340f7813603da099c153030904be0a99030824f054c81740bf817e0c6a05ec0bd063503ce7aa80f282273b9c0e440cf819e327a086c10d193d03ae0758c9680032b34000404b93b209a2023c047009502ee11e88aa815b02b405d40f184b6033a01ece5f1cba00f406f40ed81e202ea067c5a9024208da065c9bb0cde26ca062c17d03a102b678180f081532a344a48a848087254c48d83168027004c0218133192101e60b58cbd02d1008e802831c8027010c6338c9f1932049c0218013178204bc0658531191e0c7c4af80230f22010a011cb711922324c64a8c990a620c7c169895f083200dc10d821d031607341b485c51782008c0d48803015a0c3c20183f300f2044c15180c500da054407640239926325464c8531063e257c20c8037043608740c581cd0b8a2f040a18cd70402044c05482a30046070c067812a828701dc0e782be81db06dc128407980ee19dc07681cf00f226b2067c0b70415008e64c8531043608f40d08025019e008c1288089161a061a097c04317821e4419e412780863244633824a8197115464f40c7827a0782059c23302720c42021c043193d02c60a880ca8087325c009804306d217f464a84550251025655880b08087004c64a80950086252454682bb04863242021cc9112922a3464b81bd04860c4c64781b108aa02d414f8042812b025464b8c95037a004c2e28c8f05de0dc41b782b501220cda021c13d0085025664b801317820aec647823312a60b4404a832306320704548830c812b32444a98c99191e00dc2988095005e1e640c78325031500160be80050566059a04ac2bf0486099406740859cbe397404a80de80870aec0934041896e33442584013993e004c648402984f2050a009c04118ce325464e80130082010c0148c9306d225245e082b90f22050c13c8adf025203b2021c04100523274649804315be2b8464f85fd052e1e440768c90808700a414b80410026050c64e40418052325464b8041193e325c0de8302808317f464f4029802632740148c6706620af40a1402980262a3464b8029193e0aec64a85cb037a0bbc1b8836f056a323c05a8321192100f600282dc8053004c4a48a8d04863242009cc95193232746498bc1193e172c0bc82e506d2323c01b84190a620c3c183831f043a01044af82d3059a00a402182bb07e6158415c8569018e00f40428c91002609dc56f80b3055e03aa089c12f022500a664f8369060609cc0e18028861f327c0de85fd05dd0b960bc8c67049632420bccc9f192a325c0de81790bfa0c0a0bccc9f192a325c0de85cb1932323c01b823302f20aec177837106de0ad4187417982f22f041724179993e325464b8799064e17f40bc8c8e864f1e6464f8c95192e06f42e58c99064e0aec177836f191e00dc119830f861e0cda149cf1b1e720b8c14982a8864f1e6464b8c99178214c46478037046600bc1938c99006e14c410e8a9112a60c32193c2d112a60c346488265064d0cf6633833b92a60c9207fc0ff21810b964a98c9d16e22b7c5708231192105d60de817483bb3fe47fd82e503b90aae01d891505550a4e149817c861708cc1854337992e))) (q (q (ReplayFast.packedGroup 6 0x8dc4a480c303ea06cc3c6803d06ae325411b80bf1932018c06181f50f1a252402282f7051606cc0c687990b9602041ab85a9027608cc2e581bd00d6043412482ef01b60044055802b04d617c4060816d005e121c11f8089035e010201ec095035624544b581570629006e06480e900360a4401e406384223272029cec902d2018c02980f480ab0154148820e81bb327406f80e70a7e037207bc2bb193d02fe64a8c99017e2a344a48c6918ce327c0de85cb05de02441b8836f01ee064a05fcc9b18d2325464f85a902e9003664f8205032600341b281db05dd000e1178003004501d60d881e319210156725807500aa3242043c157010d002e05f800a81fb0744005405b80b60742075c1a703a102f63c6819f0555022e11280bc8013097c085830101f60714075808b18d20022079c3630399030e13c8c9f037a075205ec10b207e03f404b80ff0179008e0698022817b429c04dc127026a03ec00480eb038a04540ac90b70529000656480c3033e000401d4003803a005c001408f8f1a026c01d4039820a00e405e82ad1e36023c0e980f30236061a097c12f045e057c0d68098826705dc099415f82ee036204cc0d102160262098c1ad026103fe07f826301f600240758189038904c608581d7001102661808131013207140af41d786020714075405b820a016c0ae41a7843e069c1154115a1a6045204cd0d101310716868811482e33f6c0f940fba1b203ea08ec171023904ce099825481d303a40f240c98192079204fc1c5013d03c60788c9e81b7036c64f41b983720bca0e2c1c5007300e40ae41d381d23c8a062c11b010502b6041811b0159027e06281fb02363adc04f41ad82ee04da00ad03f002a08ba01ac339006a02ba0cac79916e106260ac819482ab19dc0aa415d820a086a018c031193d050e23b847d04d500c64a98031192e050c2fe82bb02ba32445588059036206241228c94828700c464b8233028632520aec15d0062325c0d680ab014e096a0d6c031192e06241228c9482bb00c464b8c9b02ba172c64a4103970a040a04fc09f04b9036e2f385a70359035e06d80d6839f036c1104115a1b204520bcc95302f107362d48463039906ee36f8266836b02440a2419b82ae07f20c7c33508420c220c5c6db045105f63be820c82d70d7c162405b8336016a0afc0eb0011013e81f804f045d00e60cd8038826b098c0988159216d049e856812682273b440894131851e0982093c28f218504768218256821f410c82c400b801607a207dd10d03ad0266886809881d744340af40d581aa325a04fc0e9013d027609c809c810b049c04240e9823a06ea01cc039053903660b88254815f14c40e94031992a036464f81bd006217ec057822d191d036664880d58f22319c0754079836a087407d4031992a043c06c80311922319c3c28c9f037a172c0e78077031e326a018cc8f021e327c64a85cb039e319c09880d9175606f41198031192204d403b818b1936035413281d50b5232640748279056e01e209ac36906ae01dc64d40d9993e043c64e80d90bfa324403b8211193503666478c95193a327c08781bd01b1043e6338c910dc208d207dc16b01f503560988233026902167f2810f02a5020604083c30445015e64e845501a9015679181bb03ee032200fc017010a007600f801d048d013e027805103b9005e02a805703b9005600a8017048d054e0a9817d0479042672f8108826b326c1ab8425006e14c41138031026907de00d803c83df326401b8425051207dc67f830681b307bc11640c5818a0362011c023205508ae768822a84273c6c11c418f92a62eac0c781d481e70324079412f85be04ba079cf1b1e46084c0794127821e049a11ecfd9047908e60648238847b07cc11e42139e06084a08bc465022d089e64d82890b52089a126c25b096d092e13c87990a222dc20f6c18d0a4206ca093c15303da049a11ccf2301b1074e144830881d7325c37080ea83873f640e940d39fb6034a083c9e5047103d60e1821305aa041a02ecc910cee017407a424785d60b2210dc11d04363ada10fcec9043d08f60a98127058e3fb211dcc9f0b96073a11bc1bd05fd047608e829d02260b8407c4235992e1e4407540d99e06036478d82128457066c14e4229955227bc53d407580ea0a7408982e102d1087e0d38ed10226086c75b8168838b06ec06481fb1d6d001e0e280bd03d20ab40034039834e00e2093d009024d04be804812e8267402409941c9851a07220f9c28d1fe5076614081c883a70a047f940f39e7603ca06ccf3b01b102fe05f8f1083a302fc789400b817e002a05ec0bd1e25071605e800a813f027c0e841c3813e074a0ddc09f1e1d047612c811c820b0964082407580ea047203ec2b500f904960a081248287050c64b409d88ca0712032c42301390176032805c83572ecc15f414d84660532003c32d000d069e03a8104834b06ac0d281a7065d04ee64d83bf045103b609d81c281cb020c07680e503e502461618c9e80470b7c01182c703b101f60dd809100f908768258a492099026e0cf809a811b1e544ae808c829b04fc0a6409592a6025203dc95300f5086e76481fb00b5018e03181d281bb327414c84e301b9027611a85e70a6a02720e4c24d049e0b1c7f840f581ea32420dfc91b039103e612c80f8800b001406c407b812a) (ReplayFast.packedGroup 6 0x9341858035007d005664e820b028a115417482b100fe0d9427081410182063c10b400d993e06f407b80f303320032009c5310512048c0a080af0666047c010824b00650016002802a802314c464f8065006e08cc2d482890022010c6484011993a082c22a82e903f2035a007c001001e084464e400f801600046488c9500062eb40358c9f0b960d5c01e80c3001e0204165802d084a08cc298813d03de02bc4a481730651003e64f8357037a172c17780f700d600f4055801101860254558867702f224543c680bd0462030405b8060801308cc01b81230325001e03981c7004d001605380ab01e100060188c95000203dc64880070005000664d8001000a002c64889d7009608343c682308003324464a80030062000407b80068003000c29880370466324464f8c950b96326c002800b0001001e00780b3007100064a98ab102fa083402c87990f2a1e3436d815702ca028400080470956126c24481510025001678d8f4700623b2400b8eb700e203e40898007000a3c0c1414007802e000c0598c95000e03dc01c40078062002c64d8015002e324472589531c762ab47a38eb700e23b2407c8113000e0744156832d0392000c01b823313ae07ac85390210376006c054818b04863f44132823d004a08840048bb312a6010c0bf819503fd002600480231e0600ba00bcc951936000c0188c91001e03dc00d8c9b002a002c64880310006325400780f7193e179c2f880370466172c3be89d712a62ecc33b82150316065c5b887b3002e060c0a780690461002664e90b902b20022007c233193e172c0de82ef00720dc41b7800f003d00567a38015007600c47a3800b1936324400a801d01ee006201dceb71e3600c4764815d01f2001478182828073327c2e581bd05de0dbc01c401983f63b244a98ab102ba016471d821300321bac7258108803b000c1198c9f192a172c0de82ef06de0dc4018801d0156007c0cc40398332007200ac233002a02ac64f8c95037a029c01880031936324400d80f704b6078405985cb05de0dbc00fc77d006e14c415a807d0202027464e816f01462eb43f181828037254c03a401796e22dd43d987c303060234051806902fe070464e80a504ca073a00ace3b193e32542e581bd002a03dc177836f003900566488c9b1562002c4a980590db61b7c01886771766000c7258f4702ba04140038ec900b60ab419681c9193e32542e59037037a4084298801f0be2179c00d8799041204e409e824b042a2dc40d0817f193a42e400a8125054e04ac036805f03020cac3d98057002e124c0b1401b806e2ac44a980590db61b7c5d98f4702ba04140038ec900b60ab419681c9214e417c0a380b700323adc0b68f03034a06a4068802f02e2054c112810b0136025c81f80231fa20bdc026804900d207c200ac159206e429c82f8fe50356038400d8014805f3c6c0298c951d920314072401f993e06f413a817b053e0614063401b80a2006a00ecc9f037a172c0c9837105dd002682f80d9026e002200cc77d059e085200ad0a702b240dc810905f010a09bc08e8015001303440044015a06e408464d8225021e00540ef400b993e117464f85fb0006002c0598c95037a053405581e08017327c2fd8031027e2ecc64a81bd029a04a40a580a7015632441b780b702aa03b2001c0bf0006002c64d8c9912920804648400b993e325400c85cb037a007c04882ef0bce17c400e80310006326c4ef89e3007632644a490371e8e408405f8fcf20be3b240a48bb301c6085475b8185170e09042d08f030016033478d802f1922021c57080691c7642e40ce8183040e03e406e88d31c9600e4020809f00f2076411e80230352022a017c031017e000c64d8019192a007400f85cb0122277c4f1803b193225245d98185048209ec10a8b870292038c0178c99017e2524071800319362b840438c90805f3244043867700f60afc04a806900ce01bc3e680b111a622ec490812d023202ec0e5401f993225240018c9b151a02fc1218c90803b32540018c9b017e326422e81bd0b9617ec0838a8d19222524121401ba04208f400d811d0131006e810823d04de408464d8225021e013c0c84019993202fc00180451935005e08881b68007005c64a8003017e00a464c401784223272001cc9500c63d1c01780bf1f9e326482f80311d9225245d680171d6e00740f390a71922392c556821f02d202a471d90231e3601540028019216e000c0188c99017e00bc0318c95002e2eb44a48c911f9e3d1c75b8ec91c9605a410f8aad1c763c6c02a800501a6246c0df80cb136a0aa40418f0300a5000e0188eb70466327c0de800301124322001cec902d2087c075801b065a070c07e80cd03b204bc00f80028057327c0de80b5053e092c09e80ce80332ab41198949193e06f40da8145037200640ad81bb03fa0d8c1b2819902421b6c15a802b02fe07b4010408980d607540a1803c803b327c0de85a90bf6117416c814d192206c4556816a802f252464f81bd0b520a2c0b380ef05b22b7c570809101123242001c1c31d9208f40978133003a005c068809304be02e407d800302610226556819a80c7084464e4045955224fc54689d7150900be031802f193202fc64a8029993e06f411b802903a900be0178c9080833b2402980ac807b0be464f402f993e018c64a80bf1932)) (q (ReplayFast.packedGroup 3 0x411d8c94800300041088002800332740008c6700063254002802903dd00160188c9d175a00043c88c9111861b8403d8ab100b9000e0008c9b00ee3242000cc9f0006000464a8007193a082c00280f702c211b40de8008800b002c002820d00160004002800f19222ab43ca878d040600340f78949170607f436d81a2801b023c4a9818a800f0014005800f000232540018103175a02cc00681e703de010c64840058006002c0008c95001e327c2d48289037a00dc0328531022e00440068015193e00446488aad175a07bc4a485a9051214c408b80370466109414580a9000e001400980a7036202ac10c8141058a) (ReplayFast.packedGroup 0 0xc93191e000406a8c908003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080008008000004080001000000000000020008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080008008000004080001000000000000020008000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080008008000004080001000000000000020008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 156, 175, 182, 207, 219, 235, 242] 0x4080008008000004080001000000000000020008000000010200040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
