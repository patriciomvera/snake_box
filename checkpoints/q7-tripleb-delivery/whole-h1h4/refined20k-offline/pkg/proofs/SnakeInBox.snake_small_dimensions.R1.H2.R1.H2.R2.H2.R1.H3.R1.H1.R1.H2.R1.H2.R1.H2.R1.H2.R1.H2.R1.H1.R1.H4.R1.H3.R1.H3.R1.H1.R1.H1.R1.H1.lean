import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd4da2342)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12a824)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11a62d26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x79072)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc658523e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b8c6)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x109e0c416)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf1ddc3b6)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x121e3c272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe5dc4250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12fe5827a)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee5d53a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11e635270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11161b434)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x12be50278)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12681c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149862))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf5de4258)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x125643484)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x116e2626c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c64869)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x106605262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xed5d33a4)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb7d68236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef3dc)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xdcdb224a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x4e01c)) (.fork (leaf 0x1ba2744d895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf3de0258)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13a844)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe6dc638a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1de2bc558a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11562326a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x130830)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13e84c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbcd722e2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11fe3846e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c124e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16228448889) (leaf 0x142854))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf7de825a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126645488)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe9dcc252)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11a804)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11862926c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x123816)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1346614c0)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 33 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3344)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6d66234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc758723e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x128e4a276)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a452889) (leaf 0x175ee42a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10a60d418)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c828)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbfd782ee)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe65c5388)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x15787e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x130e5a27a)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132834)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbbd702de)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c436)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b45588b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10d613266)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x6604c)) (.fork (leaf 0x17a2744a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d8aa)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44486)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1298a2)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x133e604be)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeddd43a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb8d6a236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1388c0)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120810)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13c848)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1338b6)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11e80c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x124e42274)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c738c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13683c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12589a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xda1ac32863)) (.fork (leaf 0x1622a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023f478881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x128820)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfedf63ea)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x73066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf8dea25a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xeadce252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb4d62234)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13783e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x103e003fe)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd45a1246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd55a3246)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105603262)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12a8a4)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb6565234)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11ae2e26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12e8ac)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc6d8623e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x128649276)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a452889) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x85)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf25dd256)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbf57723a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12263d272)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe65c5250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1de2fc588af) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114621440)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13065927a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10760740c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba56d236)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe35bf37c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x111e1c268)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xca58d240)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x12c651278)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12422)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5d03a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12d82a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc357f23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x129822)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb255d2b8)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762726c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c54869)) (.fork (leaf 0x19626c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106605408)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeddd4254)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb8569236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x138840)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f55e8))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf025c)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc8589310)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x109147) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133836)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf45e1258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a8c4)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe75c7250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x115623444)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbd5732e4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c1380)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15222414809)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfedf625e)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x121812)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13d84a)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17a6ed5d8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x72064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf85e925a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc4d82302)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb4561234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x118e2a26c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e00260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123896)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15224444809) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xed5d3254)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11b806)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11be3026e)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def45e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc758730c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12964b276)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x87)) (.fork (leaf 0x1422744d81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12c8a8)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc05792f0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12363f272)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe6dc6250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x114e22442)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13165b27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1328b4)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b8a6)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc037e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12d653278)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45582b) (leaf 0x179eec5d6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10d613424)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6a054)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf75e725a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126645274)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe95cb252)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb355f2bc)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13466127c)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 57 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x106e0640a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11de34270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x143856))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfc5f125c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120890)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5a034)) (.fork (leaf 0x17a2744d81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf55e3258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11e88c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643274)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc8250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1025fd260)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13365f27c)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2023c470881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xff5f725e)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcd593242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee5da))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7506a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf95eb25a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x11f88e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13b846)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xeb5cf252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb5563234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1378be)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f84e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ce37886f3119910c6435886d119910be33f86e0884f0d1c4868348884722e43ae89650ead074e5a081d3168510860aa83af033d1076371895f0dc10f8e1f188b6883722c443885e288331c9c0e84099813222c423788b8882b0c8c19482b51181104e0f683f50cf61ba2045c08b08ba22da205c8bb06860d2c037836303d506ee3aa81bb0eb5102645888730bc5101e460840590b62102201c5110af510063ae895d0eb50ff61fe865087ff22bc37886f30baa176c42a8851119a0ff62fd83fb8bf20fd21fcc8c1108d0fde3eb87d903a10fd637a86ef03d90fce43788c087e312f445443e18eca0f821f7c79b0f2a23321f1c3e30e7e0f863b481ec849722d41ec83e10496073a1f6c5110fb213c21f5c111022607aa1f4c86f11710f9e385870f03a10f8e45b873b037a1cfa1f0c8b511520f6417f81cf0416099a1eec2a3053e073a1ecc8a905fe0f5604380e087a722a417f808b01c10a26143828903d50f066b68d7c84c309845d343b984c22e921dbc26117450e7e1308ba0871b09845cf422d845a2ac21c4c22d155d0d4e1168aac86a308b4555434d845a2aa2117c22f15450cfe1178a9e867b08bc54e433b845e2a6a19cc22f153108c61188a7e863b08c453e4319846229ea18bc23114f10c561188a768627002c5374311850a285a184c28514290ba61428a1285c70a1450842c5847227c211fc23f13c10b0611f89de84a309444e942a784a2274211ac9c3054e08d44da42b9854e26c210ec21d0ce622ea15ac8bd10de1a143fc42af83f2114438a8446853304244554261973600045ce402391560414011810a847b22d4133802d04dd08ee4f489eb046f116c457423388da22e2118ca7303f629d2117ca95152e055e28b85191162055c45e422d954a07fc55340cd8922033445940f994be297451888f7146503be52380ef1491002e0058a59148e29240a2800b04c60a1452c80f9140e285c514800b050a08e452c80f914b628fc5208a311466289450a82af1405051650d88f5143903e65248a4713f223bc4fd400b856a03e41428a1904c6282c13089f7047e279c0a2822f046208cc11b822d001635ec6bc89768017002c4c2422d845a264a11bc23b133908ce11b89aa846308cc4dd422f845e272a0a2c23d13b103e61428263047208fc1288a2d145e286c50e8a17140e28244fc89fb13e627844e980f9046a08c44d989b5135e268c0a289a081f3270c4de89bf01f20a6215ac28504c608e45218a45146228cc1558a29142e2824157c9f113d223ac4f542ab946628c450d88f314390a9e153899f03e62682153c23113450a6626188aa850b28340fe8a0e84c708e413089f48473098c1428239046a08c44e289c7137e26cc4da89af134604f44d0428584a22752131c23f13c509861308251047a275a130c23f13c909464e68003139d08fe4ed81f913b908f61178239139108be119822f137108ce11b8233135108de11d8237133508ee11d823d1af235dc4ba423d8016260a11dc22d132108e61178235136d08be119822f134d08ce11b8233133108de11b82391aee35d44b942398016260211bc22d131d08d61178231134908be119822f132d08ce11982351aea35cc4b84235801625fa119c22d131908c61178995046208cc6b88d6f12d908ce005897a846308b44c4422f845e08c46b98d7112dd08c6005897c845f262c116c8a5130d002e450897880130024494800a84570024493800a84530024492800a84070024491800a8403002448c800a800f0024483800a800b001446e800683ff001446d800683fb001446c80068007001446b80068003000446a800283f70004469800283f30004468800283e70004467800283db229c45188c883d7229445088c683a3228c45388c4839f228445288c28387002c44f80088383002c44e8008837f1a5400341bd8d26001a0ddc691000d06e63478006835b1a3400341ab8cb6000a0cec6570005063632a8002831714ac00341898a4a001a0c3c523000d05f628f800682f71474003417989da000a0bbc47f000d05d623d800682df11e4003416188ee001a0afc475000d0576239800682b711c400341598886000a0a8c43b000d053621a8006829310cc00341478816000a0a2c407000504f620280028277001c20180048273001c20080048203001c1ff800481ff001c1fe800481d7001c1fd800481b3001c1fc80048167000c1fb80008163000c1fa8000815f000c1f98000815b000c1f880008157000c1f780008153000c1f68000814f0fa400440a587aa0022051c3d3001102861dc8008813f0c5c004409d8626002204dc23f0009024611e8004811f08ec002408d8472001203fc237000901f611a800480f708cc0024079845e001203ac1ff000101ce0b0800480e3057c002406f82ba0012036c15b000901ae0ac800480d304e40004067815e0012032c0ad0009014605580048087029c002403f80fe000201ec07d000100e603d8000806b01e4000403380ea0012018c073000900be0388004805b01bc002402b80da0012014c06b0009009e0348004804b019c002402380ca0012010c0290001007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e00080170005004600080150005003e00080130005003600080110005) (ReplayFast.packedGroup 6 0x22ea166c2cd116d0b4616888b684cf0b5c45b408183f2020206fc0df115103a607488a881c3038445440e381c622a2073c0e7115107ce13388b4806f07cc01b426584ca22d2120c0050481152e1a588ba86830d0445d4347868e22ea1a2c34511750d261a488ba86bb0d7445e435b86b622f21acc3591179058e0ff81628777080c1dd4197832e22b20c8c191115901de00180768327064c4564195832a22b21c7c38f117d15260fd84f08393072445841cb839622c20e3c1c7116107360e688b084df09bc45a426d84da22d2134c269116908ae11588968a8f1b4c45a45458eb622e22a1c7551171150642188c08a7f211c46040098012226a29bc83f118114d630b88b28a53175445744cd908a2302265c8411181041e08388aa820b04144554401880222e2223c1f9088d132626488aa86df132c45543698c3222ca18cc4cd11550ba630788b284a30da41b788ca809f013c45640bb863202ec5338a6914be297407c82e90176299c07c8a5d14be29a426a88ab1492293451b82511436033450e42e9915204645238a4d146e09440a2ca1b0186287205dc52905d22924523814505d2291c29a85290176094451c8a1f05c6140c11d82c1054e145c15c89ad11c626ba29ac2e9148e14a44548a33146e02ec1284145946228dc0a282508177286c05d8a1c890f31942438c668a6722cc308894d0c29063e0c788ac8a63095412d81ce818f032c06381ce88430c9c0e740338066009c210410b821622aa206c1f30d3e10a4206452f806207aa296c8bf12260e3a28bc51713810ba61748a50878b0f1469e452b878a34e2294c2e914a508ee11d89ec8a07140c4fe404b916a012c01982688a4f304c1458c148a4b2d042fb8b428a4731943b58c6680fb22d4133807d04d114861ee82f905e5147e2cb81b503da147600281ea8a372dfc0f88b7c8a332d3c5a88b4116862cd44828b2c897f304c37b8c148947178c458426b84d622d21d8c8a901c223c406f435790ea21bc45e822706b90c4e322860e8613125c30742c5905a0ec445e42ab916a09bc470826a851f08641674285843222da131c85510a2233211cc8bb10b6217c45b8219068508c63b38763119907d6458846b081107c632488b303e207d4458864f115508be28a857a845b0b6c3b588b681df0d5c45e40ed83e61032067cc13051e3052005c5190a3608b4117823f152608c418482c5001608e4131828514de29745388a1b055603b450e8a1b14be29744f489eb019e128c45440ed93e228240778a1d1436297c52e89f913f603b425f88aa81df285c5018a15145628fc0778a54858b0b14512831301f228ea184c31301f20c2451f8a57001629c228dc173157d14665698ac2863b05cc55e423f863a14641748a57047e0c24520451994da0ba45288a47149229ac52f88f914b90ba611f8a3d14760aac128c235144108fe11a82c5144d08d617485190a3608fc12885170469146e11d89ee8a33140c4ff4517937a10b44df45139716001c5c6445d979a00145e7444397b6110c5ed824f17b9110e45a86a117b90c3e22188ab19320c3c64d44439932117464d43a5874a110c45d8d01103a33fa1d2c8b5115a33fc1d28d00888733fc1cc8d00878b0f14699823d1a610f1645d84431a660f14698444388862302284cd5d0456357a188cd650012359a184c2c514560c442818263140d0b16184850904760b12284c503140508ee4f488af13d608ec04588a882e72acc4568ab502e622fa282c8b9177e1a1c5e0450393f202644fd450194ba297c27384e103d9106e45885150c7e106a27fc1ed03fa07aa27dc8c110b2211a27cc7a90f4a233227bc5d9115d0df666f837d19c113ce38c844f088d0a6e14d86f711690db666f836d19c113be27485fb086513b639c88b689d706dc465417b8af605ec2be44e98bfe180c1fa44e5853a0a4c0f544df918220fc4b18846878b0f1445d823d90ce22ba048c8b504de08f445d834b0686024426f44e387d6012407144df80de07aa26ec6230c4e22a4456804d01c5136e02688ac89a302e445544cf91760e5c1928342866b0d8c1b281ea86670cd419981ce898f1c0438381ec898b22dc33687990e26215c260415b915613340ad84c889870a2413444c18e7622da25eccdf0ffe33821ccc399117d12de0a08426896722ec1b28141068d12be45d836502820d220edcb4103b62d0a254c44f097510663948418894b1a8c0e8403b807622b2221cd311a66110c42e88b6894322d41fa81ed0cc21b5224dc8b30c821852248c8bd075a0e3a243c7790ee607b2241c435107d11fe3ac88b888fb2bbc582410d821a22aa23dc743116d11e6342882b08390e0e1c188ca88ef345c1018d18889722e4342886f0895043e45581f7021d11d608788aa846707b43348742821322ac47681088133026411988aa88e730dc6254471994a0804653446d9a8a11b2237c5ed116108a61148d5288db08a46a842d385a622da22ec7c51171116e267892d09a1087e10f8671117510fe437843e88ab120c223444b886a1d5221cc67b0eb90b5643d843885a70b4c48682d48723080c1c8444599be0d9c670439187220d7c1d383ba888734c41e58d3288831bac49786e8887f1a143aa443d8eea2332114cd4d0452353a21dc3ad117910e628a85e2886b1c8c21a443782ee07b221ac72103a1)) (q (ReplayFast.packedGroup 6 0x7b2329cb1f1669194622884468c9f10ac23c458388ae1d121f1c8b10a1617c42c14233916e0f8c1f08457046515561f081ed0cd21552326c8b70cda2194260464988ce111a31ec8b10a2a11ac43d84a2847b21a411e88b682c314a40b084f6817b02f405f81ce8437087410d88b68c730b141da86e08c6b22d41ce804d03e518ce0e8862d01d9185e1e18616832f22b40c888fb032d04de16283ad0dc104d609b8135119518c629e816d05d118be20880ec8c5b14ec29c81d08c5705ac0e7432186420c7c0e7426d84d2242c1364629916e11444328621916e19b42fc461f847a0f0c266461b86520c6c19588bb0c3321642654237846e22a230bc23d0995108619284208c2b010405f8167006d0f663138623115202f41ec4613916a01141e54611841e1532307c63d0c3a1572306c1e103ce1572304c1a1034a07aa1e5c8b504320e8c0f9428f916e08f442c88bb116e0f7417b828e847b08f41e588ba8c0f124c223430386061eb445b46038fa61f540e845ff8fa619fc2bc45fb8bf61e7418088b68bf71e8c45a421d843a19bc45a4211841e08442fcc8b70f3213022fac8b30a76127c17440e9915203a447480e28bdb0e54123838e8bd722a409685e9811203922f3ccc119a50e7e65a8c91073d16c66358c7c8b5b30fc62d45ab987e31522d4cc19185d169e1608c028b4b2fbc601451397de302222ec51308b9168e5a38b5c8b432d1c5b1459f89e22cc22cecb1b1661166e58d8b36869b0d34582417382e62b822c6cac715c1147e0b98ada8a372b1c56d45178a0a16ac63f4505888616a463644438886169c62b4443888616946204443871a168c618438d8676146c60d433b8582141460242c188860b0419d838d1761110e2218bf08583145c16085a116e9145e284859f16bd142627f859d169113fe278859b166513c6278858d163913c61a68517160d0d3619c834d15e10ce60b9833915b905ce18a81731591138e0b488ac853b006400b88a90172138a149c29d0df61bfc14984fe88ef16440d7851e88ab22cc29d8645092a183a226c5390f9e07ec28884fd09e10cfe391844d03f2119c22a4235846a0cfa153c235149a0a9c2848a64862b08d418a8477149d0f162d683c4874b0e942d845e58b5a16c22f1ccdd19dd178666d8cee8bbf337467645dd99b633b22edccbb1999176665d8cca8baf32241dc45d598c631e22e7cc6118f1172e6318c768b93318463b45c7986e31322e2cc0f1849170e6088c248b83304461345bf86a62fea130cb6904c116f65b582608b772cfc5a945b9967a2d4a2dbcb3f16a916d65888b268017002c57e438980162bea19fca4d062908d619f823514450cfe50f8a3886233554188431d9aaa356205dc0bb15c90ae605d8ae2801702ec0058ae6847f0ae456540bb8b6a0c741c4833f017608fc54845b585722b422d9c2b915990c466ab83108453352411443c59a5e0f122d8cd2d078914ae695852a8b5f34a429543a599fa0e922d6ccfb0749141e67c85068a0733dc283447199ea140a1dccc9707710ede64a83b6861f324c238830f193d11c62388caa8b5731a42d4cc530b4f30f42d2cc2d0b47305c28dcc010a0b110c5f6435397760d4a1a8cbb706a10cf65d9833c88bb2ebc19d4443871a110c22e8bad0a0a2f0a22ec45d17a1110e2218bde84c32dec130431796f20c5a171cb7705c5144e5b982c0871b16841c6851316e2146c5c045138a262e3a2d0cb5b0b3f2d142cecb2f0b372c642c6cb030a2f2bb41a6cad9067305cc562431594c60a9a0b9c50902e60d3419c8a8514c20c520b9c173156d14265258477943e28d211dc9af04750f064d6823a86230f0418885091ac50c461888d6a87830f0423b85091ac111de1888d68874b11dc68a83a51a1111de23b8d208a0f141c68983a51a0d141e23b8d1e8a07140c68883a51a09140e23b8d1c87730ee41878ca2877311c465743b7876e0c3c65043b788e232b21cfc39f061e32721cfc47119510d4e1a9839f0a0a2f2a1cfc45d17b10d4e2218be686a30d441a9850517910d4e22e8bd686a3110c5f2433d867a0d442828bc686a311745ea433d88862f8a19dc33b067a14145e2433d88ba2f4a19dc44317c10986130833b0a362e2219dc513172d0c5e1dc83170a362e1a18bc51317290b8e1db82e30a362e12171c51317250b061cf82c10a362e0a160c51317210ae615c835301762a2c19e42b982e62aea153c2a706a20cec18b8a86854f05cc55c423b85c6140c11d82c1054e0ae428b43318a0e22ba194c331117a0ca43e888ba8b17342c1628d0c8b131f5427e85488b0f323c17e8c8c87fb1f0c45c434b800e18741fe430991661914184428590b222ec42f885b050a0d2a11cc859047113ce0fc84f2896f22ec1b284b6840b0004106831f040912a6454848b0951105618d84148b0b230442c87d310810fb60fd83ec855f12741574109821204320ddc1bb1171109e21388ba86ab0d5445e45838bd622c22c0c5e7116115fe2eb88ae8afb176c457457b8bd222c2167c2cf116d15e6000865e8aeb080c41a456f8ff622f22b2c0050d31157e3fc88bc81cb039445444bb897622a225cc4b91151157630a88b28ab71844459448183fa12022aac741116d154e3ae88b88aa31d7c45c454f8e7a22da2a6c00104090d0e39f88b6840308043e542d78686) (q (ReplayFast.packedGroup 6 0x1f163018540854f0cb415340cd990a0eda064c70d1181031606280c9039d030e06180cd11511f0e455810b11ca04323d9c28d0bb11ec65f58bf282cf02dc0b386b28f5f12f445e47ad852e0a6c46547a786720d3423e81a915ad1e6e3cd88b90a4622da23ac8ab0216239c23a47a398de1e7637c8c81061d1e6e63282e118cd1b4600e801b14be297432f811d1152135445546c5917632f46618cd90bc6179411486c508da16bc36885028f2b1904455428185022ffa14dcc130536305214bcc1518260a5c3c8c4bf11691e366098915182916c62d8839e8f0f18fc29a46a5917e0e743c344a58d4a12923c3c53d071d1e163de842b0dc91e0e45587bd09911e0645982e9127614d23bfc11909c222a2350c57b128a160211ec23d115d194645e8365029e03ba073c0e71151093e1f386508263093c35088b482570d8409581310669023e04781ea8efb22c459585250e032cd45a54659915228cc38041db8a061b7c32c41d383b6074c465477b86aa01ec1ad42d585aa22c23bac8b303a212741744251822a045c12883ea8a332d4428c8b2b1669116e22d88aa86e70dcc465438399be33841be8382886f2d043008b4284d722d4135890904d105f60be857b086e11fa016c02d0062037a0a1c14311591dc605a80b7039d1cfe1b38385117a07ac404873e8d33216c34c404b80fa012c0f5476b98e633a46428cd7076e1d9e36f8cc68ec7189440b822a8ec322f41d783548ebf22f41d7835a86eb0dd43ff88bc8ebb127c24e81d08eb722dc10b82d0820f04144788106843b1ee42a1421b8436087445a42d1916e099c47482d08eb3018c14c4699916e1d6410c869911751d6645b82ff04cd1d5e32084a28eab016c08442378c46116425d408b811608da3a1c6b5000607aa39ac7351165130e45a824709851d0642d85288e7f000c0f6473d8132106a0e6c8591095072645881cd11da072239dc8b505fe18d215ac82b05691ce631682e88e6b18fc2fa47318f9a21bc42546279152189c456804701c51cb6456814303250cc631381908287050c19888ba8e572ffc60e8c1f097e2fac2d246779156042c084809500b60cd20dac8c10cee22e438e84cc8087038402180e2835f2ba457581af036a07aa38cc8b504320e540f9406d831e01b40c8470b88560c62383c115022e232a380c0f9062a06f452346b183fe07b22ebc8b710b61ac22c3c8270de61a2a1e2c8b3091e14ca1b4c48506d10f061e083c4851b0a342eb439f8b0e0a341cf4471878211c2187c28d061d16ce20f85b288bb0c0c22e42c1883e0c0c11d82c118110cf6181833c8a13107c11d850916c50d4618183508b7f0c0c2df423f883e08fa0b9c23b083e05ca05dc41f01750cee20f830304760cea2d3c23b083e0c0c2d3459f883e08ec2cf44ff883e08ec27f444384760c0c20f8442871b08ec20f8303071a30ba28fc23b083e147a37ec23b083e14245ae434d883e08ec1a64339883e08ec19c4315883e08ec18a40f9883e08ec07c44f1883e08ec2788b368b6b002c2da45e5878217921d2c3c10749141e1e085068a070f0428145db8b0e176a2ecc5870bb10ede14683b687730a3464583b88df3161c65b46df8b0e32e236ec48b091a074210fc7b10455087610e821f116d0c4e18988b28cef19dc45c46db916e074436b866309811a0628c8b15163d1806302860103d9039e07388df01c915e634085788db3153c4ac83428daf1c5c38c81d08527304c1498c148dab10ac41586e08117022c45746d3918221cc29b44d594be135452e4145943628740a2848911511b466748ceb097a334466a46cf99be1ad467046cd8d521af63dc87928d2f22fc1ce8169071d1a0e2938c070ceb2fa45f94615845216bc23686c487131a6c34f81d085731ffc1bb88bc8017107c1c482b915ae162c35e800a85730ae4005458b83522b022c3c8bf19620ca4659441f9502107c5408a83028622b220fc8bb06622a0a1e0c58b117d08ee456858704761a5c454841f0781161e45a83c100a608ea181c675116e185434188b4851b323c646828d0b0e0c0c45a428d851a22a2362cd5b06211af611f80ba8aab155445b46b7875a0d5202bc057007600da35ac811101e07b20deca5f0232297202fc05f0d6506b60de81ad0aa11ace02080368d6322dc10e845909811a8e34287fc873320741cc88ba8603083c15341878a52061c2bf42a7844e1532146c28d0f660c0445a428d8f5e22da11ac2c50dc906fe14681ea82eb05740ba836e82bf150c0df855102be07b207cc23501f20a9a34cc859115d1a5e1e0804f04751a565f98c068d27337c4088ce08053039401480e083532ba40d48aea8caf22e432b88b081df22f4077890f06b51a466618cd48d1f2ba42cb8aea8d1b2c5c58f417d8af605f4251416f88f605bc26045798cc615e2345c6e512b61b9a344cae90b222baa341cba9043e2eaa33bc86f07a222f2181cc8d0606323a33acba9043a2eaa32bc4630a8a05dc2bd436186c2195a339c55102be150a338cb410c022d0a337c3eb01c519ae21588aa8ccf011c0f5466181161164070465f94be2974099c12d026607aa27bc54903a106260c484f68cbb317463946159752086c5d5406180c218520dfc8b90cf615440df86ea8cb70fd40f6867b0dd519666638cd719d108b611681ea8caf0d7c46546558be6) (ReplayFast.packedGroup 6 0xb601681ea870f0e1c670470388fa2c822ecc47d0b3914ae6098c150bb21c0c466446d8a5611b2434cbf5180d219e62c8863983a20dc621485f8c4614ca42ecae915d606bc0fe859090a731643d1484f96c20b8a426c47d16422cd2425c5030c29212609388ca870f0e141c381ea8d6b337c35a8ce089d3078c0c843fb89d20fea423c0950511211637c8312908707442d4c467054d169e2d3833b0b5221062938be8907f24cc11947ad8f5a20f62d285a890771da436c4839916a0bec0f94107820e22aa2fbc8c110b6132a2a4c3eb02110fc65a085f7168507a63238008831f143c2a4414d8a960d1c11e81e881bb05341f840db81ba036c0c747a78a0e1852277c45909dd034e2fb81ea81a3034c06846fb9586030a068c0d1031d16462c8859703d91b165a08b4a8077216c4574037807600da30bc5a70b5116be37d81ec854b16bc23640c39602030c3d3423b854a2c04061823a86a70a940618b0106a5181e30b86c48b530a942d442c19602030c30382c08a13030c58085088b8f0a942e34473854a11ca0b9c0c302e5169e0618b010b4d167e0618b010b3d13fe0618b0109fd110e1528b010186181c221451f8186147a37ec0c316021bf21a6c0c316020d3207cc0c301f111f6580847c89e32c0406184f08b6b2c042da400b9602002c5888b288453185c114446d8c2e11b241bc2a5186520d65808b0c90672c04584464d854a30d2277c7ab0c990fee27783fb086500de02a80368cab17c432a41e9828614a208dc1e902361f421c6c8b505f618d219dcb01054a030c19d85a90e220e3230ac617074a185235ac37503fa1ad2003c007119516862d082e29063230442c84ca905b13344b487da811f22ac3de870a80cf019c018808e84cb22d41d18264904b230438987ca8e231e345ff46179172185c45e8d4110fa350a30bcd41079e350a152cc29054a30a445c871118550a9645b82a51855146659d851883170f0c460823d0c2e25ac2664189831606222fbc5f703b222c2340c8b1165a2ce43404823805e07aa410c2fb0671076e63981da903f1d9c66b481d8d4e1aa40e843ef87de11ea40bc2ff102d206e0b8862a9033168c22e405380a622b2137c21904dd205e02482708cfb19f4373434184320d0240acb4103ae2d0a380c1d9162a2d0c58f87008cb3244c1794339861602e41794315818622ac52481bd0671051606183150cb1030e50d8a1d028a030c45546ad96422cd43f744ed8912302a26ac8b70f56116427641db819a076a18ac31501f2135452446ab8d561ab425d463d9162192c31e48138eba14ca408c8bb03d6085c205480d9152044c400480980622002403c8b30c4614ca282cc1309ca305220fc2e316962d821b9cc1306e63052187c13f05ad099e167805104cd0c0e45b8459100908ee303830f083e0c0c11d850519050b8e30382e286a7181c1a9445d8c0e117218bc607062d16f630385bc84c3181c130433b8c0e0cea2d3c6070b4d0e36303838c8cdf22a4036866e900b22dc42d84c0864322ec0e7813f11760c8419a84269007022c2234235875a08d2400c8a9008e03a22c4c50f0b111ffe459853906111fee45f831b0ff30e5c1c747f79182216c3868540880b230438984048feb230438e85368fe7148c628468d969e1464292868c86eb0dd415c81ea86530ca445f46018c0222ba338c671115d1fc660986ff18291fbe5a68b150b391d0e15c87428e7f1aa421486e08aab192c28a85ee837f337c670880b0e7d033e6098c15019e06fa07fc0ff027215523a1c3750e851fb645e86b7075a1fae035835c80df01bc2a547e988ce132235bc6b71179072e1ce88ac80cb01940e54761917a05543b047e7812a11d231dc61d0c7614d2263cc13098e30523edc8c10c4e14da303cb6f03ce2db205dc60701761db456f40bb81762bda3b6cae915d6240c56b473f99be1cfc670462f891a18ba26cc8af10b611640a186230a51135e26b84d903d91c96459863f0a7a0ba21eac8a9039e02f41ea42238446153202fc17100bd1c1645482ff009a0ec237cc493092a07420d3c1a70346232a36fcc5d19ae31cc06687668d632b0c2c688ad15e62bd40d48ad70a350bf61a186d905fa22d234ccc6f18e2148c62885aa887b1db421e46878d0e22e231bc6851171189e39288b88b77190417445b78b7616dc5a08b4316722cb44828b2a8c1f1e6438987928bb722bc42c81608bb3304c60a85270e0a22d2015c8bb068e06540c7802b06690a3614685da87730ee42ed433d87721762171c2e30679181e05d8af88bb71b7c2ed45178dbe33221cfc30f18d6320a1a9c39f060608ec20f851686a30d44181835317f912661a88bf889130d445fb430f861e1be21dbcc87076d0f46061848911550f3e45c887f07a222c20f3c8ad115e18dc0f388a88603030c24c88aa849f02bc127428f90b60a3a129c253053e0c021b4c6230c4d06d611e869881f70f3c0da40f3916619141b4402181f6008407980e880bf02dc02f45798d3615e22ffc60f116517b639085fe854f114430342558bda22fa0b3c255054d017602e816686e71bec27286ff0d610db666f8ce106da0dca39fc3870e7d1b6636c88b684db09b445a458d8b6616322f4c5e911511f46455809502151f3e0fd81ce8f97216c26647c990e61332197c32d065e073a3e3c8571181)))) (q (q (ReplayFast.packedGroup 6 0xe541374205844e081249fcc5f0baa1ecc2ee85e504520a942818ce919ae1d9c066893d8a1231d249dc8b3090a201a3f5c16d0a7a22ca1aac7eb06a91dde1d383ab0e0d1dbe3b7877711990fe6460887107f124e62918c3a918722f446181ea926f22ec0f58215081524d6278884e885f1ee421747418e8222ba184c8b312620c22499c8a9034218241f589058112039a298c531120924c629e838e925f22ec1cb830f861e22ea496c08701cd24ae45d8397081502461338090925312743164731876a1fe227ec8590e6113de0e8860309fa13da398c71d0e610e661cc838e924f22cc316830887df08c41f7491d876a247234bc3af0d2d249628884f683131a74307416182c206240f6492383ce188c38288ac924322a417f80428d1b2c7c3408b3b0d1924763fc88ac8d5b0fac07344f1828a16cc56f8881164213c435688ae8347068c45649198116039244ec62d11391856281861485c713fc171419b965a1bf2082c8ab012e04120c9c193115906660cd8198922b085c3044715915629240de851e895322a43d584a88c532fa43c141c7916e1c5431441af835e22b2035c07300d6071a411c623115d1c6645a82f70e31065e0cb806d10451fd6460886f0fe9243e45f83b3084214b2150c2a10fb5242e1cb88be92131c3445c451799a2145c45e48c3866a08941ae44df9182215c26f41218d3a230a08fc11f02420d8226fc60309950dfe46083f709bd0de61bc837f0e0d01be03782d6920f11cc2e443cd879a1c1a0cfc1690c12067a482c05f039d08ce42d8232920708940f54901890a28ca47ec68706b923ee46088f990b623b226fc86f09bd1f2646087c88ebf22f40aa875e818f031c17948f7894a183a3e5c8c10f95219e3ce886718dd23d60b487fa908702f417947f982d21fe21f3c3e7108523ce678850291e3119c2a147e7915604443f348ef8e1a22e22bcc7d70af123b6266896b099523ae45581110fa121de2ad893d0a6920ee311848f0ab5048e52f8a5d02461b4443b883a91a7122446942379152123411b48e9809a0bec07148e788d615ea0ccc19905310b1616288be862b22a4519831489ab258426a48e59842171a46ec8190a4a22ba44bc8af0b3e225a46bc4bf17d5225e29288188f072ffc25f883c898f18fc0f38534819f033c0fe84c68cd71b7440345458cd61e0a181c7ab06050c463128534845308a4188447f8a8a256c23f488d91ae22ca3b4c769115d21261fa88dc87c722c431f83e29077212452f464f8f82193a36ac6850f821b522d0c39d10750b8e2d0888d05c51fa632285390c5a1be43f4483b809a225a317c4290c5d115e22b883a91c731bc1db48e18932302a46ec4250dcd1da622c8623030d0f8e458850b0be20f8a2c1c7690b05236e1fa865b084a1a2a27bc62d09ed225625a83c4813f027c44a422f8c5a08bc0e848d9884a1bfc345422f885218fc117477d80da07aa1c6c8b5049a0e32362c72d0a5114364598623078912ee286856e88df12ec36243e388de24dc1f144d78efa213a208ca5f09ae297211bc8a90f56104411b48d781f205145248a3301e7188c07948d581f2146a469cc0b11a3308441a48cf989e16aa464c0970101231e02682fb01c104d652f813514b921fe5f4864c909700dc0e747ef893a1d7431685888e871c1c073470198be31ca0d9cae903662baa326c513097e21d2303c49d1185178e0f1836089772cb445884bb0e021fba2dfc87f15d116f666f874319c11646574859115d5145e28b860719ae111467485e310950d462de835084c309841a8431d84c216fa114c2290639171e32685c69143193462448358c9a311a05dc0bb106920ce57a883288cb11944594885910a22ca422c8451165221e44388b2905b20b4460424f8152093a277c8a111650c7e27788b684a70c7c12948a3808e044c0d2805900ed1176451845c918b187421941db98ba076a1c0c37f07020faa461c7990d790b5645884690c7e0b523aac8ab02261d520ebca5f14ba075c32f48a780b6048c14c4757916211ac3ab454d98e6313c62e42218442153244cc1e703c2156a37ec6fd08b921de1c0837f03d50e1e1c38cde83d321dc0f4483f9696168208dc11b11551ab644c86ac8a13313c62c42e38a120b8a11bc237115103fe41f80fe88fb11f42cd48a58b3a217423e473f8f721cfa451cb150df9116e233845a832b22c443d846b0c9614542514193832a237c0c946b18d6220ca41bcc1f106d22862428641110d227e454804d09ba038c0f08534913b18fc3c0489b8116039a44cc88d1695225e17d8270814f029c44ac0a31195224e17b82f28e0311f40028701035d16ee52f812314b90d1645d854b11f60d12232c6f90b750a9e23282a69093297409288489123216c460488d8a4a2cb22d1c88d08b9075e00284d681a72d045a181d701a504160fb810489772cb45a587ef097610da1c2c3850a9513a622e85a303b32d045a1843703b2075c28e41a3834613a2447c51719ad22362ec85a28fe3217427f478d8d120a4a2d7cc13182a1fc42d744bb8d1e11f206ec0dd09751cae41b878d0e55222e60388748f2b030405c879481830c0406082e891130c040ef82e8825f04bc095431796ca0c5a1baccdf06ea3382443c6230ab9221631f8780910722d4026883891032bcc419487f88ee2baa43acc1d106d) (q (ReplayFast.packedGroup 6 0xebc4a540318a7a14b2013c0270062042241bc6271181169643a88370e2216924c0c8b70e1a175a0fac8b10c96143c0fa497f91821c8c4a0454190de150222dc45b115525ae460840512d620924bec3f71181205e45d8219072a0c6c037840b0512205a309c30103be0ba2300c13b0c010bde45d83a3116e086418782f70c260f74048497b91821c343e5496d842a07aa473c73111750d0e43988e6807722dc01d834280fb22d4026839d05f6093403e48cb8d1a0c5a0e5c1cb06110a0e216828308390eae1d383ab119512ce45d831b09651bee37d859c91db23b411645c392da319210ec8b90d0a0872112c8bd044a0d8c2f445c18b82170c3888c0a8e171c2c455451b828a146a446c19d0dc1221e24788868ab32b0c11f86b10ab2223231ec8bf073a0e3a0abc2fd02ad15b631e88b888df11bc42745598ada156456b8aeb12f32b7c4404921916a22a402682ff1242012a37fc7cd0fe909be0f683f50dfe09ba416c85901f622f427e88b8877f0bf431383bf105914be071807d0a5d134e45484d301c925de29e87fb115925d61f288be92e70f94174497182e21fea0dbc1b71159065e0718043032d23c63e083e70cfe06ac370447b916e1c2423d488b8f7219fc2a1487d96722d3a3b7cbff097e222a3abcae915d6164c2cc88cc89f721c427d41c590fa2302003cc6518ce0b64003876e82af055c0e287568c9b1934621414982921baa110c71f11e1081e103822092df319416c8c6692bf0ca446087f50e3a257a4b6c76f18cd259e40a81d687871c8c324412d847a0f0c1f640df825a022406f4707916a0bfc02683ca8c0b0fdc43e45459172313c2918c5918e631bc066879d0772145a128c25106d60dc438344779156191424b8544870b07441c4862e86332bac5748b4116860fc4302847682b722ec10b838482a3056c18c815103d9136e45481e709b603821adc14f06b5258e21b881892c31fd445e495f8c3622f221bc3f1086d257635288ac92970c6c296449186521f34248435f917a0e9c1af85e8926b22a445680150032011c0cb8800924b12dc1de891d803a1c3a482c6a7085d233e31f82e8901723043e68830886f149421b88b1000620540f544bb901612ea1b7c8ab08561f04325846b06dd0c3618687068a5f010c297826c87030e04383447f88fe22e2243c487000608b2414c8bb042e0d8c0a640938126230238bc60310611bb61fb87f48d53230438b84de8bf7230438684de899f097c01b40938c0621641f6408585f21c3a040c085012602021dec4b705790eee11e83c30f91017612f805c86ab0d540f541a592961c3a019c1a500b2044c023803300ed0ece246848b0c050bd61d483b311950a2e18382f50cb101e603c83ba839b22ec10784ce81db22d41ce804d00f902a611e83bd0a7d014e35487b910521c743c980ed01521f3445d842900a503b6054886f0e3a10a402988bb039a22ba054c8bf0a760f944594053815222d441486a9117e09342fd86850f720e5441588b50dc21bb4076828b00a521f643785369053127c45983e5117d1b363ce86bf919e31c2054c0a9117e0f94459413d885211e2054c49f0152103438e849f0d9a1aa434287b90d7e04f441586ec815302b4054862c8ee30f1c38342bd917607ac19a82bc880710ac415840283131ef40c4471991760e5c25b470f91520fac48281ea88bf22d41268718834322b40a081a10325112646086d70bed0f3e224845f088d030e06188ac86c30eac1b042fd879e22f443e88b883e70bf410d81f2882304e408081bd082222aa310c08b0c4103163b880c5105222a231bc0bb047e2b0a2f1c3650bc50fbe1f788b685c70b8c457460781562492263c4c7116513c63878606869b0c2c1fe8637083907261a684f080e722f4458814f039201cc07748f5869a24d244ec89d116523a648e88be909303ac42447e98fd222aa335c66b11650afe3dc82be8d2f1a5c45f47318e6222fa463c3af11e91fe63fc88be82431c24090483b91d222a2414c83b116518be29d862e81e703cc45946a1918e22a22d0c24d0b41115e22b88b686230c444594303860622da0f4c82903d10fb6460853f12ca132a121c6a111610816121820484b314e41f6406184b2018243bc877116515e638b857880bf096c02f45a98e1e16a2116c22d18c9184e45a82f70c25120e05680b3118221bc241495987be22fa4abc019002a06ba48dc01f003606ba1a0cbeb0d862fa211cc23d10b608e445b891b068100a60f38623005125560ff84b7095e07b411e816e810722a4088808301cd254e13184cc8c7718ec459487f90fe22d21dbc3b718de31c42918c3b0b550b3e11e82ce91db07fc24346fb8df622b22a8c8ed11810fa61f48550929322cc33548ff86ce25223d3cce51a461e9a2f4c8bd06ba23fc1ac45e391520d8c1f585e903ca178a31cc059033d0b7612b8944834f0b740d344d18d0a18e215fc3fd0f82134432c42bd842e0d12116cc670f3608b2097c8590a7d014e029826882570af415f854a825304ac0978129066917a640085e90669060e0c1818101c1254645d831b06c2109a4a7c8b705f2021c167494b840e088a4a4c143084d251e1058166818f0c2c06341d587d60754383494585f20ce24a0c9411181134e264811909a5250e460871d12831f244b486d28a8321642a0426f916a) (ReplayFast.packedGroup 6 0x1c52373cbf30edd19f60f386608cf31bbc33c86e68b83107c28f85bb09ce07622c0c5c10b022282042c01d0036005445480b90109139e52f84e714b909261fa867d03d90836124820c90732ffc47089a0841b01341d1820d107126b613288ba86e710441b9487b966a163443d87028e572fd4603872a8c2f235c30b4601968618045a0401f803e007428249ab81b203ac2d749a9827204ec2d749a7802a005c282454191821f342a049a5917a2304266861b05fa1dea4d1c8c10e46024a4d0c8d111ae262227bc573085213da4cfc97f012521fe45f83af06361bf2438c8c110e215f2396c72d17e9144e5f4887f0a262282488c79f0d51037e06f88a890f7246c0eb4265916a013417f82190e0e2444132447b8f3211ea2b8c8b108c617cc2b8471f90f611a438f499d8b1a2b0a090c75d02411fde460886f0fed266e42d870d0e89058e0a08162933323043e684350a8111f623e89848aef15dc45f856b0d45193640c864c932f169462146eb95be162a1dac2c5076a1baa34ccb2d0d3126561f2855c8e5b1cb440c4993987623422adc8751141087e3118855043d03b624780ec814b22dc38680a483bf0c040ef855a84cf099c1de483f878e152a2cfc59f107d1dae470876a9323319416f8c6693132fcc4c4419d833a154a34cc7030d31263e381847c931b0b6c0d7498991161d523d0c8c10dae23ea396cb150bb117b645f83230e6115f646087cd025d11c6396857c88db11b4678847089e71a6c2f6444f89e6113c3a7874481db1c743d0402f8f7e0022012c025005e0422016c8a9116a01341ce80ed005a09a241ac93b14662b0c0a2457b8eda15ea3cec83d102a0fc4282476b91a21a0c41a461598ba1dac30a4699966a261204ac6990f39019645588b1012a01924c1c2fd0ca1258610c8270844b22f41d682248e7b0ca418d89608467148c6288c58816f042439e810c814b08cc45b40a3814602941a24055915602dc02a41a1915a0e5c0d047178e2e230249fc87d162e1a3249ecbf3110d24de0f8863f00cb019423a47a18f421af235fcbf50a251a6634c86be91cf018445646658b3a176436885be8c3318644604223839e0f7411145ed8cca17b23f5c7eb11591e464608435128114162828790910322d412687068da7230439086d290cb23942c085c6809322d40f58289009120ce0a28ac280930bec024476d95ae21923aac8d1106a16063888c06855722ac1858754850f22d414382aa8af72b0c2c645718af615c42c045d586521f344734145828a2204419876d0a35145e65e8c5d0baa1ecc45d8cd118b224f449f80cd19be338434985170572260a257c4af126d261658a88af083e213c2928b2d0bb1256619886c484db1f344ac88c08093012413649838f3a121c637458b9102162c07c47b5886a07123c9c7b50f2e1e4a196c32d044e1ada4b8c8bd075a17a24a5c0bb0d012456459853b06251c7e45c871f043909763dc825c894722c431f84a2893722cc24b849a833f0ebc0cf48cb87be024a07cc0f9110220cc3b688d490cb261c56f88331586235218fc31f116d13562c68ac2863f19b443284d5063d16d62da88ca919f166c05d85b710fa2622463c59b017616dc3408988906b308c41a48a1984622822e3cc230b8d170661088a0893312642e0488b89323032244c4890b81221e2448c0c909f2d3442746378c6e2c8a40bc6371649002e31b800a817702ec592459b8176002a061c0c30b351676061859c8b1b030c5904145828a16322d9c1450b6503e607c858c8d6b091c40b401180221ad217bc2f71169181630288c08ddb22c445e806b06b5181e37688c085c7233c4594239847222ea0e4c1c905c513ee059860689e31a742784333866613ea430c915116507363ec81cc8dfb1bf445f4849929622fa38dc71b11151eee44388b28ec725c445f46ff8dfe230226dc62309b504be09788c08d5321843b144bb897622f2058c0b10d51133e06c884885070b14141422191721eec11040cb8196133a358c8c7117d18be34f862e8c0303ac300426196ae05142d980bb115629240de86b11306098418b898501862b0a35ec69d0d7924064808a48887f10fc45c43f98f9a0fe24c5c98b16ae2b0c11f80bb00162c5459185b704c20c5c34686b101f205145248a331275232e2db88ca93170f9445f4989862e0982465c8cb04c1261e07c85b2930b2c94590851890fb22c4595852510f90aae10a82aa9307002c59285b682e722ac52481bd02e513ee4608329065e108445e84fb1175089645e831b04490fa645c868507d107860f381e110ed100e29c8402922b14e418944038c8a100a46ec8af08b21d02082c4ff020918a631488b4887310e445c46a387ca1e02031c8ab0616018a20ac2590a2207340a186a3082a260a15ac3df117d073628882b483370734298415f811a0d220a4c14902bd041646e819a80c722ac031810482cb22b445d813f02ca0c3c48a81928a3b1b442dd851d0a01260e1b383488d3316b434c422f905608ba02ac8ab03d60fac02a810892cf0f7c47d492d916618b4079477d843619b41c64189892e0622109c8ad04260e743be46fd872e05a4296467190321bf433889668d7f30ec2d686be8d6b22a405e892c82930524370425d8d3a236a104c31b04ba0824111459795d22bac4ab85970d691cae39588749297))) (q (ReplayFast.packedGroup 6 0x25ec14788ab117e00cc45d88b7115a05a41cb805d07ae043c151890f05ce0662087c033117622dc45f88ad11020be40d188c10b1a22e415f810f0e46052c09e83f6829700cc45d88b7117e22b4440828f11560be405c82f310fe22e42c681a3118221bc342882b069a15cc2af410f915602e414788bf07b60be445c82bf05e600cc45d83d711020e5c2c681a3118221bc051843f031614dc04c832910561bf41a6810f075215dc2a583eb03aa0e04499814b02c50a3e48988be8353207c2ac41a387be22fa051c58d1172065445f83df116222e41b5803307b60f5c48988b71156028c1858198814722fc1ef88b111720dac45b88ab189e29244c381bd017230ec1f28b5712260f5c1ed85250b1a2cac6788c7b006632fc45d8bff0d0a22b456181a910fe220402e80f9199e12fc05d88cf0b8a21f4239831703320ff41738307062a00cc45d88bf115a0e5c0b483df116222e41b588b712260f5c10c804d051e068c3fc82f5078e028c168431591a620ac20e85771466021418a899d09ae1cb43b78c430992337c1be838707060e040f18800833322fc45588ad00ba22ec1cb816901721484193813f0ff2064c21383a907020662147c8c106520c9c21083ed010e0a3a187c2b705660c3a0edc1db0549145e66185168b1b00cc45d88bd10fe22b22c5cbff0b8a235c24441bb837607b2264c4f718b21ecc26485718bba03342b5c3cd103e08a42accce90a060a9211dc44318e208ea1cfcc6f073d151e2f38ce68a8b1d9c2ef45178ece336227dcc5f18e913de62e85ce8993317463a440f8b3616da005c00b0b6d0f3669185e4874b348c1d242a59a460a921cdc08b088d099e13388b6872715444d2433f8c8a24da196c9b311650c8e3da88c080230c8c39e400f801e004211cc85904710c7e05784fa84ff0f7c460427d865a22f2061c19f018507360e688bc81631c6c45c40ad815a02c2136c76b1071067e0a2858c821f22ac08787c3085a0d320b9c80d1249016602c88eb066900ce01988be825f11cc2e5412184fe09f417940fd87462582035c8b517d21b9a019c8b9025e0f7c1f288c110b20fb4194826d0faa1f4c01988ad00d61be407e85a9136503f601988b907be230442c83ed065222b41f288b701fa04bc136806b0faa1f4c37c83130ad61f043f440fd825e22e41ef88c110b20fb4194826d006622b419f806b915602e40fb839306161d62019c8b907be230442c83ed0fa61f541f2839b00661be42d489b2806722e41ef88c110b20fb4194826d025e0e6c4bd82fd0ebe22f40aa83af0e1a26941b58b2d0a462ffc3e987d519e20f945ab8d2312260f5c1ed88ab149207dc1288987189e166c45681a90d2e00cc31c88b517d216e425f831d0b8a048463d8173017222f417c866b010a039c387819f057603f4035417398720c7c2398a330b9205cc2c5894b062e234c62e85450ede2fcc34c8315158503f607e82f2873722dc1cd88ad067e0f7c46088b910b20fb43ea87d30df21f0420784670799103e45c83df118221641f683e507361f543e986f913650f36215864509910cfe45c83df118221641f6826d06521f543e986f905f204bc1f280b9072626cc391833f08ce200c073439b91720f7c460885907da09b445e839b10fe22b21cdca49130e166c1cd84bf18762ffc45c83df118221641f6826d117a1f4c3ea832919e20f945ab8d23122622b40d4869717d2313c5618399017616dc18e85c508e6103c4bf894b062e234c27b839b0d3a0f3227bcc7b0a2e310c3b78bf30d3219ac18a440f98762ffc1cd84bf122622e41ef88c110b20fb413688bd065222b434b8be907ca2d5c52489870b361f4c4558399017616dc18e85c508e62b0c62781a9037a1f546788d2311960e242a38519062e234c1e68c7b0a2e310c3b78bf3162a11f43178314879b04bc45c83df1156230442c83ed04da0ca41c980b907361f4c1f282eb081e24443dc81090c3a10b427b439b91720f7c460885907da09b445e8329122622d434b88ac872705a445e83af0a5a0e6c1c983db079a26e227bc8c110b222e4416871d0ec21334343858708821bc4218440f9182216445c83ed0faa204a019c16903ee00ca1cccac301f205145248a33067e24b2097c8b911620f7c1f2899f138e0f7c45c88b1118221cc097832906d622dc17c8871117a0ebc4a08627133e250c63d83e51a46244c05c894505e6313c1fe839906521a5c4564399916a22b40b487fb0732103c45888b907be267c056897f09ee2302207c571197a22d434f8c3b19a233c420787dd19c215641f183f48ab322d425f8bff17d22d5c458852516562b0c11f859b0b720c742e284730dd21b943a3855918ce02ec2e4887d0c29103e1f1840e938f1154455440f916a1a7c20983f5081d0dae460887312f500264178008826b04d41b5865e938b127c44c4545916e30e46218544938711a42a149c1935623b24dfc1cd070926f61ef857c89a322e445e857709a1224e12288929377122c127407b90b61da203cc07b00f1151e07c858d070a28ca207c40f0a8d152e45d821706f2152a1b8c82903d504d632f8371026926e61ed8169075e1d7c296839b04a126de1fe841c8c7307dc1f8863901a526d600585b7162a18da4d9c62d062526c648489668c2b1ecc18b85dd0c2a234e5f488b517fe12fc46949af9466) (q (ReplayFast.packedGroup 6 0x171421c88b500ca12fc5ff8a310b6605a441980bb081e2fa41f28b57063a171445484e1115e101449d8a49115a2b5c63d808106d630ec561848108e6146c28c831705862c541d74081916a019425f8bff146216cc0b488330176103c5f483e516ae0c742e2828f062e13b447288a909c222bc202893b149222ec45688bd088a33440408cbf18f6077c5f9806b0586160461d838f0a461ecc2ee8cf1079a08a4152850319d2207c0668c4f0cb910e6458893f06d60c5c61d848108e6135c161437f95d621742ab867883bf2cb42408b35083e0c640ef42c380d6310c0a5cbe917fe13b45f9806b0b0222ec45e844519e2052a0efcb2d09022cd456b8b15087105a61fc88b5115218bc20288c109c222bc45c81df115a0b0c0b488bb072e2122161c1cd06461f5c1f2866a83bf138445d88bd10fe22b2040c8a9115622bc1fc86230c8a12144ca406589c222ec20283f9115e019445683971152020445c411f8a7204743d088bc823b0eb44bb40818c7e23041f287810a7214ec4a4822106521f5c21d803080cb22a41fc84e1115e101445a8509023a1eac45688b9118222ec26c839710b60c2c45882570c461c344bd83ed11f60bf419488bd075a25dc1f283db010203cc0ef87810bae07c41a3806507ae19dc08f8334823b22e4454840511820fe427088af1162142445b88ad010222f41f28807091a122c1fb81cd0645031e460885b06fe25ec1f6822505fa0ca4328811c810322ec1cb825706160f9431183ad0636094c4bb871901e6077c3c081f10ff61d8c0b5881b07ba232406382c30101142645483f9115622bc24286230c8a2652280c3e509c702b44a442e191820f9417044e1917210141fc88af076622a2268c44d13310ece460885907ca0fb41d98806821f313c08788b8899325a42664481946220cc2404139949222ac4ab8138875f28c41d788a8895f23444c4801f1352217434c4481962a2c7a1f0c3e103d910e651888a90b8211f21d7c155075e11f20eac19f1669052e6688cbf03aa148c0a543f991660f9445f43a1918221641fc40dd8f4624e41d040a5915222dc05284590f5603721f4c31910310f8622c83e107d1107640c831908b9055623e831915860552121c8b108c617cc12140a5916e1eac052440587be22fa0b6c16d0fd61e021f4c66913350ed65188833115215ec38183af94be297436884e10b7d0ea6459863f0f75020645580970102008c40842ab855632f21d0c5ad0d990e4e28484fa871f313c27b438387fa0c2c0a4437b910e1d5201dc08b007506ee4588873086a03640dd4343868622c216bc8bb07420b5c1a4808d06f607aa1bec6d101850d364d389c0866f0c2c4494325864a22fa193c63f0d450c961d687fa823b047445381ea823b22ac08e87d0862b1dfc24043058e1a22e2093cad7146222b4561851b024d0bd600f88a485bf239443285270ce9049e561812685272ffc18b84ed1342234420f8601052507a63df81e884ff1cac62141398b760412093ca31115204e42ec412599d209fa087ca5f14ba0b7c09281270cba033408742e192821c844bf889c82731a242ce86650272140216fc5bb09ce23b216ccc6518ce0b6416f83aa85a32ffc30b833a82fb15142f084bd19a1036609c80d9116222e4439843508c6195c4ad817c855711143d741d5997e22ec45e8cd1088a30ec0ea429191821c9c2c24285918221cc142410f917a33441b6810e851f205c34042858e1a133213fc5450f4d090614882408443230443984350a6d07de23981d480b3238402c41d597fe313c0ea88b883433194633879b05b61dcc0d781a083b722ac52481bd018507565f98839180e13dc26487b31886177443a83cd134e26ac11488ed03b506a645c88731385069e32e8229019a06a20d0c4370b450556061841e80c322e43b2843880bb20e432e405991ca219425f87b08067017445c805900c222fc3848033117605541ef88be82ab23042028189065223ec27188b5117a0e5412683af071d016603088b900ba1c2402c88fb07be22fa02cc8bf006622ec45e831b075e22ac03088b900ba1c2405c81a103ee055402c83df117d0166460882510b60bf41c9875f06ca0fac17580588343017445c88b106d60f7c45f4165918221ac4bd413191760e8c2574063915602e4155405d80c200cc45d88b900ba22fc008405d834e018445c868500ba018c38e886f00a604c41ef88be82630884302406384fe22fa02ec0331176018445b88ad026222fc0b481a1072e069c45c86850f7222ac0ea871d03160be405c852d10fe220402e84d1076a021437b816511460f74387806307d107560ea88c0826304c434e870683ab0f7c45f41a7917a00cc45d81a7063622fa00dc01b1239069e45e88ad117e05a401988bb072e0ebc29641a38862254a02cc059021106661ca828482c7313c264414b8b961c0419e8570821f17742b540a3916e022417082d280c70b6c3ad4061917222fc2c6806100c61c344b34063917e0f7c46040618b1a22fc01988bb117222dc17c827f10de018c12b88ad0baa17b40b4839700c21cc41eb83db064e0c9421087db025a210c043894f060a0b4c10b83370326069c3044063917200cc2c68063117622dc45f88ad0c9e2202031c0a3117e00cc45d88ab0172043c12b806311d2239c210410f8b1a22e40d188c110de) (ReplayFast.packedGroup 6 0x171c27b42d188e613da167c8e50b910b0e2e385c88477171c2e5419f833e146211bc7030a3108362d288a083ef169462241f390ea31120efc85b059d06ee0dd88b882ab169c168411f8a76047a0a5c14b02a907761ef83b2800f264400341b386560dea096c6d90259006e00a801a83571c7c45c41a7841a22d20a5c83309a905161a8858a824f0c5c2da858a818f206c31e40a995d22bac0d984ea80b301644574069989e08ea02cc8bf115a22e44608059116e052c45483e519e224ec5248b5700d222ec0548c7b117a111465f8139165a25ec61c8cd1146216cc43f8ad710660a3c4638317018e05145f58ac30a360ed459a846f024d051645b885b11521164386803906061b64091c6bb0d5e1d243a68440818f0f945ab8a31117a22e44608059116e1c340a588a900d222ec43f883302722b5c14783170b66231c678885f091a122c1e8893b149222ac01c824d015231ec2228cbf165a22c422c85231872188c668811d06161a8c62781f1018e297c2bd851f166a11bc24c84730b921ecc2ee83cd04520a942818ce9103e033432e898917d60c0c3d586c9097102a631183c507ca22fa034c8c1116e1c342fb87d50a0222fa02cc8ad007222a445f83e50a1a052c49d88ab10be0f446278a4918f622e41d988bb117a2d5c65f8cf102462cb44588a310b6621fc58a883303be0a3c4638317093205145ff805911c201a445e844519a22fd43958581071e02a43d98c430bba30ec1e68523034d051645f831b049a094c1d683370c7a0a8c40d4123946216cc45488c1029622fc5618145017622b445e803911720b8458a868d11760c6c65f863f02da0e7467881391876149431188490a5a25d41ed83d7132a0c9c1268ad7058a0eb41d38b570a1a13bc245862d17fe16d418b8c7b1156292439086d30356162c3e483bb08e6066417b83630246030c20f88390152310c395837f020905a65ff845d0f3a0b420a5c975116504e6460885b050904b60f9854e824f162c0fb410f918221cc1fc40a591760e8c25b406b865e18f2032c91b0f1901665ff8058807300e41ef88be807300e4093806503ba01ac45c88a9115e188c45a88c10c5e0b7c29984350916181201cc03907be22fa01cc8a9024e01ac45788c10072216c3b44039916a00e425f8bff024e01940ee8b5717d228c42d988af00d622b445488b9118222fc48983b3117622f435888330176103c18e85c515ae1a240768c7b187612042398519062e2b0c161851b162a11f2035c8b9024e00e445788b500d602941b88168814b22fc1ef806b1056049c45a88a90c5e22e4457862300ca2304268886f11760774456890b0a66122c1fb8323025a1052035c8bf07be22e445488af024e188c45a88c10c5e029403588ac814b22dc05287ab08b2216c24586db0e8205e41f6406b916a00e425f8bff024e01940ee8b5717d228c42d988a91172230445e88bf115e0ecc45d887f106602ec207831d0b8a24ec4558a490902146418b84ed11ca18bc1bd87190a3a2b5c28f839701da31ec5618b15075e01ac0a582c3188a30ec3148a49117222a445781270c4622d4518810502721a3c087823686f7230418d861b134622ea1b8c3df117d0b7e27a8258846f1eac1f04163858a0972093c8b307ca22fa08dc815083d043e0fe845306e101a6524812715ae2b0c4568a31115201a4273841c807322b401c83df117d00e601c88b90a4622d4457810f046e22a431184590f5601945f48a310b66230442d870d03ba0dac20283ed11f62d5c4588b2d117632fc19488bd19a221fc22288bf19e22b5c4198397075a143449d8533051e231c627852d18f622ac52483d109160c5c0b6830b091207c40638a5f097215ec28f8417166a11bc5f9888b10ca17243d985dd079a08a4152850319d2207c066865d0a262c54034410f91660f9445f4039807222fa054c8bd19a211140b1403987be00e2034cac3149228c456b8127027213a201cc8c1115e22d445488b907ca22cc31185330916123422788ad11520f94459806504ae10e445d811d0d4607c44608327116222dc129831b075a22bc49d88ab0616188c299848d09160f441eb83db117210ec1cb87fb0ec601a440d83dd00720a2c011810f10de0fdc19180a902360962087c43b18f610e465f88a907ca22cc12b88bb023a0c9c51885b316ae21fc41988c717d20a3c18b8489115e22dc032893b149222ac45881df17e6222c16f8c3b06f60e3c3d9830b0d4607c4311853307a2094c1d687fb103600e40118b1519e22cb422283d707b622d46688225021e058c06986fb0c99113e45e83f7090626fa08dc3bd0286046c4a8443b918222d445488b901da0f944594439915e22a421c83b3117110e61f288b2880b23043d5870d10ae19b42fd83f90916113a1fcc8c1099214da032c8bf11520fe40328405118222d407688b882d3230445b85791152116442d87ab0c5e188c34287f70e1a1f641fb84c10db21b740b489bb0d561ae43a5844082d322a42bc84a9070904de018867f0d3604da032c06507f2101445488b509c222bc45688b902d22304437897b116e1a1445d8397105618bc18d83e5100e122c1fb83230a22020418f4169918218bc0e683230fae0f94335408191fe1ff2032c8b9146216cc41980bb081e22d403284bf17fe101427088af18f62fa41f28b57063a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ffc27684af025e22f42228cd10cba0cf42ee832f04520a941b8881f11c631641ed83d7052d01962758b57116600cc56b841710661a3418b883917d62ffc34a88b50df610740d58701019a207c1b8832b045211b467286910f4601942d640c589d622cc008871307be1614062801107be22b4016808f117103164558477124e119c45c408f89d622cc389858506fa1d7429986250c3a079c42d84cd116a0e74026850d02ca21b412682fb0c6a0ec410d808b07de04b4413874d0e9e1cfc12784de805b22fc01683df118101b6180848f01cd00b645a88ad009a076c008871309d622cc28688b5115a0e7402682ff07be02b41be875d0a66079c06288ab0c8a093404786310e76037c03682c90059076e22f88ba818b13ac4598533002222d449182c9049a1cea05ec2b50901004600888be81232cb41d74011812213ac45980bd116e004416e88ab018a22b413288bb089a1f341ef8455064622e2048c3df1181004645c80c5116a02f412388b705fe00441ef88c0802322dc45a84fd0e3a22ec10c83950022062c04840c5917202f445e83ad116e22d44a38247041603140ed420b85ba22ac060c4eb116622d449d8455115a06cc026873b0d4a03020edc3df1181031605e88bd075a22dc45a8947048e13ac459871d0c360f7c4568265073a1a9445d83090c3222ac24888b5073a013427588b30a1a05ac0b8881b018a092c0fc89c50c0502f645f80bd07be230205ec8b5116e093405e8707115902f61ef80bd11761f3442c83ed117102f645f80bd07be2302025c33100da022402540bd916a02f445b8219117e0e3445640c1873a0304135419187da1f4c3f440c1915a013427588b30c8a0bfc43b80c103c20f6402188091036084a05ec8bf07be22d445b82ff117222fc15f824d189e22ec42c84eb116633445ff8c3b13162fac0198ad716ae0fb419487d50fa625245198833115a2b0c026839d0a360f5c1ed80bd0716082c4a6853b0c5a1e44147831709120f440c884eb16ae22cc019883315ae0a3c18b851b187613b42578b2d189e22e445b81e30c1a2c543ae849303b631ec4558a4908de11cc0de841c832301b40c88921009602e418080df0e15082e51984eb116600cc56b8ac30a3622d445f88ad073a01f402684171066313c45c8cd1117a2ffc45b82ff18762fac5ab8845115629240de80b90cde006c0cf81e3113206bc58a82d90eba263c47a8127020a241c63d84bc817b22d445b88bf071a082c51984eb116600cc56b851b073a01f402684171066093462788b917fe0bfc61d8beb16ae24c431e884502d605c440d88ab149202f41ea83d9037a006c0cf81e3113214d458a81af062e1d7431f8127081e041463d837307a211ca27ac86904fe210443144ef9176038407182cb059204a41a2440b8e1a22e21b9cbeb17fe20cc147831709da2cb445888b5023623441b984b881ff22dc20580fe86b722f41b2835a81d721cc23580ea88171e943ab424991760e5410c829d081507b634e88270de61e12002c8ab03da0924002842d0a910526342886f105604f421a814889d70f9445f44e984a21382273c68901fd138645e80ef12e2053c48144bd823611ca1b0c8bb06c220fc1d5406b80d622fa254c3c70eed05be10d816e86fb1f5420342b7883e0df4144c2b7083d0296052828887d32cb425488b115ae0fa433842b7881e0adc06142f590c626a417a438f86e20e3c25e8cd10d21135e08783bb0e320af226ac651118513260898111077904061d9883d019a07dc40f8c5906e2037408044c194662b5c4558a49037a006c26085bf0b3d0de61bc83ea883b2b5c254841c875f0ebc2374411846e067c48d868903ad0ade20885be85630f1c1e482b1056e1d0a260ca490973075456144a995ae235437d84110cc90ebe2548689109904ee14887ee82031a441958ce508da08a2075c13b020203ac32583ae88a31e642288744879b156c1e6820c81ff1a3c07f85908357218c1e6827e80a706ac02942338e0208cc27d405380a60fda087c8c10e3a043a254ca4701f221ec455448191821c4c47c447d85ae0e02239c27f0726316406683b905361e8c06e89910f59114e1f288be80d7091c1d6806a8747223c1a8437f97fe23841f0435186a217841d1837f04510a5e58a8b2d0ca62ffc45888af08de1a5414b429b911e178419784530451046e18b811a852f218c14b829b1352074c17a445986e20a9217ac16910c60bd440c4453854a0aae1b8838f05561a421bfc2a506fe33941558546889f1b7c1b8405d9876017221dc0cd0527207c1b8411b9072046c14942ab855632fa005c637001510e640b800a882f20cc40b4415874a205a207c98f130910166278404876719741c98523076510160f9839318b20eda1f0cbff05860b3c46b869487832ffc43483c087bb0b0c1678695052e0a6c0e9841e87a30b44483898918ca319c3cd898d0d3109fe35f8996847708ec3f982de82d32ffc13f406582d2019441e405980b20f7c45f43cd803e26a44b143c18ab6235c10643b583e6235c0fb43b39876218a1d7c65503da142c2f742c1989e0b7a0e4c1c9020a2fd4160407b915e01ea1d2c76d130e1baa1d1cceb07490e3e67588f286ff33ac283437b99d20e921b8cce911e50d466628cd4866f2fd4445432f99e20f32195ccf107810b8647284f685bf) (ReplayFast.packedGroup 6 0x4e41be8585077e186c27188ad009a0e74352884511560bec1c682ed00ea031c01f808300e6130a047c07d116e023c13288ac811f22dc45d88ad002222d445f807d048e1cec03a88b9009623043138541117a0eb430d82a3018d01f645c804b011e22b404b88b7027222e404788ad012e22dc45a804d117e0e54008804b1182189c27588b311620bec126807d016a10ac4b382ed0f9617dc49d845505fa0ca406f81e10a72027401840b5917e22b4060838d116a093445c808f012e22dc2918c4f0022012c460862709d6259c1ed83d7016a02f440340c185de004204bc8b5009a117c45f408f9172004402588c10c4e22ec42c87c9115a22e427588b3117622fc047809709d622cc02588c1117e22d412680110c4e216417f873b05660bb422a84cb09b6180c2498532812f22dc2d480dc811f22b445c80110096230431384eb116622ec2a08cd110b232f45ff8c4f117e262c5f5803315ae2d5c4558a490eda0a3c18b848909da132c2c287d50cd628cc38a808f09d6012c46088bb10b2004431384cb0faa161433588ab116222b445c8541189e22fc45a82ff018231ec1c6807d0172021415982a9035e039c6328117012d023e45b8c390a46023c25789070cba31ec3d980cd07b60f5c14d87a3052e316206ec4551195030602588c110b2004431384eb116622fc45a829109961f543ae824d0a661cec15989228097245c008402d83560bd418c85d8802322d402582fb005a091419c88ab002203c400888b101ba230407a88bf005a0eb445a804b05f6091419c88ab128e030445c40f5916e216c45c828481e322f40ca88b881bb0f7c45f404b802222c4456802d009603744b583a1135a22da06ec3df117d012e45a802d117e091c2758011116222f41d680dd11821cd407880dd002222c407a84eb1166037446088b5005a22fc1238011116222b4132804b027622ea07ac8b706d622e2078c8ab0ffe072c20c861a81bb0f7c45f402d805a22fc06e80f101ea26c446040f587be22fa078c8b5049a22ec45b87071159037645f802d002222c41ef8870818b0134277402d805a22d412688be80cb037445c402d80ca00b400888b109d622fc22a83df133e22e2032c8bb002222fc45888ad0e0e0f7c45b8139117100b645f8cd1117a2ffc27588b3002222c42928b2b116a262c5f5803315ae2d5c4558a49037a105443e8317091213b40168c7b05f602e41ef83db1172313c32c88c107c604e41838873115a2b0c45b8c3b0486013403e83cb0b5e22ec65e88d105c207743d98a330982031404286950bba06bc44b8100809722d445f88ad073a22d417f84eb116622b4026863f075218342ae872500961c12016c011005a22c445c836b07be22fa016c8b9116222dc45f88ad116a0bfc02683cb11760f7c4a14011917e004401683df1182102c47d402d917a00b445a824d05f6004427583df00ca208445588ad009a0e7413480f105f6093446084eb116620844558645115a22f41d683db0602121424984950cb2102c1eb82730c361c5c4b886a5117604a444f406580ca22e2078c8b30c8a23041898861122a18c408e8449092222ea06fc8bd063622d4456839d0a5e065c1c5835a80cb01941ef88c100221c3442d84eb116622f401688b5049a201c29984cd050a0fb430d82fd115a01f406f88ad073a01340f382fb09d622cc05c866f0cb213741c580f501e21bb41f540df91560c4c430842b122a1a9404ec2c511e1019645a802d05f60f7c00884eb11660c0432c8c4f09d622cc460885b050a148c5ff8cd1117a22d412682fb18f6262c5f5803315ae2d5c456804d073a09a404e8065090a16a424a8a330bf62b0c41a851b117632fc1478707088a0c5c61c848909da241c25780de80cb31ec456807d116a09341ce888309d622cc460885b050a0f5c1ed83010a46334417d88ab149206f405e88bb197a025c0ee89571236165c519870f1586019206fc7b30cba1774066832f103e11641144065962a019205ec8c10e0e02d42588980816b2fac27588b313162d5c0198ad714921db4147831709121c1c61c890717fe13b46688c7b14661c54257865d019a0ee414d87a3052e316204bcbff17d613ac5ab88b300662b5c524876d051e0c5c27688b51316122445581bd00fa2cb41eb83db19a222f445d8cbd03ba28cc062871509721a641ee86950f6617741978229054a0dc440f80cd0cba0f3458a86fa812313ac459803315ae2b0c52388d50eda22b45ab8090803f23540a58695003d00b60168011017900b645f88b9005a0f7c460402d80221c2445e802d075a22d412384eb1166143442d80fb0c36072c45580df044a0814328811d04aa0fac456881b012e02d423a81f105f6227a06fc011005a22ec27588b30e1222f430d885b01f60eb445a8247115a01341ce86a506120f7c2c2837d0eba0ba40f888b5048e0bec134827904f609dc08387ed108d00b601688be803f218c0d5801f13521fc2062c0b919be33841bb83eb107607940f1836c805b00b41ef88c0805b00b445c406589d622cc019883315ae105c0cf8b57024e2ffc5f5831709da30e445a80c30236146c0a5869504761ecc2ee88b90a460a145968064805b13ac45980330a1a28cc56b8011005a22b406283df1586146c42d8cbf117620cc61c8523050a313c5f584eb13162d5c14783170912)) (q (ReplayFast.packedGroup 6 0x1774058886d000e238c40f837b04520dc415240b18a8602c4343875d0c221f3a052c3ed0a52061c2bf817908261d740bb819c8087022c0aa88c107ca22bc2868a331066257c58a88b507ae0bbc1ed82e50e3a023c05c8ad7005a079c2998789093a127c3038717117a22ec1cb80a50085038e07080e703ce044c299878b0f12125c24e849f14921c543038717029622f445d8397014a22ec1cb88bd088a094449e8cbf19a2044408988c111721c74627806101f6010c5ff8049097e1a541bf855b0cba0cf42ee832f04520a941b8881f11c631644318c391876249439b873301e9029611e885b124a22da021c8bb072e230438e83ed014a14a40bc86db10521c3a016c8c10a1a22d438e81bd0086038c01689430dfe0fe441888590b0a33443ea80610eba048a016c8c10a1a038c021808b17d22d5c005831d0c6e1a3418b84891466257c45a871d037a22ec65f8387020e141411681eb00da08f42a887c9099a018445e8cd1165a2ffc32987b90d3a13b41ee802d092e292438a814b0d2a156c32e833d0bba0cbc11482a506e2207c4718c5910c630e42778c3a82471ee434e802c80db22ec1cb808b0136259c42d88bd124a01b4495409b917622dc3ad809b0255041e45d83970282029411e847d0691029645d83970aa222f438c84b300db086c2fc40618aa20fb426688bd06520bf4274405185de0b941f28073118222e438e808f00a2023c02682e507ca01cc46088b90e3a02e4457801100da01cc46088af1172257c04783d705d60f6c17283e50e3a029403988af1172023c008813b00e6230445c871d115e259c45e808f00221e6442d82af0bee20944af83e50a1a01341eb82eb07b60b9405c82f10246079c2998497093e041c03988c111721c7445782af07ca023c17283db07ae14344af8967104a00443cc812303ce14cc3c7878b10da0bf445e885b0bee05941ce82f102260464128813109c2018409381e7115e00441ce821b0d8e063435d85a1068e0534115862d028605fc397863b0a6a1fec10088cd058a08d446c856102c215d2093c0f50e9a110437a86f712aa25b42d0410781ce022c29481790db603f410c82cb004e24aa052c8b7024e027c437821c80db22ec41885850faa049c3ae88b7098a19f429940518172029408888c10a660f143c4849d093e01b4042808b00a222dc4578741036a00442fb81790db5029608884dd115d027e178808f009a03f42868011017222f438c80a509ca1ee434e84410d0e0d7c0b781e703c614cc24b802702620cd40f583c7013e17a408383aa82df02e441d87710491049e46080110e3a20c42c287d50eba14cc49188030c0618b435e86cb081903d645c80f5095211ea091c2fd117a216c008804d017220ec14e866109de094440286d909c2048a087c8c1016a02e445784530a1a209426388b705f205ca05fc0b5094501a60b880bf0d6500b6436886b165a22d40768a33082e1a345ab8317024e1c7425f8bff17d2183c35e8533116e30ec3cb879f03ce187456188d30eae10c4406851b05a207b42c3802d1492109462c839303b223b4471806906a60ee41d1407980f217a2051c8b900e6257c38e82bf087e22f423b863f016a0dac087847f016222dc45d80a309ae203426389290c19058e1fc829b0e9e319c1cf4157834623020aac033115d04ee460869d0f72183c278849f0bf5046e2138349068e08f40b74107842a0902080c71d118103d620088fd0aa500be4178879005d03c646080b50a6d037e346812681bb230442b86d70f89030606e80c1011d03761f288be818322bc05ec8ad01ba22fc06080bd01be22ac16e862701ba0c0405e80c1117e0f7c12b8329016a017c185852101e1037e1948493092a0fdc30180de81bb02f406088bf07be095c19480b5115a03d406e845510c210d445c40dd915a030406e846b1171037645f83df065202d406e40f59156017c18582dd0172148431380f182d60fe4038c8ad11760e5c0a0819300e2109a06fc7191179037631f899507f2133438c85cd0aaa22f2060c0c107be22fa060c0bd016a0a84060845511560b7445f40c1818214e411088b8818f055c1ac40c1816a14fc31f85350ba2063c11088b8817b18fc05a88af00fa01cc2758735017a14dc29f87270e521064316818f0ba214d205ec735016a02f445f88ad117605041948719072e22f421387d70fb201c43ba87eb032502f6301872907f100ce019807c816b21cc45c409d91661f4c39c409795860adc456408f80fa22ba019c4eb006622ca03ec8a900fa22e445f80590072023c460886f013a025c45d839507ca22cc245848d07ee0c8c29f823902860c7a04ec45300b222e404788c1115201f4459848b091a0fdc0e68322812f016445c808f118221bc4de88be811f0f7c45f407d80fa114c459407d9152188c45f83e50a6501d65198b1502a901ce1ef88be80972fa435f404998ca319c116877903fe058c1ad403d90d200f201fc26d0e22234201ec55b1082083201ac2cf0d060b0a016cb2d17fe194c237869500590046008804b1182189c27588b3117e22d445c807d048e023c0398395050e259c09c87cb0bee047c45e88b105fa0ca41d6865105f60bb402488ad034e031c01e803f006a0cfc26d853480e722e404788b5117e01f412380110096230431384eb116622ec2a088bd075a) (q (ReplayFast.packedGroup 6 0x22f445c84670c0d008600a88ab000e008423388b8804300544558645092e00840118021002a22ac0aa842b0c8a05ec29c862d103a10bc45c402380461a9c1f28926804722ac21587bd0f0a1b840dc815080430054455849700e6002c047882f104e0f9445780110bfe14cc312869d0f26055c45c401f82e2015a00ac01500e6230200ac08f0016001c00a8073003e22ec42b877d115e0044412858506fa1d7445c874f0ea2114447b401f802a002c00f8967115d007e45c88bd0636007c17582e507ca0e5c03980150016001c04788af0022143442d882500461e6407d874f0ea2008405c8111010a00ec0734021866a008427081ff02820d6c162869d0276046c46d402185ca007c45e808f115e00440aa83e50a1a01cc1758023002a001c4128b1516ae28cc2d9836b1066252c18b88c7189e2cb43a887530a46111418d8cd107ae0f6c0de8ad70a0a07ac1128bff0b16062434e813b14921c542208cbf0df6052c37a88e106fe076440c83c110d2197419e85dd065e08a41528371103e238c62c82f503e630e404f8628803f22c40058073016a00543e588ae802b01cc17788b700160bc400a80b50a6e13341fc8329047a22ec17b802107ca0bac00f40219172002c05a83f911760e5c266823d0a6e0ca404782f90172014c07689251179007e1cb808f0172001c04c8113003e079c411880c803f0ca431f8533093614d43c5878f093a0434018862d085a016c162888c802b22e42298b5702aa22bc2868a330b6620cc4a58317165a2c5432988c7116e0214047801111620bc41ed82f9187602e40de800b000e2b5c4af82eb07ae008c02880870042216427e89110b0a20c4416804907f22b0c45e8cd10faa1d3c436886b0a361d746278c6708de14cc24c81e70c3a137448380e917d2009c00a804f0082262440d81cf075a14ac021865d064a054c2338461197a1adc3bd8a49021216fc19e828101a6007c19d844318b20edc0b14021916e023c17883db05f222c4457845305d6008c028808712be14340428011162a02e40058007013222ec1cb80211176022c04782f905d6008c1eb895f02aa14345198833010a00441ed80b900162b5c06b80d5020e1c3c036818b013e313c01640218042017c03388bd0316026c0f58071028205ac0cd40218d3a1ee4043808505f202e4010853303ce03a40208067117a11e436a842d016d019e25b81a50641008645d808b010a125c24e849f0216042430388bd096e0cd415e870f084e0b1c414813f0446079c010402392be023c05c800b000e026408983690a66125c24e849f0046018c084871703e210b445d8535072e18b401882c51209014604780b9116e0be422988af0a1a039c08b811512be0214458800b000e0f5c02488bb072e0b4c028895f002215443fa81df0fae1f6403f875d03d614cc2e9810680a322f425b83bd12a2019c05381830721012600888591222161441883f900c21f543a9886d10d61d443ae869d0a662314220400b801601cc460400b8e3a22e2003c477011e02e403988c105e222e438e83e5011a0f5c17582ef07b60b941f28073118222e438e8c4f011e02e41788051116a001c02788df0082011c005855107da133419482fd115e2c5428680270092028c45e83ad0a1a0e5c112865109aa0c241f5870f010623ac07288b7039e07c40458799055e07ec2fa86da814722ec2c287d50eba010c1cd81c701ce0214030404980a22fa41f28b5702aa2b5c03988c111721c7400587c9136a0c7458a8637115e143451988330d1a0c5c24484cd05fa0fb41948b2d0aa2334445e808f000e011c45a8c4f017206f45ff8015097e13b424b849d093e292438a871702961bec45d8cbf0d2a0f34222804905be197419e85dd065e08a41528371103e238c62c81f30f061074561408d916202fc20d863f128603c43e487350a1e142c45e88bb065208f4046811d0ad2159c48280d903a21d7412e839b088e183445a88950d41023645d8397021e023a021c8c107da1f543ae871d124e129404e863303e210b43f380610211009e5f48b5702aa2b5c460871d0f9226d418e86370a1a28cc419868d062e1224596865305fa0ca466888bd116a023c05c81bd004e0004460850d05fa0ca466888bd0e3a1f2445a81bd0faa1d7400a827d075a059c0a78357011a0944387862101c9009e45d8cbf088a0824069841f127a009c45e81670ca208441f58918804f2ffc00a8049097e1a5424b82cf0ab6292432e86fb067a20642ee8629065e0ed41148c59054a238c1494015916a048c460400b811e001c02382e507ca01cc05c88af047a230445c871d0a1a257c42c885b117622dc1cb8925117a21bc10e400780a22fa445a83e516ae0f5c1ed82e500e6230445c871d011e02e40de815515ae22bc58a850d12be18dc0058a33063a20cc34683170912038c0aa807311820f94457850d146620cc45c895f00a22fa445a83d705d60bbc1ed82e50e3a313c04780b9037a0bc456b808b0086000c00a80170032269c08983690a661e2c3c78497093a127c03181090e2a009401380550c0e1c5c21688bd19a222ec0518587088a0e440528b57162a18dc3468317118222bc2868a33092e29240a5893d17fe1a542ad8c4f00160c7424482df11721c7424e849f0e2e32fc45d878b10b6215445b8c3b001e0ecc14b833d18b2) (ReplayFast.packedGroup 6 0x2ffc0948345042e086432f813317d2030c1b784ed08de071c34a83c10c520b040fb87b3072600da034c0e701120ef440081e100cf04dc3f44037819a01ca007c8bf12260f6c03e82f906360e5c27588b3010a00dc07b8103060e0b9c00780e700d2178c0458067084e00ec023880d06d208f40c0817f0d89015645f891307b60f5c03e82f918f628cc4198005117a0c6c4568397096e32fc2228cd11156313c01b83070bc6109c01d83c7077622c40d682cb01ce060c3bb830d00f20faa01dc427027e069c4928345001e2034107817f109500de17c88bf06360e5c32c82a3053e206c29683a70562249409380370101001645f84eb116606e4456801100fa22e41f9807f0c9e15f44bd8117115622ec65f8397000e31ec17c83d707b6244c05c803b033a04f40028085038a062c1c4869f065207e416a806f09d622cc16a88ab000e01fc1f9857d11760e5c01d819d010a01f405c82f9096e069c492812700320da42998159014e0ff415f8055010101be66780fb07fa0afc0508017028201bc16b842705660e0407340a180fa22fc008864f115602e462782f918f622b445d83970cb20a7c40d852d0142333c008864f115622b4042807d117e22ec1cb8cbf0d0a06e41f9882b019601541c3815b035a14542b740a18a4204fc187842701ce02841c040fb989e0044327868503720fcc339810b037e06b2002c07d115a06e445f88b9000e004432788ab0172313c48983db07ae0be463d84eb11660fcc2be88bb072e32fc03f811712f607a40ce813d038a062c00280110c9e22ac456808500fa02e417c88bf11760e5c342831b01f60d3c2f1852d0ec60c1c0b5852081f722b445d831b072e109c0a184eb116606e4008807d034e0ef4093834506d2022c15981b707fe2302002c329199e03ec66781b9117e01f417c813d0022193c45588ad010a02e46278c7b11760e5c65f81170d0a0fcc41584bb02920e0c15f82a3053e206c29680a10702039c159830f00de148400280cb070e06b207dccdf084e06b40a0800481030c3c290403b91761a141f9882b09d622cc07d803b01c6144418d8080827b004403e883701460afc09e41b7857e1102002c0331056004434284cf0c9e0fcc27588b300fa18fc28a822f08d2016c16a810b0bde0ff42f885f3000906b600884bf17fe13ac5ab8a49130e231c2e2803315ae0a3c18b8b2d00fa22ac0de8c3b115a28cc38a84b908de20e402c87b30bba06ac1b8881f019a19740c48869162a0682039ccbf117622f4668844503a1016661d8c4f05a1007600e805915ae01cc00e805915ae009c561407380e6053c45740739466146c5614059806622ba013c51b1202235200ec8b9117e22f418d8059116e313c0fa8cbf004e2fac5f482ff04320e5445784eb16ae103c5748aeb12ae06dc4568319083e194c596801d106e040402d808d04ce227431683c70792093451987870f2a0bcc04b84dd061a291a00ec02f016a22b45758ae90b2616644ab88bf072a22dc10c805905fe22f418d83bb0f920ef41a2805700e602c400e808906ce10cc3db885d059a06b433d87730ac9009e5ff84ed004d07d602c88af03db00442758043020e2d5c1f6840f009e06744568a330632025c20f8a490ca611544cf8b2c804f13ac45e844519a230ec5ab840f12ae246c11689070f661774457822d117a11146688c3b002212fc468865d019a207c1b8802683cb194c0f240cf819e121c43341e5883e114c5ab41df958608fa0edc44f035507363d981cc83a317740e841cd8bba07320e8c2930355073621d81aa839700cc20e807c838f01f401983e88377139c45b411789d6045a0dcc3df117d06d6275826100f9046e275850c804f046c013837a8357046c013832e81f303e4144414991720524460414b829622ba0d4c0f90821069e264808e834b1ad4047402f8c8600ba038c071011d00d601a83e0834713ac496419d89d625220cdc4eb0cd5065e2758464832713ac422418f8cc201f2034c25f00d1007e12d801e8123024403e418d89d624ea0c4c3b3117105ee008821f118103ce27580f282e71aa4008417189d618ea03fc07f090505be275893a82cf115c008416389d60c420aac011060623020a8c4eb0625053e2758806829b13ac299413b87f60042098c4eb0bfd00f601e83c0825713d40b4412791760e5c26480e6818f031c1ae411b823608a2091cb150c6d0046008807c8237009c152402180422302060c0c1118102f605e88c0816b02d4460411787322302075c0eb118101ee03d88c0822b06ec460411386862302088c1f51181043e18288c0821706a4460410789e6230207dc1cd118103d61df88c081e3062446040ed87862302074c5891181038e12c88c081b3242446040d791de230206ac4d9118102fe2ed88c0816f1b5c46040b184c62302053c44b1181029620488c0814710d4460409f8846230204dc86b1181023639088c081071f4c460407f8fae2302039c851118101b64b288c080b71c8c460405790aa2302029c86d118101463e688c0809f1f54460404992d22302021c859118100ee3ec88c0805b218c011c0231171009e1ef88be8047313c2918852804307d437c4015916618fc174400b915a001e00384531165001e0108073002a22ac24b800b000e0bc4457845306262454011811d11761c5c23388b88047)))) (q (q (ReplayFast.packedGroup 6 0x13ac5ab803d162a072a000c005117a22fc0dc88ad002201f40338001020e067401d81b9006600440008107033a28cc27588b3022e22b445f8005117a019c6688b57097e2b5c03e8bff019220dc080806d00b6028c61d8c7b071218b4214845505f20f5c1ed81710b0e22ac5248715036a0afc0de80850516171462780090c7e191c596828f09720c5c237883900b2009c61d84eb16ae00cc56b81b90022041c08b88b30c7e22b403e8a330e2a292445581bd165a12e42378b1502d2072c561402798b20e4c06683b905361e8c0328c671322170c3a380a902e61ba4360802b0c51002603e81bd09d606e40b88c3b146600440838117102e22b445f8005117a019c6688b570a6a00240b18ac30b86067c4838317004e0044083811700fa2c540f640279072009432e8b2d019a0ee414d87a3004e316201dc2f900de313c5618bff006606e42758941115a2d5c0088107022e2b5c519851b00fa22ac0de8b2d1492075423788bf000a22c40238869051e0c5c19b83c1097e16cc46385c507f2026c029804307da1f8c3f0839700d2334402b82030382070c37988270eae15d42ca82e107ae0f6c489803b076a18a403a804d043209c40e9829503b1015e01981b909d625044568b570022041c08b807d15ae28cc38a8a49115606f459684b908de2ffc147831711c222fc00288bd00ce011c1e08869097e16cc46385c5072e3344018852307ae0f6c489803500ee22b40dc804309d622cc1f687e507f2014c04d88ab0036015c03e81bd149225045968b57002200cc56b8bff0c52013410c82710dee01d45a08b430bfa13e40b9815704621edc10087450232226a03bc1f3007501be27588b30022041c0ce804307da01f421586450f821be4037860d08ce200c269406f813a2302034c00718f5015e0088ae915d616fc2c984f90b05011e2758b57162a072a018c07d037a001466881b9115a13ac5ab803315ae2ffc61d883900b2011c62c8393019a0ee414d87a300ca3194633877305b621740184047987628cc2758b57004d00ee03e88ab037a29242758b5700662b5c62c8393019a0ee414d87a300ca3194633896f13221dcc16d80a9006310dc03a402b95861172013cb15039605a2012c5c303ce01f40de8c3b1466001466881b9115a13ac5ab88b3002212fc0198ad717fe20e432e80cd07720a6c3d18c59162a218c0b48695020a2fa42df804d09ba0f4c21e85f308c60c52000c8ad037222fc00288bd00ce0c6c222839719a213ac4598b57002212fc0198ad700fa2ffc65f8001019220dc080805b011a028c61d8c7b07120e1431681170852115417c83d707b6244c5198171102e161c4558a49036a06f41458c4f0b8a178c0d6803b0c7e00bc1e38163158602a42e1819f11ea241c18b805c800322fc00288bd063622b41cb84b70372019c27588b3002201f4034814f031a188c36e84ab115620a417c80010d360fac01583fd057e0a8c40d852d058a00c43df87b707fa00cc56b81b9031a29243b6843900fa22b445f8005117a019c6278415002213ac459891305f2053c25583970636188c41484a7096e2d5c25f8bff0dde1bcc42e80250c162b0c0138237062e0514037805702f61f241a0869909da046c63d8cbf09d622cc02b817b099a0d043a4869518ce156c160804680df004437986ef072e01f40ab813b00de163c2c9826f08e207f4333406f89d622cc1a5801080631a2c216810d02120a6404c88b103e202942b38326805701f445681b9117e001445e806700d213ac459814f0dba19fc008869b096212ac256862306360e5c22086f30dea1bc4018801109d622cc45688bf000a22f40338069029e1b7433f869b08820634455807d06360e5c25b84ab0c4620a41f5828300de004427588b30372053c36e867f05061a6c22086f5031a22ac03e88bf000a22f418d88ad072e12dc255862310520fac033862f0c1600ac173810d021202641f1811480df1e1c458810905ce00aa018c52d006205b40b8864702ae02c40bd81870afe1b0c250815d02ee027a02ec839008f197401b402580fa13ac459814f0956188c0c681710f0e14d405888b103e223ac0f58047004a2562015c4eb116600cc0a78ad71586009c45f80110dea0f5c0c688ab00fa12ac311811b115a001445e80670516017445f838b058a001445e831b115a0e5c008807d047a2434294818700de050c32d81e303fa00aa037c91f06c101760198ad703720634524876d087222b403e84eb1166053c2558005117a22fc1cb831b0c4620a400886ef10ba105411b8b57062e051437b811b1156313c25b83eb12260f5c17c8c7b197e12fc5ff8b15081e238402e8cbf117a22fc023807701fa06c45f482d90d2a00d42ad8189006d017611683bd006a07f43d983f500e601ec02e80cc806f1ecc01b406786360e5c27588b3002201f418082f901720bb445582bf0856019c0a84069917e22b40038055946622fc00288bd063622b41cb84eb1166004403e8c7b05f20f5c1ed805508561f040078b1500d200cc56b8a33082e13ac5ab8833000a22f44568055001e2c5406f8ac30a3601f452381a9062e31ec65f8011097e2ffc1dd8091038e23841e0886905821ecc03980cd189e0622034c06900662b5c20b84eb16ae20cc06f8ac30a3601f452381a9062e22fc00288bd063622b41cb84b7197e) (q (ReplayFast.packedGroup 6 0x1343e54099809a1f2204bc04d11f502460268550811b013406b4089809a17da041c04d01a90206026883680fb0134051407b809a026a03cc04d011901de026808280eb01344be4073809a224202dc04d00b5014e026805280df01340644051809a0142027c04d009d01260268048808b01343e34043809a010a020c04d099900e60208045007101b645b8c39131200c2005c00b116d0196627806480bb0ee402e4069935e22a2033c62d05c501960c4834d0cb9017644785e1055606aa02bc09500ab145c0be838f035501361ef88be806300c445c404790762fa201ec8bb072e24bc09f815e80770fc445740379162190408940318a461532013c8b9189e009a016c30b0ada22aa011c2d10fe604ba005cc390059000645f83df000222dc45c80c9006e002c01d800f1585002e2758b57000222dc01b889111720a141478317117e03244b38011001631ec61c84bf17fe262c2e28523189e241c41c865d019a0a340398011117e01f400088b709d622cc45c800b18f630e425f8bff00662b5c01b898b0b8a148c627890716ae2244142828f062e20e432e80cd051a03244b38cd102ca059c4bd8053003a2cb401888ab037a29240ee829b1466008c0b4845d158500c645f8001116e13ac459842b07be11544898047117a00f445d80310a7225dc22482c511e222e2018c8bf09d622cc3228011000222dc1ef88ad00620e7403e804d05f6244c448842b02c605c40f08889031e22e406487c112f60594029812d08661d3411888270dc500f627588b3117e115401e8001116e22fc27588b307be02b422a853907ce22e201ec1510926232c45c4031802212fc5ff8001116e00dc45f84eb11660f7c4c585c5008e33440788c7b18722d5c5f4803d00aa1a544318031051e0c5c46984ed046608ec066828d00460a6a018c0ad006203a40cb403d89d600dc40b8b57007a0c5c58a868c807b13ac4598011117e000445b83df187212fc5ff8be913161714023803d0d2a218c65f8cd101e231ec46984ed046608ec066833d00460a6a02ac03315ae2b0c0c68a330a3600ec45c4047806613ac459845508061e8201ec001006e22fc1ef803315ae2b0c0c68a330a3622e401dc8b7112213ac5ab80c912f60594142816700a6007434c403780662b5c41983a5146629240c6403189d622cc29c853b016e02d415380dc805f06ac3498370805722dc00881171066198c015401d8d120072012c0cd004900ae0aa8a32804b0a34039401d916e004407f87a90375003e27588b3116e00cc56b801111aa146c5248a330b52055433181a28013156c0c44001800222e2002ca4700662b5c561851b09d62d5c03e80910a4a025a000c8ad117e01a400288bd09d622cc0dc8b5700662b5c03e8001015602bc05985390366232c08b88bb197e1c6440b8067004a00242158645031a1f043ff81e114660154561800f0a3603240368a47187606a458a831701be007441c80590f6601cc066839302d2071c292850f06de11ac07585ef103217ac0eb81750b7e13fa004c8ad117e001c0048ac2804b0be403e400980fa22b40dc88bf000a22f427588b3000202ac05788cb1176019c6278a49130e0e5c0598117036600cc29c8b57002212fc56b8bff11aa00240a78623110a1e0425588b1118e07c441485c5004a1a6457581af10ba158c2b088eb0cf626da012c4eb16ae06e400080b3022e02ac4598539110a0a3c18b8b2d115a22fc00280af119632fc0348011097e2ffc4708025004e1ecc03980cd0056197458a81a0801329240198ad711aa01f445681b9117e001445e84eb1166000405580af119622ec03388ab189e06f422280b3022e205c0d98719197e14e40348cd116ae004425f8bff1466006c02a81b5033e03242e28317187606b4292878703ce203458a822d01f20022015c4eb1166188c4688c3b01b2101c0bc88dd1181009e16782e10a46264a012ccbf078200941708036804b2ffc1e0886903110026483805c800306e400088bb117e01f417c8009002b0044083804309d622cc03e80b905da22ac15f842b03260644460400980662b5c0dc8011000222ec083819d14662b0c28d88bf115a0f6c1eb807d05f216cc08b84eb1166010c1f68cbd00d2001466888bd16ae12fc5ff80150a76028c4cf806f165a0a3c46388ab14920c5c2e281bd00360754627846f11c200c4004852305c219743d980cd103e05f40d5837119be33841ba8251101e1f7c001836902c100560198ad70372004400088bb020e06745198ac30a3622fc456807d05f2045c40b804300d213ac4598b57097e2ffc0b88193115629240da81bd0036067c2e28c4f062e009c312802b005e267c1428015028e10a461d85870b86241c0128b1503d900ae03e88ad037222fc00880011176041c17c8033033a064c455801b004e079c406837509d62d5c5618a33037a2b5c08b88171492067c18b8c4f097e2ffc0da85c50a3632f4034800519a22cb40d681d50a4611bc1bf88e10f6600242ee81da804f13ac5ab8ac3037200cc00880011176041c0ce8a3300fa064c45581bd15ae045c40b8a49033e0c5c45f88ad189e12fc5ff81b50b8a0be400d851b1166010c1f68cbd00d200146688787165a075423788e10062148c01a87b300121974066881f02fa06ac1b88ce10b7a1f7c05f400980fa22ac0de8a491466) (ReplayFast.packedGroup 6 0x28cc32283ad0046001424c8907158622b4309831b004a0f6c1eb865d131200fc5f4833705f6227c0e38129016a031c064804101020482011c8af09d622cc00588b9117e095c00d88bd023a007627588b302a2115424980a28037006c27588b2803722bc0058645117e22e403f801b0c5a016c24986490122174c4ca401b917213ac0058645117e25cc24a849300ea21dc04f801b0ba2027200dc04d0645004601988ae801f003c45c88af011e00840058645017222fc0ee804309d6115405f80a3115a16a424980a70c1a0f6c45b808b101a0be400d80e507ae0182007c02100ae023c45784eb16ae2c5409188bf002222e445b806f00561a3418b898b115a2b0c007800b004e2cb4329846f0932148c45d82570172259c0b7808901c6089401b832903c201e41f580468023001c047800b117602e417c82dd05460a7c1ed816f07ae22b402f8397103614c42108071061e04fc0738379084d002e457800b002222ec02183291172027a008c8b9115e22fc005831b117a0ca445580ed0166019445b400b811e002c03688af00662b5c03484eb16ae2c5451988ab037a292400888ad000e023c010805700da28cc4198a49130e02ec58a868d115e13ac5ab8317131622ac45f82dd0102002c45d8043017222e404c8b2d0ca606f401986fb109e126404888bd075a334418583d7189e02a4151829f05f20f6c56b806300be0214298881b00d601840a98be90212039c3bd86b7127a0aec15680d3035e0a0413a8ac31876319419d881904da00d4609805c802322dc61c88ad02960354010808f106629244c380bb0d1a13ac5ab83171316126445588bb0022010c0198ad7037a018c04880df19a202d45968ac303960cdc02b8cbd007e008c3d988bb1172019c66f8ce10b2e0dd415c803b039200ba005c021000e023c45788bf00da22ac05c8063001622f400e82f905ba0f6c040829f05460f5c052818b115a0e5c0428531061e04fc073847d084d007645788b701b2025a005c021011e001c45f88af006601b451988331492261c05d8b150d1a13ac5ab831715ae01a44c588ab037a002c48d8815081e22e424c8079116e30ec16e80c101022cb437d8819066e00fc02c801d016e1c64456401d8042015c40a84eb16ae00cc37d8819010230ec45b8c4f06ca246c2228ad719a2194417e80a90082187c65f871901e203243d98ac1019a2fa440f827f0676032c04a8690801700840478057115e00cc45f8257023a05c41d6806d146620cc524898701762c5434684eb16ae0c5c56b898b002222ac18580b9037a018c005808f000e008445f806d115e22ac03182dd11720204039822506c6085c05b818b068a22b2005c8b71872035404d809705fa02d4668822509aa2cb445c8c4f07d6034c0fe879b11d61bec0f280c300a600740f88819093214d40b18337120e22b456181e70a5600fc41d81c900622fa400580cd0676223c07540798042035404d8097130501ce04782f9115602e438788ac80db22fc01088ab00e607bc0f8825700f222ec45c80830d46047445e806d115d020e29c878080f322e40ee88ae80e701cc45d88bf117207744574073811e008445788ab01721f9c03c8073117e22e4037896680e7023c010807300c622f406a88bf075a0c6c26a82fd008101e6003808f0042188c4558063116e22fc16e88b9029a02040ee848b091a02ac45e8225063607ac38c88ac80cf00fc033406d80fe066a033c057004600c40e64065800e023c12b89450541015e63d800680ab30ec431840500ad00862758020806f313c61c806d120e0092016c8b90a46313c35f820d058603d2010c08f004222fc003802d04ae0154040808d116e25144558455006e22e202ac8b1004202d406f402d800222ba010c8bb004222b445988b10c7e22fc02a825700ce008445888bf1166015431f802d00ca1fac3514065811e22fc45d88ad072e18fc457862300f2020c45b82f900ca0c044ca4079811e034406d806480cf22f4192816c80cb188c31f8007016a19640408327132a02bc29d848b00e9015600088ae807b22cc0568066806f22c406b80b0804322bc45f808f000222b44598007116202d412b8055116e0be405e802101720c2c02f82dd0a42020415180df00820ccc45d823d072e00f418786ac804322c405a88ab006e008403c88b8804322ac010805b11710086459832d004222e201bc0df008222ec45c80011166095c4588037032a173445e811d0f0d0156458808d004f02d404d4009989e009c00481cc805f32f445d8c4f00ca033402a881f019e178401740eb877203aa07ac0310049001e4568007117d03c661d88b70cba0e4c3cd827f02d206945f4405d987604ac4348393012a101402e40eb8b5616c40754037809a00da076c04d07e5036602680d8805701340154015809a0052010c04d0041003e026800e818301340604061809a018205ec04d017902d602680b481d701341a840e9809a04e2071c04d023d037e02683f881bb013426840d7809a044206ac04d021d032e0268124819301340cc88c0818701340b24093809a024a05fc04d134502de0268540816701343fb40b1809a1e42057c04d0a6d02b6026897e8157013430240a9809a03d2053c04d01d90296026880a8147013404940a1809a1244460407f809a01fa04fc04d07d9027602680e28137))) (q (ReplayFast.packedGroup 4 0xbe4322853b0c5a22b403e864908b618340208533096a17ac17e8354803f0074457401b8042023c02b84eb16ae004456b88b3117e003c52383a5000a22ec45c80770016013c37c803d051e0c5c4c388c7165a0f5c62782f907b6014445e83ad00920ca412b8645197a006c050801f0a76257431688ad158601f445a8be903f2119c324880311aa18340208533091212d417e805300f628cc0708039030a073c57481530d3222bc58a80ef0ef624f42d48131038e18940698135187614ac35f833b07a223443d98054803f001445d84eb116622e4005801d115d006e27588b31172002c00288bb0a7a00744574005811e006c45e88b9115e13ac459800b0c8a22fc12b831b023a03cc0028523116e0be4129801f117222bc27588b3001622fc12b801b117a047400e401f8c2621dc45681e7072e1c641168029003e24d4043862a800b22bc27588b3001622e445f8257003622f408e8023003a015c04788af09d622cc00588b9002230ec61c82f916ae2c540918ad7001e291c1d2868d062e22fc12b801b117a04740798a33063619144c5861310ee03a44568ac3000a0f6c0f381c709320cdc01683d7018a2fa2011c057011e001c62788af09d62d5c58a812300222b5c459800f148e0e9434683171316002c45c88bf04ae006c45e811d01e6) (q (ReplayFast.packedGroup 3 0x1465e88bb00222b5c4598b570016205c457818d131611544568ac31466146c11b83171172003c006801d001201344cf40098126037405f8a470fd62cb434c8493079e3344050845d09321b3c1ce833700960022005c00712ae004456b81df12f1001e00388b70016001445d8045013e22e2005c4eb116622bc0038005116e002c45d804f00ee11541f388b8800f22e40038005117622bc006c043013d001e00380051176013c45c808f117e001445d82f9002a22ba003c007011e22fc00288bb00a222f41d684eb1166002c03b804f00920ca412b88b9001e006c0068013053e081c113852107fa007c04788b30df2) (ReplayFast.packedGroup 0 0x22bc00084eb0042023c02b88bf04ae001c00b80190cbe018c4d389570006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040000008000000490000000000008000000084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040000008000000490000000000008000000084000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040000008000000490000000000008000000084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 123, 172, 175, 178, 207, 234, 250] 0x400040000008000000490000000000008000000084000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
