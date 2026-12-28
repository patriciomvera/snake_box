import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf85e925a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdbdb024a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x110e1a268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x129822)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x138840)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x115623444)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf05d9256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb4d62234)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfbdf025c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x108e0a264)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a8a4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1025fd260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1288a0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd7da8248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x154878))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14426)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf45e1258)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xb8d6a236)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x128649276)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x111e1c268)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c54869)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x106605262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1005f93f0)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11762726c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c678af)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xba15426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ce12422)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844f821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf25dd256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb6d66234)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126645274)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12f82e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe05b924c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd259d338)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee5d53a8)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xb2d5e2ba)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x122e3e272)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x19626c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff260)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1348b8)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbbd702de)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12a64d276)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c638a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11161b268)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcdd94242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe95cb252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x11de34270)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xff5f73ec)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10c611266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0xb5d64234)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x125643484)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622b448831) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121e3c272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1a625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10e615428)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb9d6c236)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x12964b276)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfb5ef25c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x107607262)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeb5cf252)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc728e3)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1308b0)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe45c124e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x117e2826c)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5388f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613424)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1101a1) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c8a8)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb7d68236)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b846)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfe5f525e)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x114e22442)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0x123816)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12b826)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x11a804)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a844)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x11be3026e)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x110619268)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf75e725a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13c8c8)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb035e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x110e1a432)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcd593242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd219431825) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1298a2)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1388c0)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7506a)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xff5f725e)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d459893) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13683c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x133836)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf0dda256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x125643274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf03de)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdf5b724c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c456891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10960b264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xecdd2254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120890)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1025fd3f8)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10e615266)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb956b236)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc05792f0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfadee25c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdd5b324a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15787e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x111e1c436)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2b45588d) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x106e06262)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeadce252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728e3)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x130830)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe3dc037e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10d613266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c828)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126e46274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12f8ae)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe05b9370)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd2d9e33a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeedd63aa)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12363f272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcb58f240)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x11b62f26e)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10fe18268)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12d8aa)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13c848)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e434839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbf57723a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12e82c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63cc71873)) (.fork (leaf 0x10f195) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b1360)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11161b434)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xce595242)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x105e04406)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe9dcc252)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xffdf83ee)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x116e2626c)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ce12266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f821) (leaf 0x149862))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf1ddc256)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x125e44274)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220438861) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdfdb824c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456831) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12263d272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x102dfe3fa)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x11a62d26e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134838)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12689c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1328b4)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a824)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x101dfc260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x128820)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11862926c)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124898)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10de14266)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf3de0258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb8569236)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13b8c6)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfedf625e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12781e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11562326a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x123896)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1a233c668cb)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x11c63126e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdb5af24a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x110619430)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf7de825a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12be50278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x261c1c74461924a04d4230446984060a2a233c6d5137e1b4a1c9c85910c20e4c49044658cce22ac3f64463833a246a230c3df07a106660cc891a88bf18ec309445d90b2248222dc5af119e173a224c711050d10e62d7892488130a7c20440c7818e142449044378d2e195c35a439386460e4a1f8c21907e110d648b84430b0615a2219c8d10b9d10c614885a709f613d2217c8b1112910b60d5804d013510ae28c82868853246c0d5813b033d109e48c85170ae1109629a83ee884700244748867118e23ea210c6d7137a1b6a20fc9251136272444b441d8fc21f8c143441b8dce1b841454419919a249220bc91d08861b9c35c4413864a0f521f9c75b07e510463cf87991261103618082eb080f09ec13e828487e71d7c14543f184220a121f7c5170fc613d21f5c9190af6269c2ba43e988020f2a1f1c6f50df20a1a13cc27904ee0a121eec3310fbe24821e1c91f0e7a080c3a043bf8496094414443bd9b26368a15ac2b517b50eee15a8bd887730ad45eb43b7856a2f521c4c2b517a5036e06d8af686e7036c57a436d81b62bca1b4c0db15e10d9606d8aee854b0a945744363854a2b9a1aec2a515c90d661528ae286ab0a9457042b385662b321a4c2b315950cf61598ac8864f0acc563432185662b1218fc2d514ed0c6616a8a7486270b54539431185aa29c2187c0d914a90b161628a44861b0b1452142c7858e28da16ec2c714690ae651382dd05722862184c2dd142900be486802e83e307c4336892085fb082c1cb42fb923215ec4cb857885cf12e4477861a85bf09cc14242d78a2215e2169c57f0a02159a161c4e109c624c2160c663106a1a5215ecbed0cfe2fba15acbcf00022f42159cac105222b0a152cadd0a3a2b7a151caf915f603be07789170a76246206dcaeb052a2bb2005c00b153e2ab2005c2df01b60b5453c82bf14d60b4c52d82c514960acc15282b5057a0b04151800b1b42367c4ed400b801627a2151c2a313ed0b061608a00857b0af450742b5856a287a152c2a5145d0ace1618a3c81b70b5415f80d9058a0b1c5458a8d14fa29dc5338a6914be295c5228a3705ae0ae41598a171432284c50380db14090b5e51382d714450b7e5478a9c85bb0b74501828d14090b761598a0685af132448a42d594da0a4c53742bf81b20b4c52c40d985aa0b5c15f82b9056628a45158a23142e28645098a0701b2281216bc2c714710b561628a4685a70b4c16382c314750b4e1628a48858f28c40018a32858b28fc1478a4085870a9415f8a2c854b0ad41528a1c856b0af415a8a0c857b0b0415e89fe85830b041618d9f1b3a2762161c00b13cd0b0615189f4857f0a9415c8a1a854b0ad41528a0a856b0af415a89fc857b0af415f8d9d1b36275a15fc00b13c90af615189f285730a941598a08854b0ad415289fa856b0ad415c8d9b1b32275215cc00b13c50ad615189f085670a944fc82b3056a365c6ca89d0856b002c4ef42b3854627b2152c2a5056636646cb89d28567002c4f042a593de0a8e48889ea801724344ee40098012263c00542a180122634005429f8012262c005429d8012262400542978012260400540078012259c0054005800a25040034295800a24fc0034293800a24f40034003800a24ec0034001800224e40014291800224dc001428f800224d4001428d800224cc001428b9226243c4964289922224344954287921e244c4944285921a244449342838016242c004428180162424004427f8016241c004426d80162414004426b8016240c0044269801624040044267801623fc0044265801623f4004426391ee002a130c8f50015097e479800a84bb237c005425b91ba002a12ac8db0015090e3e7800a847f1f3400542338f96002a118c7c9001508ae349800684471a4400342078d1e001a102c68d000d080e345800684031a2400341ff8d0e001a0f9c685000d07be341800683db1a0400341eb8ca2000a0f3c64d0005078e323800a83bf191400541db8a62001a0eac52f000d074e296800683a314ac00341cd8a52001a0e5c527000d072629280068347148c00341978a42001a0cac4af000d0646256800682ff12ac00341598952001a0abc4a7000d054e252800682a3128c00341298942001a090c49f000d046e24e8006823311dc001411788e6000a089c4710005041e236800681f711ac00340f388d2001a072c467000d038e232800681c3118c00340df88c2001a06ec45d000d036e219800281b310c400140d7800e10bc00240cb800e10b400240c1800e10ac00240bb800e10a400240b9800e109c00240b7800e109400240b58006108c00040a98006108400040a78006107c00040a380061074000408f8006106c000408b8006106400040718012105c005406f88260022036c411001101ae206800880d3101c0044067876e0022032c1d50001018e0e9800080bf0744000405d8396002202cc1c90011015e05d800080ab02e4000405180e20012027c06f0009012e0368004808f01ac002404580d20012021c067000901060328004807f018c002403d808e000201dc03f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11ea266c4cd1229135626a8914899f133c48a44d18c32246a222c4d112291056309891a87cb183c48d433d80121052189c92110b20f94355402d805a24742228916858f0cf41898ab9151e2a7c5518a93058e01fe53d807f14f90c4e54f83128f97249446785af0dd51f26183879d05d91f1e59585871659119623289208f830cbc142443b851a1a6c22a843a85af24642bf82d68f5f24641f581970b060a2a3b9c76b0ee624c23d6c39512451d9e3b38a2486270c4c55346858d0a359a3d2c6851ac915062a08a508e731ce453045738ae6246235bc6b712391e8e0b0895102c91d1648f8301060e2474333874484a731041298c428bcb2ddc2f28b788ec332443b08c928bd72ddc2f58b788f432ed42918bb28f3f2e145bb896516f11ba662086e918851e6e3b689308f33126c03085ce8f270ba44a782f28f1318ec307423d8972183a11cc91d047a250c11c445988b224523c0c3af07191cc620d873105151dee177896f05d10e361ca8971071919063ae8759126110ce24c84328ba7110435a45238c82245218cc14f029a0a12187c49909990b562918924857f246428d85708567031c0af40e1923a038407d86b2854b0a3421d40c7818e245a06dc5130bbe174a06cc7010dfa0a1a005c77b0f02036c15282c515b60acc18c830f0016036415f82d5157a2afc547878914f62abc0438a4c8f132954534878914fa2ac452f84c312291e2653b8a6514ea2a2454c8a9f15510c3e1878a85151e2a5a18cca8f06322a64555800b157d1e061518b048ef72c1c58b434985462c0a162c3490ef60c4c55582c506322a6a3bdcabb06262a7c5534313858a2a3c54b42c785722a02162c2b9061e2a1a15cc3130ef61e0416282c70ece0ae23c0c54114a51dee39c8a628ecf2454510845914451d965e0800717851d8e5fd800517f91d5660487551812085c6054755923a1a746054753922a332c3e28ccc8ea3245c3a889211a6e217469c47519a6e0e8c69c46858d0a358c1f08d608d0b1a1449247479b060a846c2431f9b1600246c64319861e2a2418f8739057e299a187c3190e8e150418747478e7229922a0ca4d00b6293a151c91715f20a8c48d854115f51cf628d86350bad1cee5bb818f16f11ce652e849b14bd116e28d863508b506be5d181af17491cde1498288843b07dc10e81d68e6b14442bb47318cc21af2397c91d0d6e1af422181ed05151cae3d487a712611c962f085df08350786000820f03c2075a390c84710591c7668d83791a391c6e48a848d099e05fc2ea4711923215d40cb810705151c3e48f8259138a1d0a386c9210fe226ec3f9470b922a05440c884ce84b31cec48f4197923215c40cb857484af096412b82888e13246431f85150ae11bbe6488c930eea247a375c9251126271444d42df84de0b7a17ec923075a0bf21f0c3e10dbf0f9449043cf879e24922b1c563122d1b6e180891c81df03bc2a0891a8da3239c49843e5915e0f944924133826204cc14246cf873a0e9449746c582660122361c07500f20a12358c341067e0a12357c7c51229048648a84d102421332356c73d123d1aae3f689208d5305e414446a7835606dc30846939a3620e468e41638ee21ddc145415f82be25140b143a38746248a2b8c57112311a46491839512ea0e3a347c7ad0f7224c2256c40109590f761ee838e8d1b164c2c7893088931c4c224468b8b5a16ac344c69f050d1a1e323851b119e107441146859ac2358c459891e8d07246c31b85af0c291a062f889308cdf20ec42089308a4f1ef4293466d96622d120becb7702fa2de2335c535084d197e3dd87968cb712342ea462d8a3218b226bc99509ad195632b87428ca3246c29b86188c9f1d1448f464d90da178a325c67d10d2119a324c923066e0ebc2e546478c7e124c2db849e8c8b178c49044879186121a0cdc19b123518f61f381628c730dec4974631919e144c2e785d70926076c316c8cf083a188e41389bd105518761d5892e8c0f14f42fcc4fd09e9149e32185268bc7248c1c689830721142649183ad0a11172e1c689228b83352c14e8d4c8b7f23ac47d45bd92c2066a1c9c393124515be68d8d1d108e2124145456b912e26d444e447788ee248a24dc49b122915966328c788abf336414b8cda8a5b35b429645478f7614ee13882e88a630cdc1e5452f8ce60a2a254c4a91aed14b62548d748a5720cc41889308a5314d428b84308a4f23a447d4525918e22fc498452387a6257c1e54223923a081411186b2833b246c0ce895d0331148648e81ed03de1aca28fc5df0bb11426191838c89f323ac463863d11f513ce48b856303961582278c825139e20a2234c15908d20a2a277c503051513b609a83ce88d3247423482070d6513ae195892088d3056423444e18a6e18b42c08578898f16042c2893086ef346c1bb8d1c898b21c41c644af8dba265c36d44ad826a0f52255c91d0d6a26fc35944a99ae20a7c6b944a78a36208a252c63f093d128e2dd85b9050d128620e8892893f233c28d85ce893b184c4da8618892f247437288530d6d121e4658930890b16dc2d9828688f325f4175411d823a246223bc85910c22484195838e88eb05fc0e6828a88e715c44d5857288e31b8c372893088db19843594437886e2472235c9170ac226ac2af4203923a064420d828b04061aca1c9c8610726) (ReplayFast.packedGroup 6 0x1272486c1f903ad242e4928401079619ae0a5814905090186030804d0cd524263e983dd07422482483c029120b03c401249038962184a480c7ab123d23fe1128227050923f63ed87dd050d19de23885e7083519a633b881a83e307c4334891c91f732846428c6718e107960f288f9923e1e743564873923614dc310861690df33ec68643b999da33041dc486d992e32aa42acc6d190d213e6368c809087311c62e4841857a30c2417cc1d18611d9660e8c368eab1d943aa47d996fa2e4a3e8cb7d17311f165a98b668f432d4c5b6435586aa2d123cdcb0d16490a8e1518b1e8ef32c3458f47538ea61de44398cee8ea71d4c67e47798ef20ee44378cc28ef31d8c4368cac8ec71d4442a8c988ea30e244278c8287130e244218c6e87130d744208c5e86bb0c443d08c4886230af43b18c32857b0af4188835d07122f9215ec2bd183d0c463a38311105e2eaa3a3c6850fb22e52342c62d0fa22dfa316c3650f8a2da21b2c3650f362d521b2c3550ef22d1a1aac32106ca2cca190c2a306aa2c82151c32105462c3a303c91b0a8a18ec25a860e8817029c047862c86130a443ee85b90c0d02ce20580b285730ae455183090ea22ada190c2b906421d1c55245c18b821a12442c8850d0922562e0889491ef221444a48f59a3234a2479cd171a5123c668c8d2691c3345c69348df99ea342246eccf51a0d236e65b854091a7323c65248c9991a3292461cc8f194523066468ca29177319463d48b7987a314a459cc3f18a522be61e8c54915330fc62a48a5876e30a215acb9f056922865d082b4913b2dd45c4489b96e62e2244ccb7517150dce5a68b5e8017002c59e42b986e60ae4541437394fe2a5218fcd7b063d0d8e6bc831e869335ec6bf430d9af235fa162c2c5164d002e162800b16510b1e1868b10858b22641a4837306c60b1c1628ad891330c3458a4897861a2c4a18fcd7d063d12a66b784a88d0b357c34248959aba1a123d2cd5b0f49224e6ac87a48b8334d42e048859a6617023b3cd310ecd21f669787668e7334b439c475390e633aa2a0ccc90a810eee66383ba8abf33142af875319a5157e2af8ce090e721bc4398cbf0ea6333a439c55f19b921be654886d992a215663f884f98d6210e62d8841988a1e866178763857a306a1dbcbeb076d0db65f4836c86d32f9c1b4475597c60d7215ec3890eaa1d8c5f082bd17e11d8e3b18bfe8eab1d5460642b597620ad21accbaf06b10c9e5d683268ecb2ea41884389905e0e243b28ba70f422eda3b2c765178920be5c887d996f61f465b287c596a21e6e5a18779965e0d9658e835585462c2a190cab506110a8e3a882a306ca0d545698ab306410a8e1518afc8ea32a843a3ca7f15210b7650982dc877b284416e431f877a0c7c3a38d88863f0c7c6c843bd877a1d443a38d868ea30c7c6c745c18b8235243a88d3e8b8317046a947678ece351c3a88d3c8ecf17046a847398e7235143a88d3a8e7317046a745418a821d4c66b45418abe33921ddc3bb0ea633521ddc55f19c50ee61dc875319a10ee62af8cde876f0edc1dc82bd17f10ee63b18c06876f1d5460a436d86da0edc15e8bf6876f1d8c602436d8eaa304a1b4c36906da0af45fa436d8ec6300a1b4c75518210d761ae8369057a2fca1b4c76318010d763aa8c0e856b0ad41ae87a1177d0d763b28bcc86b30eec1ac87a117790d663b28bca864f0ee419387a117750c9e3b28bc886230edc18887a117710c463b28bc6861b0c341b682c715ae0d72186c2a316010c26184836906b20c9c56a430985462bfa16ec3110e72150418682dd06121d9a198c3310fb224823b5cd4110d6350a3a2ccbd060632ea067c7c5122902f614880e9019e02f239acc9119261bbc3cd47218ce61c82329c0010d4619e4329447f923e22ac3a2447b851e11fc23d46af923215fc39a4049851e0134024440f8d5e1de4177421d80020872150c91b11de08f20dcc2a10372103a2fcc2910bf11b161478061009119ae14786c4852f0a5c3b587d08b7f0a4407380d10179002600485be8a4f002429345478cd6246227cc7c50a8d109600484f885a70b4c48b42c1800a0b021f7c29107dd0e361488424809f0e3449140418082013c15b419f9236066c4aa819e903f190c004886f0f8623ea294c7e30a5113862708918893b127448d4073852601ca2bac575123115ee2bd891887a30f4449243cb879624921e9c3d3124915de2bb89188af315e448c45698ad2245a40dc0010ca50a7614e88728fdf1fbc4904819853e238234ac0050d291ee6150840e8c2b185448d46118c22246a3a1c743123d1cfe39f891e88471ee421141d78002075a3a0c741123d11be001846e902b0a5c3e846bd8d7a247235dc6bb12390d9e1b3892090230a4405e4533852a14ca407c28f009108d611a891c804b0a34012436b86d6248208ac11512310e561ca8922871f0e3c49143918722248a27ac29109e9073e00381ce847708ec48e4237846e2472405c39712451fc63f889208fe71fcc49045678ace245a359c6b3123915862b089168feb1fd449046b58d6a2472401c2a111f11ae635c891c8fdb225c49247eb913624923f4c00911f51f9e44989248c2f185c48d47e58fd624823efc89d12491f3e44c89248f9b225449243cd879a249230cc19f123506860d0891a89a7134c48a4613851e))) (q (ReplayFast.packedGroup 6 0x34ac6738ca718b22e3c5008c7d13b217cc246889b093e0ad448c8b1b114a03b44c583ab0ef222dc0ce8b37170a15940de8b49173624bc5ab835916d60db45c08c25172e30e41938c4f06d2318c6108c35189631844a08d1b06f634721c9c923146a246c48b839305b2089411389fc8727053432d89171246246c1c980f7090e08944fe448781da246407b807d0f260bac0678301122a247448f8457120209844ec89fd0e16288c48681f10e850e4e48b892312360e4c112822713f90e4e491807d0f260bac4d585cb019e0c0448c886b122a247448f845713de0e4c48088a704c21b943718731091a1c6c26784db090d0b6603e879305b20baa51ac21f14170c6c3c9465b9246246c32d8225044e27f24fac44d122927ae33982c08d73247420d86b905150bee48c857f0a1e0bea4ecc91d083627d24a0cc7719122762487c91d08360a2c33186bc8cb7053448d807d0f260bac067831b0602245448e891f1202245c16c8861121e248c4c58941119e282c32d490f923221a44f54861924628d448e89231356262c487863110d621841468453088227f435a81f103f528d648c845704c128ce3e987ec9463233c6b542619232143c13049fb919e077a16cc91f0602033c49182d9145e27ea4f9c9f30d7928be48e86e713ed264624c85da8ad30ffc1ea42d3922e15fc28082d3132215a2516c39b125d12be48d81c1095d28ae094817f099d28a62bf828a944f16042ba4a259a2a23d44e98d231a4a0ddc6858d0e9447054c08d84ce82572cac0958b2c94432ddc2f78b78943f1f1c58d8778943b124c2e742b9951e0ae21dec02d012d0b761de802d05b9026e6108c3480832cac2c68b2c8077026c04b804100760a2250dc09b0076025a50ccc9105a2324a50bcad1018e2b3a50accff1a1d284e186836294232d3c5ab4a0f9232143c2eb81d30af1281e1ef83d493d7033c4f58915091a115c50384ce941b05fc2f48471052e24c22f9cb770be62de24f5c91f08360a2c4f586dc82c732440b18c92941706540ab8740941317540d185ce940f054c2624a058c9e05643564a038cae206a500c14d1246246c48f8137027223fc3c980cf11a22454110849907e619f43ab49ff83e203920a1c143028a0a124fec13702720a124fdc90f123127e622686d693ef24742218861135d13c60d181db09e1277e65d8901197927765ee81f117bd1ade33387f68c3b13dc27a422191a2126421981a30ba9053648d807d124a277430e8925123601f40a6831b0441053648d892513be24740a7814d13ba02dc05c841b124623fc4f887928c3b0f2c30e831b05d2087c491461d87f60fdc48d807d0c3a0c0417582131245187605b80b9123601f448e841b13e20bbc17c83051202245c22186b710c227dc491891b033e03b40d4861d072927de48c844f0a3621a42c1857293e3033c210844d1229276646988fb11b632cc46e83bb13b1277648d807d13ba0c04175821312452776492891b00fa24744f883cb079a0ff420088d903560f7c1fa819f123e248448c86670a3621a42eb85cf0252249c41286730516277448b49f585161cc433089f393221aea4f8c9250276246a4f7c0cf0dae27b622b891493d719840f9864e898b1c2c3a04261923215fc2bd857301de13120efc5df12d902ae0ef8261126102965588aaf014a02ac14449e989ea0a1a338c28b07e619c43ab49e781de245a4f2cc89193d278e64f8cb293c3248c10f8988895f03b40cc42d9923a240416c84ae93bf01f418082eb042a083c18c49dd92420f3428188590626272c3f246b98cc61ae2071c56101c6159a4edc859082d27664708cf313a6340c4ebcd131a452756076891893a723dc43e84a911260c34296836293a3110c48b49c781be03ec26749bf805a12aa4ddc5e1051526e60e2892e84430ba4110821b063126c629a8539050d21c65ab8b6a8e5f243c49144af923a1b9c05b80b9095e113c36b88711016245c430872e935f1adc4db86b89357248c1d7898a8c97115c32549a3922a1efc48a849908ae13320e8c6ab03a21fd221fc43f0549265e0ed81c90bad263e33380e58d6a039435e49899312248a4c6c3a90731262e49180ed0b95262607683b50b951b7e48d81a9037618621fac3f50dbd261e28e88229303248448b850710ba1fca4bdc97900491946310865092f301dc03d828492eb18844a9861a92e721ac1c8497183e2247a4b7c14b029223fa4b6c5130bad25ae24d84cc92d303d407b82de8cef19943f245ed924a100416a40af883617b433b40ad815e02b449743e1915624941f08135079d18561f289ad0c29259e0a0813f11fd25862a28543050d219648c88650b0a15d24aec1c1034915762ae85590e191c4636986d703de1c424aac6491231254e29f853d050d07ee0eb821d03f61b4a4a7c4410549252e068881080c309cc03b8060847708dc4b5823a929304a40bf84d2928f14f42fc4943923e199c47c494190d60ed449f451f8a26147a49fc28b083619cc36e493d8fe60814355493b8faa1f5c14349398cb2206a398c731123924de07689170c4203bc26849358742243a499c48d0bc224b62ec89a90ba9194e3ea8652925706ac03e812f034924a614281330179249e41a88370515244e244847a9223084c03d89068ca71974329490f871e255c40547c1865a1f02317c62f0c3e) (q (ReplayFast.packedGroup 6 0x2a8e4558924954323f43f64a9d8cce247254dc9250dee233408e4a9992460fc454bc3a1071d2a5665983ba8ae3115c2b841ad807200920d3c1ad034e24ba549c083050913fe37b8924866b13fc27a43338b0615da0b0c333066a0a12021c74511b900fe01f804302c12a4635186a5151904b664d805194b632bc2af404b965604b45964047808e01440b04045808a012c0b04a298b0628a2546c5ad0b560a1a0eac1d505152a2e31b8914951332244f1c9e3077525fe374891c92ef31044bb8c4290db21b41dc46898d421a221e8c925079a25fc1e84a878f76115c36b469d922a1eec2664217842e1a7448e4a8596c617945b58b808d5305dc3544a839242140c35545f5923601f45214579923215fc28785788bd72ddc5bc85eb0bea24c2540c0f7001a08640148a20945b0e7c516479f970e1e7c5b18b6a94ff06844a6819894fb0ce44864a21850a1b0c012471d944217cc145443b8a7210ea22fc45f123518e668d8d1d0e3a18e253dc2cf081129ae1d0891c908f0df4144884714d50c2e185892e94f303ac6814987930e204253bc4c1097e0a1a4a5c0e9129529d606387e4934f18dc2e749a193422482413c82d134e209a539c92111561f4c4d0c7ef13421fd2538c5af119e227a537c003059a0a2232ac91f0f3a1952536c0c302b929ae001828a8cf719ec40d4a698d3e24e2533c1b702b921ce439891a94cb148c2eb48738c6a21ca513cc2d189631343748c19105d039635e80e5040e0a2a319c9190c66289a4c6c39b1319298e492814707d1298648a84451332135252fc4570889128649288cf094128e654f82b88ad30f7c2b4494f896a14fc229894e944b2464434842706f6119a22fc4b908bd277614a828a93a723f449c476b93a61dac51249d392421dac68a88f51472274a46dc76b13a522163b588848e8b1d1446d43b993ba1d141dc47398ed61ce23a9c94113ba1d1416e88cb0ea634422afc7450abd225e4a088968eab232c3aa42bd9282232c16e82bd186d0da646583688d0b250416e868517310db6465836c914b232c45242c792820b1a162c94105890e2616e88cb12820e2464043119282232c16e831090830b744a088cb108118b64a082dd0c591d4616e88cb12821d421aec2dd1282232c1ae8c5c85470b744a082a28e8f250416e874694bb0b744a0868517250d564a082dd06a90c864a082dd06410ae64a082dd05710d964a082dd06ca2db21b9c00b06e523de3b588f68b831dac2e048958ed622523b3c76b0ecd21f63b5887c91bf277446f48dd93ba23721ddc745077515063a28cb90a81296e4ee8cf081d7277467940d381a62042073c0e701d60a123c4c78912352966077891694af247c1438a4b0cae1ab252ac0f501ee0a12529c31b05d1294614589270ce620a2527c86b0b95293633c8a02936f1cfc4db874094971c0c38282869467233c08ec8ab1465045608a89570239292649183b501e2172a523c91d005208ea522c45710d21b4a10acb77031a2de2107c20f042a0a12521c91b0356067a276c925080213b2520c8cf0a36175a4d6c9270fa6188a0b2c0c70a0e0592307c91b0b5e246c3418637135a183a51fc9190c7615ea51ec7d3124e1fca51dc91b01da07040d04a398d26348a4a2c6650515093e16e8941064219b41aa87c716350936126824f125d02763da8796813302644a2809c887b111c21e82a482f3014c0bc8164946f246c20a8617096a128a518c253186a305c61045919656164448b4a1d819e103c179807711fd285e31b85ad1439280634b869b050d16d62d585b5123627fe03e81ab033d27c610989ef860211e623c82ec93bf248445588658cba1aaa005c941160e219400549dd9246339c1988ce892832b3c0638ad09197277448f47458e8a277c48e4865858e0b12426c4b30926184a01ac4b708a2253a013c035004e0092425c84d10960a2a430c31705e910ae48a848d0e36173c229842a856f126c24c82b683ff07fc415485b896612dc143465b923a1e744ff44c589f6158224fc4d301ba1332019c027006600921d1c31b019e106c4f8893e83f7216c0d741f1922e2164283846a835f0e8c490414d9236248c0d7814d03e207ec07a806111fd07ee48d807d0356066a0f8c91b00fa12bc48c8917146a1e4c17580cf0602245448e891f08ae24040d58061033603d407780f7050a21a40fd871103e2288c385874288e711cc48c437b8cf20a1a130c9190afe14442b941a3834615ca0a6c923123601f40d7837b01da246413080f511fe0534024849b093d121e3e182c30f661a3423741ff83fe208a1bdc91b00fa06bc0d5819a85b30fdc1eb83d484c3248c48d807d035e245c51a814d0f260bac16c80cf0602245448e891f12020dec45388a30356067c0cd891901de115c432826113b2123438d84cf11960e4a1bdc91b00fa0bac180891d1202247c3c98915019e248c51a81af122e0b640d5819f1232115c130837b13b10e4e26e84db12610dee51184c4835f246c0978923123606bc112822713f906be4918a351236245c16c8b63029a196c48d807d05d6247c4588b4f1682285c16e8793153e29ec15c8897058a22ac4908b070f362cec5a58b5b16de24540678301124628d448e8901122e21840058373027635540d78cf913ba1ba44ef8c67182e0c1418e83170726342c5188c2d0ed6) (ReplayFast.packedGroup 6 0x236a3a9cadf0b6201fc46f875290872b7c42142bd8b6201fc46f82bc8d0b01fc2d8868491772b7c45d456595be15921c4cadf00fe16c446f8388908301fc2d888408c5b01fc2d8862c8ea32b7c2d8807f11be1d42151c07f05451d1e03f85b10e8d297603f85b114b90d5603f85b106a90c8603f8320857301fc15c466d8b6219b21b2c5b100fe0d921b9c5b106e5002e2d8800b169a2d82254cb41095114b65a0852c96db2b7c6304b4b8b622d2a5a4c5b116912da656f8c6285ef0bdc497831705e526ee339893f132a1b6226bc4d709a50f5e49283d707ee0f4a4b1c92507a6258c1e6435d8bbe26ea188c5b115be01fc1888843168e0d725b3c17d16c52d96003892e96bf2e0c5a787c48e23115c0908710830b06144974447888e10fa3e8c7d1064d1fd61fa835b0cce1fd25aac4930d492c060908b0096a7199c5894b51924a1bfc5554b4792ee30b25a0cd6911b235aa0c4c18d03120a2259fc13b113916c659f8b41027b04f42d8891a968b01f418082ea96872494138840113092c564928b1511392cf60678792930b24944c283ca946f18ec51b4b3b88022c7259cca791a251a9635186a5050d2cce49088350fe91f663ec87549663213c4364b2f924220d44d04b298ce61b62413c1f30456209a3f7c0c70fdd139e5588aaf09d2139c4984b27874e0e42592c923065624d2590c0c3017928e603f8a38840b07b41028826963f296c61c4b1d865609c45034985930a0f3a2d1c5a10b460a1a58bc32b11392c5609d85b11235060e1df818304992c4e48f879d0c9d00d63508034962312643ab4b0f815a1112586c0ed12b9277607480f1080d0bfe17c82ec85ef0bdc17f4771859a1dc44ee42579882095c6214b0b864e2e045cb4a7f988229fc62145e78bce14ca2afc8df0abe250446582dd0ec632c2193c8df064d1d5646f875486b3237c1ac48a191be228215ac8df05690c4646f83109083237c420435d91be0d72582c91f11621ab24eec9dd051129ae34c8a6b124507d60fa81d696071f041d083988ed7342c1db8d130ed623d467f88db19f21a4c691450b8a1613d40e5857c96031eec388468b8d421a2a57fc0d506e12bf6467851903fd27d621089f5127d2bee49288b10dee1fb257cc21f076a178a217c9250dfe10ba508c76118f91e7e5c2879f0bca2842532c4630b7a2992578c91d08361cc422186fc95df0f7c1fe827102760f52198c33112450cce48c844f066528ee1d383a10e19253648d8a3b129a12ba4e5caf113962bba2cacb2b0b2a2cb20cbc91908ae18ec0cb4af798821bc46214af58a6e245a2b3c3a707421f920eac0e303aa159a4d1c9a30c7e2452579c3db0f712bc639487270fc92bbe39487270d550e9e1d381fb123921ce41189cb104919462cc891b0c6a21cc4cf86509427237c68587a117022e5c1938c21186a312c6308c71190a326c02883b71a2623d43e287d90eaa20bc421884f10da34046878d2510fa17042548a130a5a1e9439c8aed9a3e34843498cf910dd211e68d8d1d1092211a575c61f0c4a24c2574c44f0b0615d2573c17b05652b96002828a95c711445624add811e029c29a84fd0a2a2b722d4c8ef14e105ee0bd8175125d169e2d385a9050d0c2e18a830a95c3146427a48df974a06dc5d142c591be0b144ac8b22858b0b1459c495996562cb458d895916312b7e62c827518ad211e68d88471a392b7647e89e892b7248428386670cef1f942f0c9cb0d55139649088bd0bc2177c49386770515137e26f84e50515034e098833b01a5056e4ad815a95b7148c31b819c95b3114c1434ad78932127a023c2f5060a0be44974045896212d4143403f808a011c01f807295ab03b40d24ad396321de22dec91b0b7a118a3a0c741135e0c0e181891c8fd323543f44ad19232115c562495d825e2572567c52303821752566c0511597326c64e876118fa213a564c91b03561b0c0cd42ff85fe24ba563c91b035601f40cd4ac5923218fc15f4ac380fa27c24a2c9211156249c51e8a730a06251255fc6ff157d2b065bb818916f12afe45587de92cb18dc1f2489d924a0f7c1e84899913a22645bb8b7916de25945b14abd8d620f2a55dc921115a1aaa55cc79d0dfe1e5a4d9c1ab027606922a3c91910d2151a3efc9250f9a26cc3ef4a0d91de066a2dfc0c30b7d23761378a52898b245c1468025050e00b426247458be22832243c44d090d03ae3a280ea8a83150407543698a822372193c32706d1237e1628b3a81d703ac46f43b781d634121b6c36d11960edc6154a9386da309a52dc36d1849157e2af8a5a877732d41dd408181022a4a25ec4bd122912ee25d891493a702a44e94a3386820cbc5198920947b28f44904539835601f4076895c806b14e401a4a4d8d2e2932178c31b04120bc208ec11d12492ade519892492ab14dc077895493030e844c04ab58ca2246a559c5a30902240a317c62f1235241e10c8906926b248c1098934872f21ac1cb4a7f8dda095c37889dc8877110421d484786fe211a4dbca7f1235252e19d894a935f26dc48f4115822a24620a2c145010209cc36246fd935e247230ac615123512262d084fb0a7a13d223ec5a3091211f4481423b84762472329c6fd0ca516462c88b2c8f37225c3cd4aad924222ac49e4aab91621f3a554c33906760a12553c9250d620f32552c6b103ad)))) (q (q (ReplayFast.packedGroup 6 0x199c35f41ff8b9e07fc2eb421b843607da360c91d0d321b0435e4adf985a1ba45d343b9985a1ba445b8c39189e22ec4608043077107fe09481fe8e13246431a89150972115c3848b5516010b3e64982cf15bd30a605b8162984f16bc3f641ff905607fc4cb828a975727f456448fd93da1a723efc8fd0fbd000e38e800303110fb61f68baa91f3195c47c4c2585f221825fcc9150c761a6448a84b90f762a1c22b8bf8983f085c1c743b996920ee260ec4930999192e3df864a983717943e84c1588ae0482609c70b144626ba072ca0501ca193a0d1c1a30bad197e25c865e927f106c49f844d0841304664d83ba981f144c28c841b09160a1a580c919122a18ec3dd8b00981b033c55c4c0b952630e24f4cc9d07750afe15f8918933725844f447e991da1ef43f445d993361762534c93b14d20a1a604c0071261301e493893b105530164558b9c88ab0fd445583d0857f258414384550c6a0afa601c59906ba17125c4c8ab0b510d8e1fa88ab07990c36186836294a32e245284c0188b20a3c5104b55922a2d5434e4b7396e60a2a542ca85172d2ffe55884df155d2ff615c877897c730e45ddcc4f16910d261388348815b2ac40568aae86930ff41e5431f9a02343c692887d0b820d2418f8bc50e72347c690837719ee21ba5cec7d30b512d7e5a78b570f422d7a5b4cc8b193d1d563958814849b1d943748bde83072d3c31687d916ce1d520c0c183030209320c2cb7716f21cec0c24add863614ea540c44b0ae9229648d813b158d16fe05a85b315b90ca619481370b7d0db6008800f15010ad615a836c9143228445244a9856a22921a4c4a906910c36254830c91772da445d4b4b96d231da5a4cb6918e90b161628b4a86b32e741ac4b37966e2d2259dc69917c525964b2891a957b2af449249e393c6247a11ec23d1235275e4eb892490371f5440d46f59776247a334c6f50cd11fd60fd87f495f304d459d4aef864a2bba4e5c9cb12412afe57c892293a72afc49247d78146274a29cc12f0a7114ce3808532866b1f5c19a46518ca2246a4a7c69b129d16ae2d587d70a32251a5fdc0c715c12fe6090841a813b1e7404e49a78a32269a5fbc141009a05725f7cab1155e2fbc0524a13942634724d3c499134d264646b851913212fd61ef83cc94bb18dc24f475594ba1d5241fc83f1a392fce2cc861a9197232c33a468597021f4233ac3f3124e19d414543278d0a0c9a0b0c3df02c20f3246dc8e111b52d9633687a08a5b21f429646758cea199434a4adf95be2d9439a4b6d989a2db25edc5e517011e965588aaf17b60292296c5c10e7212a43d283490a5a0c7a4b2c04512c92fc62498ab28d77198437086ba933324cc0ef828a81b7266406d47379a3634742b7837f06fa1cda5f7c00509bd2fb606386aa97d720d4339882c930b24940a3898494a3035c05d80cb14a108f631b823c97d30edc689459b863608245da43358b360cd25f3cc4118862bdc4654a278cf229124bbcb6d12ee289a5f2cc3517bd2a2e54583e5897601f41f24b5f96be05f45c04be38f76216c55c4b9b9922324c164c2c9059e24ba59fcb3f12492dd649283fd16e9043e58d810f16311dc65cd835885a30b443b84b35966a2d22107c20f12192f861ec83d48a6712042994bdf98962db25eec053077d27be10489ee97b70a5426f4bd9924a233c24286ea8917122c23d4bd7906620c448a863b08ae11140908bd58586249a5e9c13f02820a122cec271141514ce2ce884c8a0b144c41b85050bbe14ca5e8c66d16b12f3e31d8570979b19b43e24bcb95a224525e4cc91192628643b84bc78a2621243114bc58f4a14b2421c82f14fe210a5e1cc2318691dc63bb8770978332145bfcc4b16da31c24f1c8ab16fd0ee664489e307712efe0c480050e392d7e5ac8b63150a2dac5af4b97972e0c9a5dec66d16b22daa0fbc1f703ad275e1fb83d9079d1d1e3a3875491b7275c46d42fb923218d417d4bbb8cce22ac502427784ee29f2574cae912310cd628c833497730114143845305492ede2298120843b08741424bb584e20c0403e82f4976700a40124315836a0c545794bb1850e125624a8ab2975f244c143484190820c44421825384a6305a5d6c04502412eae18287b897530c144974ba7905e210a0a6c271029907b60f981ed0c9d2e9648e830104690bfe18b82fe80b3066402c819a974711640124ba18ce61b525cfc9150f7e126426945479232115c2a34b99818620423d7c2d712320a2c22587ae87d309c41f44b9589de1c325c9c54d0e192e264d48b8897230c641e546698cba19a25c5c7c30f6614aa166cc91059a324a5c4c0bb01962df25c3ca05083529be6488c93143229bc0b14b7f8cce1ab2599c9210cca2cca40dc65d0cf2206a0c4cb7703122de25bec927105a188c3398b7b8a260a2a5bac27105a92dce06e80f30ae92d86289862285270a4c14541a383a6068a5a6c2df05d1294e13a86ff14a52d063d98930937726ec1454aed9082210a56fcc910592324a509c83f108a24c24fac91908ae1c224a0c41b13e9237e36c89950db9232e376828a912706f4231421d84f208723b5cd0b1a1e2bb23b1c8930a5916c61388a348abf2d043b543b996822b7c509407f95be16c403f855e85bb2b7c03f85b111be0ee446582dd12821d8c655424f8b6201fc12748db9682) (q (ReplayFast.packedGroup 6 0xdc35a86a706561e14076807d15aa26340de81c5063608e23c2c037023e167435a823c84730b640234181923a08e40c0815f0f4603145ee46658c6e2fca178c0e309dd076e4908665165d00de01b8914812b128c3e6403785e20cc44908037012a047c18089d303b50bc64908095006e0bc210dc26f04350bc61808925023e076c25c89e10c1d076e4928ac303b6183c13a84bb05e11a8609a8b6284a31bfc602424b8aca23020fbc6b10bd900de04a8037067e0d041254037812a00dc18d827106020bd40fb80771891092e18d82710ea9060612582510301176631b890a83b724943078965096a1f7a0c3c1db0bb2265a04ac915023e1a840c389b90f0a02524dcc11f097224743ce87bb0f2d263e09d8c528d43248408f859d1416249413a88ab131e0cc43e6891d0d4224524c7ca0b04de09cc62445e18c4a1782485c5ad0c2924164bc82ea8e0301042ca828a8d8f248428188370e19174e0de89b8830f248448e86670e0106060c38180843b28a42be411f843a174c08f8925136a1b1c55f832f01e20b7a363c275156e24820adc1b702b5174e10e821f076a29242e580e905bd087608f892511de087c505411f84e20874195892106820cfc10f811f10b2247418d8754823f08741a0833f0656248419889050f161dfc3c38791133e087c18d8755123a242c333818b124216ac48e86670ba6245431b811f0d8e1332485c98f12390876482821f076a172c4ee8a4911de00dc10e892104362f4c5fa421d922a241410f83b50b9627740748a4915221e2c3bf879111de00dc18d821b043a242c4bc8755123a18dc33382d517a6092446c889d08aa126c01f80e49557031c4944a91874e202a031c8bd00c5256e18080cf05e524161388a3489df248449387f3166613ba01bc21f006d10be49285a511de10ba031c92110b2256a01bc037124a16bc482806306621f2c4778925188a282c55b82731242105455f4a69924a16944588c3e94cf11140908bd480731aa401c8288826304c45904a1f89aa267426749f3850a04cc59049cb924a1f2c3f187e113c201143074905876a312c48249658962183a3efc92511561f7a482c915006e24942d789050f961f8c3f089e112c91f76490885909fa1f742324905806e24941da88ef1492172c07482df141505ae0b8816b02bd200e07683988f53048c14445e18f5217823f8c9250b4a2aaa3c1c0511782326a350c94f1886128a279c44109e5056e0ad8a668bc3239445388028ba7247435085d28acf17842b3475592f20c0417a46c181de178a344c4b90d111ad60778abe8d170e9c40546898b3218dc49b465b87c62ec22e8c5990c6e134220ac0f10ea9062e4f9891c830f062c0c3828886c72c1c50f42d19a5621f215dc5ab050d00de01b8914805f00b4017424982820122116c9210a0620dc3f8403f807e248202fc13d0276134201bc037043e167201fc50300be1f9201cc053007d00de31b8039006e0cac031834112f2087c4b883310e02248448e88590f3a12e42d587bb012a1e4432d86b50d7a1104016811f16261b04534828f120a1ac208fc92110b2124c2468a69124e07bc5ca4095923a1e7425c86990f2d00e601b834100c625e410f83010072101c18d82f480bf07240ed85d0806f12e408f8971006e1e2c62a89210b561a2401b84b9023e09c43c58c5512421e0c10f8971076a166c6298363082900de08f82710bda18dc16a88d9043e12e44b883b5006e2c5459f8c5511ce23b43c887870efe202c59283a7123a1a2c35e85190bae25240574037823e087c49085ab13961eec138821f06360c0417a80770b360c5408f89210b5618dc16a83fb07ee12e44b883b5181e1e443bf85cb101631240778229045a0e74000805f0492116401b8b13061e2c3c24d849305760a1c21e82d10c9e1d0c1b1805b027a2a4404a4c0f924212e44b883b518a60d8c20a49cb923a21644f0868b89721a2c3c2878718a6272a345c91d0f3a09c42f6863705aa236425c89710d161e444e586b50d7a292409e813f028211041428001050e303c50b468b8c2a1a2c3cb4a91836e134220ac637097218542d685ab0ca62a445468953087a114c20a8bb9101604842ac89270acd1a2648e88590d11270e1fd892e8e03248448e88590b561a2648e89c30e02036434485d298ab227459f8c5297ab20c44198bd49627116426649cb923a1e744b883d1113a0fd44908b131286039428189ca8c2318842d1861098a704f431b8614862b0e9418a4a1f8f362cd450f8b36861f18dc1874c4d90ba202a0e7c2b315c105de0bb81ce8a1b143430e4c4b81de172a624c3b514921d542e5483f907e346a3aac0e9050910462088a04839f03140af40398072244208fc21f188a047c0e7832b0b5e047c477821f076a26242e580ef047a24520e7cc051241049618d82f4823f087c2ce4087810e073c08f81250511041e2c9868d01e6041c3208754988f16943108af6988b1bfc13a8a0a98871f845264c3f8f9e273c3e64af78c22267430b48af924a1f4c3e546ed985a22dc4578c4118862bdc61c86ed14b61c744d4cb8106b1083e1078284905320b44d48828934f235c4d34be394b62f8a61ec2f9062e0bba61bc9fd15a92d4649288ef16a130ce62788ba9863319c4274c2f8fb217940c14c2b8dd23062571cae312312a7654e86b48d7f) (ReplayFast.packedGroup 6 0x199c3fb8719106a1bfc13a8c5b123a21643338705082e085c50082eb0a5201ec62c8918906b20d438185a706ba1712321c8671232115c5228643100a11ca38cc91d0cce21642418719124e110c2554c5998b21bfc48d80ed00fa11e41128c5f93fa2b1a62ccc5b123a21643e988ad0a0e199c3fb88350e061c144a98c5903a9316e37f870304ea1c1410982eb122a316c48d85a50c42254c25d863709a131763e0893498b71bfc56146b588821ad262cc5070c4222b424180cb016e300a62bc9f1184e25e262ac2171679159e0d7856698a70fd41ef891f0dfe303a36dc0bb016e245c514856308861b6a4ffc9190896160c1f5449189221d7c3ab40e780f200a4073429380820a4c09547b9827627fa0d8c1b10f71312e491834104261cba623c3a710d60e52512c919019e245425a84b108ae28925a2c2131689310e10b8648981b0eac1d9892e980b1b9c2104bf58a3608725c4c3ab0d552d4e13a8ab7123d27e637389f8953b24743ce8a9c8e7f1cfc02d8096947b00dc48b4a039402280a4d7ca3d051505de09e8176879326bc49041918322245214ac43b122d0646524848f032213520bbc3c90fcd02c60978176803f007c00d8295122a137c0584b3f924a0cac59f4a8391b20ff428c86228ac3245c4a9856093d7106c4f5828a94ef248c1d783370729270e491885f806e245a19dc9230676172a213c91908ae21a4213442590ce1092426c7bb0f551f0e25c8c3c8f53249419b8b74884b1f0c212433d863a0cf2355c3f71385093e1278916894b2fd4492438b819603045ff891485eb0cac49083410d560e2c17a821711fe0a3c1a682870fba245a17ac6ab05ea1a643558341067e0cac490866711560f1c4828901140a0c0448b88590f5212aa1c5c85f051a1ac43558341067e25e41e483c70d360bd41c5884d0949217e146804d0d611aae1a0833f12f20f241e388910d560a34358804d09491aae1958a4b0fba245a252c80f0d8a126c48a84a51232245c4a785f48783203c28c86370f310bd642f8341067e25e419583c107920f1c19889171242199c455806310b22a0c355858f009a031c0ae81ab05ea246a42fc341067e25e41e483c710be0d0419f8285051a0cac52587dd122d217e42f830112020cac4908a7712020cac4908667115628143d4891694ef1ad448b485f85ea246c52a81ab03350bd617582f5097224523d4c92110b2110c4a242f585d60bd44778c0c848b033c12284668eeb0b1458382c68b1f0c043ba42f185e2245a083c58f020d1dae03e8c048d4f29dc1934569811e1daa107c2df041d0d9609a856886ab0d541b240e78022039a0afc08f02bd05860b089248bd31bfc5c444fd89fa2482133c2670bd119ee2dc86a6869b1f543d441c98faa19ea0c3c1c9030d01a61a68068823f047c49145d9988e246a296c5d912350276379809c861f0c3c48a43498692249218fc31f0a591c4e5a9891e8ad715ac49243ef8a860fba2dbc7130b6d178642f85e082630cbc0984a1f943e245257bcaf712351be63818c42892b1be424a440f860e103a624c01d003204aa61fc023003e04aa257c02d012d050e48d8143095d30de49284850941309e491832d1269306e61f8924931f105432448b9931e24921ddcacb077522d645a88b91261025604a8924981f30fc4924c09842e2f72535c21714d61cba308c91b12a618420ecc1d903e928de51b891a8cdb1b9c2374123951e2a7c48a866d049e2cac596804102462fba51ec503147930160d58c3686c70d8c48b4bf3924603a41a0804e954b248c1d0832b0e5d2616552828490bb24944678c268fd318dc43387e889fb141c45687f2840f2494138898483e707cc10386d4871b13f41c641af90ba06ba5eec923074e0e3a5edc3f5115a258a5d8ca59071d2e5619585ab124119ee32c867a909b16bc45245b78b6e21325b8c0350a520a1a5b3c9250b3e233c20f46a78a7a1a9a439c86910e50fbe2dc83ee9643085409545c78b8e171255dcc9d00a126be2838aba933720e4539476b8a2e266a296cd0b1a02343c3b58d250a591eae34c8ab8835b247434c8af081cf039c0d6458796ae2dc43cf41238b0e048c48c43038f560c0a1b2ca39112e2c8c59a8b5906ca2f6c193433986760ce44bc49398cce21643ee84ab0882292a43ecd2310fa24e2069c06101a623fa0a8c11b02a226ba3bac7ab01c91db648a892717aa113422242c98eda0b243ba8c08859f0b3c6484b1387560e42587ca010cd12b8603089ca94ef18b460d4a139426346a524c7bf091e1d5a4f9c33106561fb2194c92306460ca447f89aa93a712c430a49cb8f8227ca2f4c5e9015d26e660b8ade927322543b1830c8f5319e449c412b96562cb448b87c7123204ac3d4498f8b5e1f9a4c6c91b0272290a4b2c13d1485242e467848d0bb51a8e3518a76864f28e444b8b23166a1de43368b5f169e18b41938b670fa11f3625d807d09391e165608bee806f087c01b406380c62482332c4b90cc91ad648e885915390fb6026809e806f00dc48a409d8d32027208fc0ed072100de08f803707da0cc43e543ed806e047c4e5423982ee00e20dac39f036a0fb201bc037157e03a40788279006e08e41ef813d065616bc1e6415f883a2b82034c35100d2057a280c501180508e611c89148d4f1f8c27a423984e2047c2ce84b9131e))) (q (q (ReplayFast.packedGroup 6 0x12c425a841d02ae142c58d8a9f05720d8c13887c30246072c26485cf016a27c448e8277123d0ade02286f9123d09de57c8b51122d048e2dc829113e2305c48e8a9f0572225c162800b16ba226448a842504e2329c4358863137a34ac18f892119f20cac48b8b07091218743bc8b4f02462be40da824d0b0e2d5c5af8b63134e173c2d3853b08f2262c39785cb0d1622841ac8c7d0936106c18e891f18ce0c1c5c6839b01e2296c12485e1030a0a1416783b904ee0ff43ff81f912e20adc35982c90aa3110c261c69505150c7e1848916849b09c42b441cb95ee16e448a84b1096a107427a84b9097627c448e899d119e1e642dc8915096212d420e84f518ce247c69581cb065616e41488915097212ec4f8891d0dd2305c13887c3153e0ae444b82c50016142c1b18b5d11322c6c2128c2d02ae329c25884b5083a2a3c4ce88cf122e2c1c4a384890a9e15442f0877919f22d3c0918af9036a161c5ab8b5f0f422d8c4d385cf0b4e22841ac86ed0f8a31f424d84cb0986296c2b28249127e119c5588c3911fe307433f8673189e11e4397831d05162d24183839b030a16542c98c8909560b3c3e8874711a6327c4b88c21049a2b7c0218a9503ae31c442a8acb109e29e420a805110da310c67f8d0b077234545c688f50c1a0c7a3ccc9d10976233c48a899d052216e413888ff0f3209224e8c4f908ce19cc57c85cf0b4e175c26181cd08360a2c4e8846e95ef248418489168ad323fc4b380498f320122285c915097212c425a899d119e12ec43484571946128c02289610a2e248c4f8891d0a16085c27c891f08ce19cc2b48af90b4e2fd448b4569923a2d4448b450b8976245425c84b1096a10741388ca3094601142b4892313e2247428b8457133a21a44b0857d0a160a444678af710f222246528061183a1aec60983a2994b21a44ce845b0b4e329257bc517122a12c425a841d133a233c48b89470b0615344908af715f22bbc0ff4ca5899624fa651cca31245055e48a84b90976055c4918ca393e2247437c891e82af24644ce84b1008a2584213411b8236055c2ea4c99981a28b41ca4c9790aa2b2a5fac8690c6a2fd264ac0410b2a276215fc91910d20afa275c3f5115613ac1ea4a5d8df20a1a4b6c135140d1aa6010801903561aa4029812f0f4517a620d80af12d903e607680f90a572b4448c4435922a011452e426b84d614aa1b3c3310bd1032625c88ef109902fe05f80c906822042169c917145214dc31082d30516110c21a8563018e0e9c1b34c8f817602dc31a851b04392e4649088bd10c9267e13884128c2f185c4cf84d08d7b0e9c1d086bc949b2e4449241eb8faa19a40f58a4c81bf037c3694c8d8b3218dc499497792ee2f7a0e8c1d101c920d61d7883498eb24942cf8143156d21ce28d887296db005c0078013124a1ac463a482f97be2db45a3882e990f1f64641cc490b2a2efa47ec9150966124c47e4b51929e1f741434b1191ae2c424e7c925085e273c5a849a5883a24922b0c92110b21b1a199cae9134a0cca045c9170146022c42c84410ac11fc649286f70fe11dbe53c876e990311242504bcf8f72246a5d2c9fd00912e1648c8b190f8e279a524c5870ee10bf64b88ba4835f06bc17e475f8ebe2922593cbcf1231091e22c824708cd22ce5938922915322a44598b471871297e52f89148d432e143508b6e98ff115c434854312c21eec33c86a50da52b464348ad08d77033c3dd827118391a0651c877884cf1aec48e40af8dca1b8c1338681015d2e0646c82d496d72d3c09d813516ae2e345b18b6b172e2efc5c04c1d91fe1e4a569c2b915a5279e5918b3484c724540228c1d050d09563b8813b171908c6131823104aa24c239fc86b13cd10c648f864f06061cfa0e7c431039d31ee10f892298f306ec0e1892e8cef19dc490486592421f5443241a1827a16bc0d04c7790d615c263ac9250cd60fa2637cb6f17092f9661686e917c9087629b821c85271654149482d94fe2f7a3f5c5af0fd50dbe198886b06de20b25eac927105109ae13584db17a9299e533891498db244c4a245318a6224920b9c8d90a3a05cc50b4c6b922a18dc5aa4c6587d22492602c44d1809318e48a80bb089a21f436a4c618f8e245a06fc0df0db9316e3e98bea98b318dc24c8a088b1b013c48e434b8b1a245a1a3c34706960572580c91908ae2c022b8c57112312dce1fa83df181d07d62f7896c83bb07740fa4a97952e248a314c8a30c512afe0cb8b7294471a943da86d293cf279c2e5487d8242111407d828a906b0c8c3d6476f9a2623c443e45cd8b9a188a38cc0cf0f760bba385c70b14460962321c9150f7e0c3a314ca050c9e1dbc145441387fa104a298c3fd0a61189e5e9833f05a9169e2eb81290b9d15de48a84b90f7604822a5c92301da2afa0cac44b0aed050e4918143032a0c0448e419590b21f4c45685070cce1fdc0a183070e060c0438c8259095611042218a4b0b4e249c0ca85c50a960cd20a1c7d30dfe09d428388ad18b6247442c86670fee20c44198835036e18843148627123601f423c82ef042e089c11280cf082e249c62c89150dfe09d451a891b00fa1c0c38287a70e56149432180ed0286259423185230855316625584410a960cd452548358e061c1448a8835051a316448c89b110d22b8a41acc5b123a21643e988ad0a0e) (ReplayFast.packedGroup 6 0xcb419780810b7a0cac1988039043e0c64354839100c20ea43e0863d125e05ec01380c512a20d0c1fc840905960a220f8c32d065e020404480930122069411d8a5482cf0f0c43a8827040a1d0a058c21f076a200a01cc07d122a0c6c10f83ed05d225a448f80390382217c0ce4039825e00e2034c9190c7614dc3d74039843e0fb417f831b05d225a413988dd122e0e7c1cd8ac7125601a40dd81c318f2188401c4069843e0fb417f831b05d225a448c864d123e09cc13a82ed060e237456e8917074224741cf839b074e260c1038ac7125606ac31d85370376070c63c817b07f20f9c0348441005a00e445880b100b6120c0b387af06a2198453d843081630c1c4f1891f122e22c45828525078625c423e82d280d3247c48b85e10a6e11ac2b182b30b0216144588a6903e2170c35683c30e8223ac4b8877305a500e61f383f907360e7c0bd81ab016218f403480c308120a14165802700710fb609783a1123a081c48f83ed01922b1a103c9250802081a1f6c98313c20fb2292c3070a52247c4588a5687db246448b831b043e25a41748363060e260c5318a5908ae21a431986af0a4e0e8448e869910d20e9c4c1821f0436247c4b88a530d7a039437286e3114e228c29283ec8a4f018452a43ed8a4e24c2013c0f7004d0efe0a28a5487330cac1cc423b83560fb20d7c859035e247211cc92311fe19220f4c6a3166a2cdc4ac868080571aa40d5802b1239060635481ab123a06c4015c0b103020efc0f4823b005608e24cec9210cc62cba4a3c7d902562f32481cb6516161dec47cc17d0bcd23d658382b891a72c1c36e46b790b21ada45dc8ab00b229c2454c5030ced225e49183af17e51ad635a891c91231f4c3d48922911b0fd433b488993da09122f3cb631799162641b85890bcd1a0e48d84b90d0518f6497817b0c792206587828690db2f4c10644f5922a12e427a42b985722cd459b895917f921765838bfc906b0dac5918b37170a2c245fe41cb86e6072a3e8c70518d91f166288b488f8731445a547b998a222ea3d0cc4f16951e7e54988a88f372a4c61d479994b622a21accb8306b11dee5c18b968eeb1dd45ad47798eea2d72005c77500150b161628b5a8e0f0b145ae46ed858a002a127c24f0f411b7612787c48d4f093c5ac46a394721e6a34fca39112d0ae615c879a8d170e9c435880a8c5b0c6c512440d90b210322b3c53717e90d8e4b481248507159c490426986c6248a132c26904ca0a0c48e84710d32062a313c0b918c517e63518c6a816b02d450145ad8c4e24921aac3550d4d01ae035891a817f03a405f4333866624622c9c83512450fa61f489248ad30ebc63b436584e22d4a106cb171249039e10680e6864b0c941b2415f8b66057a26bc4d71229091e43582468a6b124c2d6890282ef0cc40bb424590d609121a6c697069913ee0908abe89eb2c0448a4427923e00d406c88f9050d103628389270cce22f43fb41c98d3e1c1c0e443798fa621721b1c0ed1211072e44c81ca863310bc48f41cf8f822a620e5ca490569066e48b819b058a28e444b419b833622840e5819b09522e3c18c89230a72073a0e5cb6306c6072a1b5c2b9112d0d8e54f82b906c5073e48c853712322b4448a419b8632073c0cd89230a722e1444b8a9f05710c665c684a9039e28e41b142d996c61794637424d8b32029c29e84fb02bd073e0058b5d1131072e5ae8b6f0f3d069e3ba8b4f00162d6c44c419b96c6002c44d88990bca2d3c5ad419987ea0f7c2b540f9806e245a02ec9190a860172035c5430f11017648c863b084d0166206807d00ba10340e589170dfe09d407c82ef05d21dec48e87dd1246089c1128319034e0cac29a80ef123201640cc819b038a01ac17c814e834f069c20686ff04ea03e417489170ef624744918227044a0c640e587dd06560bbc02e80ed033e01640cc806b038a053c37f827501f20be417741a792322b4448a40f980ba245c07c80ef1149053e49182d9193103e602e840d0396245c440888d112209d449181cf029e245418e83170a3217e427a8921018e0cac57783df05b2188c07c8059033628b40d3837906d5073e13a86ff1122223448b81cb081a01744918915063a0c5c14888ff05d6073c28c81ca839f17e4490813b06560b6407c8a4f00b2066c5e58a2d00d63034401405d922e072c13a86ff11222234440840d0e0a1c0c4a98923122a04ec03e8291158630f448e87dd05ea0f7c58e82d907f6146407c8637039e26cc2a3824d00ba28b4397440d922e222448a891b0246183a0e5c1cb123a103449186ff158514ee1fb8be0881b1bfc49181cb123a245c44888890e0a1c0c48d8953151627c20e5ca4b122e1c143818a01088214ec491840d039514ee48d895317722452285c62d185d103607c89148397292c3828a01081a02140d5813b0396066a206c91708821c14381843b123210344a987b8881b0a9422989148773031c33b431f93722472184c4711262218c36e42c98a2e0c2215bc91910d22ba416b828a84ef293c43484151231055e109840c8247245425c812302ae248a0e5c9150972048c491815784e228d2091c923122a12e425d89f1123a048c02286f9123d048e091853d122d048e0918519122a12e425d89f1123a011437c891e8247245425c84bb13e2247415b88cf122a26742dc84bb0972)) (q (ReplayFast.packedGroup 6 0x2a7c54783208a4b2a3c353424180860904269801917bd09066858c7d0086134c5ef837b0e6e2f24120451f94021392288c511043914064ad81208257144c2c4404180821654095403998fa23ec64487a100721f0a120c79f06be159412044fb9716299a272c41b16520a2a269cd0b18fa31c447d8c85152a29e42af88db00a2346c68e8c9b10920dfc537435f985a302c1af44c98c6e098a23ec70517e110be6118c3512ed02c66158aec80472de42f78b768043008c01080b086f702dc05c8be68037032c06b8be68033006400d80b08287080c492837b122e050c48f437b84062494456823086f3080c48b892506f2050c48f4379924a22b4118435f977630ac023435d8406245c63a891e866b013c19c89f084630de44924203885e04d4101421190b23134108891c8407139448a8637124610bc09e844d08a613ec6468927040603a407780f1126e0cd448b84bb09621324022850702ae24ec496851f0cf2247423e837b0bba0d7420d866310b2243c431886704620b02101c91509f610bc272891f04e232342268927132a114c31b8923027a116445e820300b207042058500840711ac48e85250656245c31085070b56216420687d512760114147849315661204496851f027e259c16a8c030e4a307439782a70ce60b04269835f0e2a080c0eb8985005a25ea118c2310fed07ae0f5891c8a4b247403189168a032fc414344fb922a10bc22684e50c6e248c09e84fb126e245c25d89f1123a3234448840d123d13ee491842f12ce1922272c91508a6245c2d584a7123d04ae572812a894f14cc329828688fb1b243658bd4877f16ac1df4449863e213a12ac7070d420952217c42f123a247c224846b922e141c3108923042611644888b25060222f42cc85ab122a1134229863708f212ec03b89370d622f745c884e5050e12042e2437b94a20d7431b8599191a24b45ea849306f5112648f8653122a114c29982870b56245a0b3c167122910c661f8bee86df0dbc397442f9246247c48b86210a0e018c2d5808b0656227402c81c1050e247c5f88914884f0e4c26944098172035c2804325880e0c92049c917160e010404943f9924a233457d40f981f2248a1f6c6630fed0f9e2d3828a878720bc63841df91ae077a1c8c9251162169437b88cd153615ac490833112690dbe1b78390877f11244568b9c87632f7c3e1428398160a0a023cc21008d0ea65e88b64808f1e6c0234363924a292c534435391fe178a1a8c41d0f950d364918bdb13021cba1a2c923066e1e021a1c2750f2e23bc1388924863324941fe833707a50bee5e28d2b0e710b9e436892485a709c417942cb8c76297a159c7d3117622ba144c6eb00b2227a141cbbb14621f1212bc17d1615090664488c3193e010c54a876e837306e4028423b974e1ddc53f42358ec231f4642421b85ca329a103c2d9169e161a102c8ef0d0507c629b82fa83cb0c1c17641c18382079449081f10df2247a0f8cb25123902f6007866b017907b6611876483cb079402c891e83cb0d3448e88cf03ca07043f086790002247c32e88ab028a084c625891706822a9414180c7002603a444b813f04ee261a0f2c653123d070e10983011209070648c8869122a115c28d863f08e6245a0ddc8cf094d06e664b891e8303106c35f41678c6e2b5a0aac3af15fd05164bc89f081df03bc48b4125922a115c27d8a5e8163095c4bf409397fa2f32048cb19106902261498bcc808f2eec3e28039968e30d2015c86b1015009e48b802b004e00e4103831b043e01f40448307060a0be4405838f07620ea44b481ab025e01840bd8a55043625c402389150636087c03e802700720e3c4b482e901120c0448e8207123e311405889191162024404940478f46016c38786df02f6011c1fc83e70c7a0d4c53d40938a52247c458842716e2016c00083be81230a3c2408a5503ca086a044c039004e087c03e83630d2100ae01c8027043e01f401583630d2100ae48a8039004e1a44180891d040e247c10f807d063625a406482e8804f0cb41978081043e009c0a287c1123e245452a802b01122464048864d040e294c1988093025e0c1417c892b0356070c3d1820502f5024e48c8307051a247c458852906022474049847d09061492049c06903da0f0c24080b5050d0246196832f0102009c0a28a55035616f2044c1c1006e0672015c207065a0cbc040891f043e2454013814514aa11e4015812f01922b22015c027028a087c48e87c1065a2954523836d0482178a013c91f043e0cb41978081004e0d8c23c812505be00ac3ce891d06da291c12085e2805706ac48f833106560cb41978081043e009c1b18479011204bc48a8207007225740d28adb0b7a283448c81c3097214dc015832d065e020410f802706c6257448c864d122a2b6c2de853708f212e409781a50386247c198832b0112049416f828d00b6081c52983230072128c0b3806901220cb41978081043e11e448a83630b7a12e41038a0d024a0b7c48f8029109a2472048c02508b20fac31981210b0a1ef4048891f0bc21dcc32a409183020d1411a402b85ce314c0dc884d005502260aa842f0b79009e09781f1038224640e181bb122a087c196832f01020c6c18280890126024417c802704762952013c5bd0c9a14dc01382e904e6288422c8ac4840b087c1d485e2804f) (ReplayFast.packedGroup 6 0x22dc615879883cf247460b81e680ff1d4464e807e890321bc69043b7876e23c223eca7911e111ae53c8d1488c3322c650443d99122322206cc8919411026376889a88071bb444c400b801622621b9c37311310fb66aa88f6877f355444a43919aaa1d8a1bccd5711ed0dbe6ab889486c7355c3b1435180b6184a187c4fb12290496092891885fb254c48b42f1872200e2165c35112490a964c78922838f100c0e3426d85962452132c26d04c902d605480b483e307c448c424f8c2e246a095c503025502fe09f80be846f08dc12740e7801a039a0afc0a702bd0a0e141835e846f07a4353408b8116248a0f5c92707da0a2a0c8c5651185050e4168c7081c70c1c18086b4811700e4045891f0286038c01b891682870cac49285a51535038e48f803901c624942d28a9a81c7022c19f834112f2247c48b8063123a27c448b85070c4200e4045867d028624543df891f092a22f419886f30ca612e44a980e30072245448f84950116194c4a986f300c6247410983010a0e18840a1833f068225e43df88bd066207ac1d3823712a6245425c867d0b42168c51186a5087a064415282fd134108de1b7823704fa052c02686c4846f247433e833f06621ac420a828d005225cc14382370daa143418740e38e1a038c178819106de1684511430f8de2232a17ec02d05f9064633e89150f7e1fec0c8892684071efc233408b8406245401c89170c42141c045891f117a125401b87bf127619f435b88810912050c3fe8466840700e448e891f0722080c2d281eb027a3192101c039123e22f448a891d0f7e245c310850704060dbc109830f03d62c9448b85070c42125445e886512a60d8c178436f922a120c24785c502fe287a1b1c1350fa63192187c3a70e5d07ae01c830f123e0d8c2cc89150f7e080c4d3808103d50d8e49288d10fe10c3e2cc8039061e24544d3891f1536080c0f5c9150c8612ec02289f103d50d3619885ca861f1e1c01c808106f109e622c808083cf30845f28c7081f712e431b86148103245425c830e80730204491891f007203ec561891d122e06b448a40fb8102247c45881e706621bfc2d44081924600e40f3892506560cfc1a0891701f602044f8891d00c6247a07dc923124a079c48b8b950656248401c8379067e0d041988915097218dc36180fb124600dc48f40fb8f762d5434e84450842126c07d891f1242141c31088bd03b6129c601828d0276016c1428279101d090e36a89c10db1079e491803900fa0d344f8824303ce245448b88ef0c42199429f83be869b245c48e834d00c6247a121c1e7122e141c491803901da24941388a630b3201f41b1859b042627c45da8915019e12e431b87e906f216ac52785f914c2133436986d7092619cc33c824301f6266443e8975118a14142c5812b0da10d8e48b891d069a018c48f435d874e0e521a6c03903ce247c03e8923069a09444f8891d122e06b448a434d80722cfc49142d387360eac1ca41e7923e079c48b892300720b4c03e89f1123a06b448a433d87420e9c02842d39242079c37f88ef116216a449a87e30fc2247459d891483cf00e44908b3f1245071e0e3833c83ab25c41074039923e248c1ae8363007223bc48b89f100f601dc62e892118ea245c491803906c623bc1ae89f100f601dc62e8921115a1f4c0ed85070976084c18088e511d6245431081e70b4a0b4c13886b1019e1cbc1a683a7106220cc1b784d103aa120c1c985c7028613521b7c2710bfa0de4280876c86c7247c48b8039122a176429f853d0c420d742d2892311620d8c52581230382084c30a8611154a2acc24089210a0e171a160c6730dc20b021aec91f0072245448e81ad122d02f61a080bc86870e4c14b424d9512090660b891d185a1ba45f14205932e1f920f3c0390b4a248c46789150c6e323448b8621049a081412089f1042612ec03d80770f9a183c49b8c5d0a7e23ac4728909124222b41b28793019e1db41ae898113420dbc0f38262848300e448a8917123a247c0d6c24d08fa253c52e4039924a09c4491892500720cdc1fe82d480a324743ce81ac8073247c48b8051124216ac48a86370b32141c01c8621124a248c45e824113e209c410984bb00f601dc3c9893709a21ac423580cf17ba14fc4328262848316ac31b85990c42185c29f84a680a300e44918925065624d201cc91d122e014401c89250802248c195846080a3018c48f4039923e2c1c0f48b8d182e17945b18b07058e1bb444d84a9123a245c49180370dd230b445b8c670aca2454492806306560d0c1388d2b07ae329c4a78d5718fa1c1c16c8771163e2eec64488c90072085c34b872f0f260e6c1cf80cf063a02b454f853319f2010c2698be518422a1454786a680732e3458382c70e0e0b643b88c67122e247448a8925124600dc031832b068609c469583d7194e253c6468c170bca2d8c376889b0952355c01c8a85036a08344b382d50e5e0fec1cd8a9f015a149201ccc7d123a1ba461688b70aca305c58f8bbb19122324031862118422f9461a803918e2090454a8c8519f215042af8859117a199c028840d082e326c240840902c514ce31b85ab06f2098a206c91d10b224ec20b840c868724744a786370b32188425c86170f3a14cc3dd86990a7a0a1c1a1865703161b9c3708b811331022604487d88a5324944b78b428a4f))))) (q (q (q (ReplayFast.packedGroup 6 0xc41df814686ef170c2538d0b06ee141232acc85025a15042e144a7876e129a2e1cbe911e60fb4186839100620b4432a8a14828730b458f809b06be170c02188e107da0c341c880311672050c54a466b8cb60e420d4cc67061632140d444a787da00c425344819a3e195424046659616320c12b412b9242058c09584fd0d8e235442b88510e690dd65468375050d198e54a865b967200c21f3c9190c6a21a41f346558d2633e2005c7750015192e47a8778828727942068c911926286464287770285179e58d868104af0ea412b85e70ef506260108019031118f622b85068353319c0d445fd952a279420682cd0bf916ce61685b30b7a18ce615809a83db07b41e145a98b5228442e1423b985a319c48f8c1113d2324450c823b109d06a631980c103510c2e616830a8c67319c48f812d185206a661681a88c2f0ddc6858a148c231abc4c982d68bfb07b41e18c848b47168461585a28bf32dfc61583c2847b03bc076823c86ab2a542a088e106f20d5418645dd9a3e1772225c3a906650d5659c803106c50af61aa850b18460af211ec91b11de08f20ddc925011e112a051c0a3015206ea2f7c2dd1a021d4a2e0cd250b810b4669282d08bbb34943b343bf9a460efa1b7cd2306dd00c669182d0805f00c401745d99a02343a2e3cc230f350de6695837887db34ac1f645c59a56221221ecc330879170e3dc843c8acb159421e45bd986623022d9c7b9118116a63dc88c28b4720bc63945a197be31ca058c84101610b0e161891483bf077c48a4335866a248a169c2d3124503ee07d891a817b005c05e44838ee2072c241459b960e08da2c5c923064624d229fc9250a7e1f9a2c4c2450bc5158e33985668abf04c41a9453f939a1f3a299c31b169914a648c864b1229149664089248a432a041f945078a3621a42be40db8b3e233c06d89fa8a0b1a4c4904259916a0962280c4c9122913f641b8b6083072d3c5838b630dba245c6438182800f18e40038a12838f0ecc0e344fb818604dc40843fd98b20ff226ac44d0cd90ba610b869905d10ff61f98b1086432a7c10a41fd83fa0ff41b84215969e2c1c0f48b57122e08dc190821489a7108c5854215961608545a78903161617cc020423d8b5e08f20c7c18f0ba51316642801916fd01fe03f8c66894314640ff4495969e0ae45ab8321046e240c585804b0309052e0a58a948897029c2d984a0885f246431f851b08e6112c0ff44278a42088c41244238846247a166cb4f14320b344a3842380462b0453743e7922a1c2447e8c7e871f283c1f3437581b2122a199c9a911f20d62188c9190376017415f430b885e31c2130c91910d20982041c91b01ee020c0ce40b1985a02c4188428992321c4448a420b8d2611f20ddc679083a21a40dd41a9825a2aec50c8843109d067e48c851b10d2115c31f8472829f2ec4199414d98ce09020a3c3910619039e48d80df8352224a045c6f30115018e0318916819b03341ba837080c700e448d80df123a039c48f854b00c5039e06f891d0072246c49180ed123e018c19580e7136e07140de814714d6307c0cf839f04e2053a0a3c0391236248c07680e7136e148c06f891d123e018c1958147122a0a242cf805913f624cc0a687bb0f3a082a144c0391236248c06f891d123e2cfc031420b980a27620cfc07d04e230f2073c0390276246a06fc0391246246c06f80e70416262435880751319037e01c891b124603b421389b70a46037c5618147122a0c2c467859f13f624cc48f88b1033e084c491419f954a2424144819f067e0d04564419f91c6248401c891b124603b44db852308461eec5ee8a4f09fa067c3c782c2833f1f4c46787bb0072246c62d8b7d089a06ac210819f097a21f2185c0391236248c076842706160cfc1a08ac8861709c401c891b124612540768427136e071424881bd071e0e941e583f70d560c2c03e8860892b084c491449192460e745894427807204ec48d43f9800a1c02045c8d701150d5e1588c7c858720cc41881df0ed90aae161828a84fb2c1c0f441df891a109a0a3c91b028e25320a5cbc913c9037e49180ed0689022e33e87b5092100e648f803902961bcc06f808b122d037e49288ef14d1022e04589210296247c491891515f200dc19580390f6e166431b868914d62c9448e879d0cfa32340ef80de84f732141bd8b7e835b2c1c15c414b922e245401c891f092a248c04589210cfa052c37d827b0b4a233445889f3126a134c48e841d0df20fe44ee81ac84f7052c1388924835b253c13d827d12461efc31084950cb6254c148840711fe25e42f18477048e13120a5c0391246247c48a8495035a022c490814b0b4a233437b88b113e6134c20e8af907f1052e01c8923123e00dc33e8621122a12540d6808b124224941958b2512c624746328b6d0a52052c3c9872f05560e9c1ab81d7130a241413b8979082a0c0c1018459004a00b421b89530989134e4a7893512390bc62268202835b06b407c891e835b245c01c88d70b32245462c89a709323234045892109aa247c24a81ad0f7e248c1958b250e5e24745008a2f129e134a0d6c92505e206b448e44d5807224543df8c8d11ae166462c89a70932248c10b8213123a253c602891f09a70f8c33840df95e2276462380de894f0e44186448991e611f41bb8d0a88d733fc2354483985a) (q (ReplayFast.packedGroup 6 0x7ea151c92f009611143d48b3f05aa342c67b867705320abc6338503192231f41268bef163606b4151859b0b0e0ccc45087990482092c4f283548193248419581b5019230f4169892e888b16ac09185af03820b4c3e8828683f712344a4892c816f2a7432980d9095e176204cc2c314e500a648b891f122a113413881fb035601f409d8ad5038a06f40768bcf017602e4214849109721a743dd84450936137c12480b7074e1b3c22e82710602084c430809906ce00a44908b1d17122c0a22ec91d0192117205bc27100fa07ec24880b9035604ec56a81c5037a03b405b805104260d9c5928920892309c40d5807d027607ec56a81bd01da02dc05c8ac3187a247420d84430de212440d5807d02762b540e281bd01da0e9c42c86cf124224bc19582d289231bf410b8655060e0c142558c0d0cce19120fdc919092207ec48b4491922a10a44ff8916885304ec0d5807d122a148c2148ad512310d9e1808bcf184a12444eb83670a75124624885ee8de3275c17a853a8853148c31d84288ddb0cdc5ba42059242140c10246cf87b60c140d841fb94b214dc452414f93b202ec48e8af1051607ec345814e8bdf24bc3678af28b8317bc2e046e5924a233c45c46df8dbe2492319cbbb0f8a2d1c319433b875a0cea362c0f5026e1b1456346e38b0e120a36fc8cf0fd51b6649288ab14962a82368c9250b5e233c37f88ef0a7d1b1648a8925123e0a4436285af0bfa253c48b46cb90b227fc4a246c5923a249448f82511585118635284608d8727f453682848bbf0ae448c8b190f8e177a35ecc5f12351abe162858718de2c844f341d1860e074448f46ad80461e122f9c0230be62762355cabb18611aa634280188d4f247449088ab10b20742351c22514f91a8648e8b8703151a464a7891c83a3248448e866703a1036e4d4824b01b5112e5a7836b058a02442c38b191232245c58387c717fa112a269cc2d09a500ce11380f100651a2610a8257187e0292328c91b11de03ea2ecc535050d11260f48871177a2d3c22486808813102420185e5169e0b12282cb0b09a7305c45b85048903305c6168c7d18ce09042b2804311c20fb4186839100622ce454a89e509a615e2224c0391631025e0d5804d012d0bee4798ba716620b42166cc7d025a2aec166844885a31764168848105f500e603180391235185e19584a48a832ce42a045dd8062185c16840c9819208322d2c23510aa0f9a2ccc283168e2eea1f3c36907cd15061b78a150bba1a22104c209124a018c48d8923123a00e448c89170a6e18842a0891500c6246c01c89190c761f344f8454180c6246c1048925123e16944e743b7808e026c4f28b7f152a32141db420984e208221dbc12d076d0f9e4708c110d45082648e854107ce0824505454180c6246c01c89190ca2245a1f3c063123600e448c86350b322474491854100c6246c01c83e68a831a8455a8916876f15045f483b70d211a8e59c869186f21a422e2cbe90d450bee2e282fa8d4700c450a85c50d45170601885c10d47347c17dc2fb06191a86109830100c6246c25d82ea8d2300c4344c363061915e604d8c7d0af1050e60c8143123908ee11d8c1084a72f0c0f6825316fd192e3258a948513246448a863b05111a0e4ed891c8cab085c34c84788a0b026c48e86e9049609044f2850480c7018c48b819f1229170e49087db13bd093648a845710d224fc5138bac81b7093406d43938caa248a11dc23b19250aae1c982aa8af3192c05c840c895f016c25744618f76246422b8a27148a19cc42d8578839f248c03a8079039d03ae633891f10aa118454a80eb159a170a336c043094d15e6210826110f9131624c88d10ce1050e633891f18fa050c68d88391a3900666168b1f18ce247c1af809b0031103663e8c67123e279420684c51791148648c863f0af21482335c69300610b6622186be803300641bd82d88c97319c023809b04f7319c48f89e5081a09ec0b145df97fa095a2cfc86917f10bc660b891d185a1ba41784525922a1eec60a43c99a161a4c1aa42f181360b620a5c02d174500662d48c7d05b2036c00c814a85b331f41d8843d01b62a542068c671781051e4f28a9501b7010c0a3406380c6249448f88b11246036c109826916ce2b0a06dc063123e036c63a891681b7248c29c80ed007224540318925123a01f44c68ac7026e23fc1e480db033a148c2cf893317ce342c60b8b8f0bca2d8c54f836b081212a40e280df18ce247c4908cf9036a152c2f18c2d10d60eac45b82f11736192c48b8c7d04960b643b8824113ca0da4292892511622d9c19e83dc8a4b329c17f8a950c72051a1e4c923123e03b41d78329135622cc49083310cce0f2448b42f18cfa0bc4292423596d208d423044a79a1615bc0b184a68a4b018c492859f123e248c076803911a21bdc3df84990ce2177c0d5852488630a8c2184093953e2c1c5fe809308611496567846288632a7c48a8bcd0862234a01ac925006a1492237ca29088611ba292c6470a49129e4f284a680570e840158ae28cab0cac54b4147967211f40a345fd924a292c55b45b3985a302c2d941898e0a1c0c15f4089808e159402188e107da0c341c880310bfa2ce2010c021003606240444505952a2dfc32a44a791c2129a1bbc565190a2794021812d182211ac1bb44a787da2a54335830c828f) (ReplayFast.packedGroup 6 0x24c41a585571812099c64a82ab052d01061a180410e02014c33087690956205401684e9013d049e0348079119e01f447588e50c0a03b45958b2d122e165c2c8804f03561ecc498829f0096085c112822700e31dac08080fd072a0e9c03840fd891a17c4567404b80d201e4477807d165a2cac093804b13160ecc0bb407981fa003c03c40fd81da01e400b8c5e80f303b405b8b2b00fa23fc0ce8101131501c648b8595165a2cac1a5891d0e62010420d830700a60ef437e404f80d22cac0f68923158601c44908b3f122e23bc3e380b71232013c0f680711242245c3e3891900d2248c5618b3f11de086403c404f8f82013c54c80fd09f501c64918ac303da01a4002892511de01c4007801718bd01c6002892500d206ac4918ac311de07b405b83f103f6233c5958b2d122e165c2ca89150b22272447488e3047212f40e7824d027a21dc0d08071020222cc3dd891f128a25240ef877305862062126c11d123d08e64b2811d123d07ee48c87c7122d02de00980b683db248c07fc0ed18c2246203ccb2b00f22ecc07f819c80d301a448c87c7122d04ee09d8925027a233c29f406980d2248a0bbc47905fe2ea2034c069123d047e1dc881080d303b448b8b2b035601a4002807d124a233c0bb8275138a2d1408f8331122a07b40028925123a1c144a7841c83db118c4c685f5020204dc0fd4177800a249429c88cf00fa03b40de8239044e084c112891d18be24540f685af02ed08e6076807d0a7200140de8331124a233c0d58b2b0b9609a4080891d0342067460d8177122907ee47f898a82ef249445189170bc21f840dd8591129e01142128c3708e2285c29a89130ff2204c39487330d2a1c02034c177000a01a20bbc005124901a60fd817716561bfc0d580ed00fa17d456a80690dca04043d583310b1907ee3dd891482ef245c2c88b2b165a165c0bb813d0dfe233c29f8921027204dc0d580ed00fa118c47f81010bc505de09e86ff119e14fc49087cf1146229c0bb8139026e03b45358a99123a1a3c55c84c1097e0b2a0f6c5af119e1f3a08fc11f0dd506f649288cf036101a6034891483631f9c3728964823f1b7c4b2411b80722d3c54f88f510e2024c3bd4051923a216402840c98ef62c2c35686dc816f003400a8baa81672464239857b0d162ab45144097922a1eec215811b0b6d01c62918637136d01a625e84b91485019e48c8869122a115c31d857700d100ee54f88f510e20dac1628587122a26a41ac8ac117de00be54f8430800b248c002891e8053217c5e7401f9826103c37a4005922e00140cf8914803b29dc11c83a714ea252a002c1ab00fa04ec56a81c5037a03b4138800506020be4182891d0de224bc01d81ab00fa04ec56a81bd038a001417c830504e20c0448e86f1125e03b400e832b05a5007648b8005003a0b6c653821f185a085c67b8301123a199c3748c67182e0c1c13880630a722d8c5e7802908522a7c1b58b4f058a100c09d8915129e21642f98c6f114222dc00f8d0b0d2616ac017806707c631f447a887113522c7c120843d06aa279464981630e2e22a2033c00506020c1c00e8217027610a45e7853904e200bc2d5891d0cce062c3708859122a253c1138029103601145468287051e124c23d86b1157a0a2c22a88d9007d00ee490832b05a500be02c87d30d4d007e48e88590cce0cdc298845500b2233c2d782050d4100760d5807d02762b540de800505f20c141388301123a1bc400e89170cce0c1c0768c0d116612ac0168bcf0b56172c19b8d0b00c606ac03e813b15aa06f40e2800505f20c141388301123a1bc449780671a362c1c48a8bcf129e00dc27c8cf70096319c183853916c603b40148429151e0cc419f834105ea1584095801f0d2e28046008262803f24743748c2d182e2a7c1b58b4f058a100c15c8587114222dc22485f3049a27644d48b1b07160904193874703222e9c0f685a4803b01f400282f9060a06ac09d8ad5037a09c4180891d0de2303408f400584e206ac03e813b15aa07140de80ed000a084c5a2801d00fa09c41098c25062a06ac09d8ad5037a03b458e83a117120e6200ec3671241001613881ab00fa04ec56a81c5037a03b45e78915123a1bc4064891d122e216448a8063179e253c01b866700fa195409d82710de2305c38c853903562b540e281bd01da00a42148a8f153e0dac5a782c508061a4c2d580b7194e30f417582ef044e07ec03e8271122a06ac5e7891d0caa245c4a788590b5602dc17782eb187a04ec3788ad50362126c48b891d0cce245403e82710e322f3c214813b194e0bac1778227044a0aa414d82b1055a324458e80050706293409185e1084a0262002c04b0a722d8c03e813b04e2245438c8917123a089c58e8b07089231f41d5807103562b540de80ed003e018c09d8b1d19ee2f3c01b8c2d122a24744a786670dd2305c138853916c603b40148a8f153e0dac5a782c5080600740028bbf18de228445b89a9163e16f401784571636024c342809b0762279401d82f50f5900ee3d483c8805f14e45e785ab005210a409d84cd0a02133c30181230faa24b41e784750625007e00f82f50f59007e16a83cf157a0cc41fa804d085a025c4ce8a1b007600bc059801e83630ab42e983db03620e0c1ea41fb84921ac447f8455017e0a8c48a83db036a0f444a281230b5e))) (q (q (ReplayFast.packedGroup 6 0x24544a7891f0b560362027c0390f52342c34c86e9030224940028b8d179e2c1c1638b4f058a100c08c8917011631f448f80370f3a30b4027813d026a259c5b18051036a0cac1eb82d511b20fec02f8cf9122a1fa44a787bb0c6e301432f8aa50e5e17cc4738c17073631bc25480ad0ee222dc05b8b1f00fe1eec46c879d091612342d3892d0a321d14143865704c901fe2b78c9500f2144c2eb80af08422a3c22b8b1b153e0af40c1838901620ec420685a306d23214470807f13d2150203cc33d0e5d017e492818100a20cac16a88d9009e04d44b3891f0f3a1a645e78119122e194c42c86670b562a9435a8417050e0dd403c8513142e2452028c915124a013c09a8bcf122e24842d5891f0cce2164329814112ce04f43ce80370d32060408c87e9129e1eec31b8c050cbe0a1c1ba892711ce124c49680af03161afc2108459122216b435888d9142e282449f873f101a157402f404f923e24941068921122e21643298181179e04642d5809d00a22484333891710b2194c3ce8699000a0fd402786770a06053c20d89150d7e253c31b8559151a093a028c3cd06621b1c028894f122901464928181079a0d0419f820d12422f3c08c8917050e0dd41478051154e1d544888915019e1164264409d9242245c2d5866710b2194c3ce86990426089c35a841703160a1c1ba86e1051e0a2c55385031119022e48f87b50d3206044928bcf122e00dc04e8925179e046448b80370cfa1ed409e813512ce022c0d281871622245204ec20d1242216404e84010bda13b41f089150662013c60284ee813b245c49088590392046404e879d0d3206940458a8d0c0217dc27981a0834b022c46b879d0d32245c49081a118b224520d0c85908360b6433a4187827a235c195867d0f6a1a6404e875d0eb2239c47683090e5e187c315833d00be144c0c389550e7e20920c0c2711249053e2818549030104660a7813d023206842d7820c8343053c09e8ac7097a290c077852b1229046608c8925000a246c260814f151a2484329891e8233053c2d7891b000a248408c878d0f2a247c3ef84b71229053e0a78795122e233c492800501f624520c9c2f504e212b20bbc393074224941ee87e6829f1e543c6814f0fce249448a84b3096e10720acc8550775053e002891b097224520a6c8f305a1049e2d3814e8203245422b87bb150e1b4c0f7887c80d716e403540ff80c207da019c07b006503f60348922816f24743748c2d182e31f458f843d029901e64ec891680d31bdc0318b4f0dfe01f40d58ca718fa016413a8041168a28d461e891d182e30b4374806908f21e4c6338305153e0c741b582c5080601e40048b8f095202dc58680ed01be26345b1819d0bc60ca41d5810f1a1606145cd89e718de21c43b8850480f31bfc13a806900fa11e41818b4500f2245a05bc9190e0a1c0c05b89b1122d02de295891480131bfc13a8793168a28d43828703016e09d437f8b45123a28d403e8793001201f40d58b0d0b5e233c48a80ed15b6033c22b871b0bc622242b1891680132c6c0d5891501da2b6c586831d08f20c1461e85e310d60ebc1d58185122e305c6168b630dee018c5a78041153e0dac4f38871058a161c4d48b1f119e033c38287030b5e10ac6858009123a1ba420188a1116e1bfc18e8915194e01642f0894f083a292c5ec86310a3216ac57e860d074607fc4118cf917fe2a3c364802f14c21a14271800705e102de48c8961123221a448e8915123218ec2b880b70a2e280205bc915123218ec067891d0c5a0a2203cc91d12722482038c7dd129e292a034c04901da03bc295891480931bfc113822513fa06ac03e81a50a461af413a8b45123a245446785af122e253c52582910a32012447f4041808224643e38916809f0fd44a181590e250106027891f00820cc40348b2b000a01f449288ef124617d44c680ed119e04f409b88ff033a107c08088ab0c89013e034804f122a01f456d80ff1245013e027813d0c0a17d2027c04f01fe248a027c005124a01f448f804106622cac46780790bea02dc0ce8137020203f403c85f5026e001449280b7123e1c14595807d033a040448b804f123a248c03888ff149628042f1847901c6248207ec7ed115624841a9892280f30014492806900fa233c48a891f00820cc448b8b2b0b22013c48e88e511d6248c4a780fd0326040403c87ed04ea292c14887dd0bc6027c47f40fd809e305c0318b4f001601a40d5807d12ba2d8c3ba8c49122e16545df8c6f1142247448f8005124a248c01b86e9185a22dc48a894f11d62394653804106622cac5968597069616440d28139153e23d443889a900e2292c633891d000a2494467856b11461cac0b182410322001449288cf0ad622ac451892119f224c4238832900861ecc1a184c518fa129a04fc04d078101e65958b2d0b2e247445588a3124224c439584710bc61ecc1a18217192901c64918137027223fc0028925035601f44ae88cf123e010419889170b2a013c48e87dd0bc60ca443584a08083248c020800512490106020891e809703f40ef4041922a01e4034807d11d62394076804f0356049c020829f00e2089c0254071965601a403c88cf00fa1814076804f03560a7c0258217044a01c2020cb2b165a245c2cb8591123a24c43958471008224742c8847116562cb448b85970e56) (ReplayFast.packedGroup 6 0xb32059c915084a0acc31b8148803b245c07d891f00fe1f4c0098017003a21a413b8919042602f448e80c70186037a00ec3a7122e247c03f87d3000a246c00e80bd018e030c38680df123a245431b8005123624542128213123e025c03f812304e21e4c067814905650076148891700fe247c4558097003a1f4c002891b0246246429b811f070a02cc002891b123218ec48a40b3824a24741d081db0166033c138879282932394161413b922a10945c58bd6824b246c48c8537115601643e981230df210ec25182870c2a21fc5f582b702a211ea08fc3a7024a245c002891b123214dc0a480fb00fe247c45587d302461274312861f023e20445cc80c703b61c3448a8b8b0165049648c8005123618ec48a411f922e001448d89190a6e1474593891481f7247c04b833f06820f1c17a81c3123902ce48c89150c76049204bc91f15f2245c002891b00fe1f4c45581db0096019a03fcaf91241007600e807f043e167203fc915003a087c48b8af9000a246c4778955123e00dc48c81190166117c31d8921066e06bc1d6845700fe07f41f58839172501fe48b80051236007448f8037043e255457c851d012d01ae0bf84d6803b007448c8005123601fc25d8915122e14dc059886900d502ce443888f0f1101ae48b80051236007448c807f122a18ec29b87cd08ae15d42a6855500ee12ec03d891f00d6001448d89150c7614dc3e6854d0aaa12ec02c85bb122628a457c8aac80d702cc148806b064a1aec43c893d024902ce002891b003a246403f89150c76245c29b87cd08ae15d42a9854d0aaa12ec48f80b301f6245c002891b003a246403f89150c7614dc3e684570aea15342aa84bb0c4a18bc445887b1106207c57c8921061e1fca07dc3e510f22be413885c3127a2ee462a812480ff02cc03f89f1123901fe00e8919122a115c002891b0c76247c02c813507fe2be4138892109d6007c48b891f15f2248442c8667003a2464002891b0a6e01fa05aca950169037e490885908c903661a887a281a71a0c35c40b3800a007448b8919123614dc43480b2816b319c61681a917d20bea00ec0b500390276006801300ee055a00ec04b04e201843518415003a0ebc19a401d9886018420a82a5123a0cdc09a891f15f22484333806107fe09c427583af06ba007402c809d000a246c11388ff01a6036448b8291018e1a0c48a84651096253c022888f175d02d60258337026a247c4b883af07fe2be41388061124213ac05a89f1042601ec48b8c4d1336036205ac13507fe0cdc48f827109d62be4490806100b225c406a83af016a07e420a835d1886047c44888ff12f2074423c40d981aa0ebc1ff833706e219dc0fc8aaa816b24841ff833702aa20e453989168167246c48a89190c7623bc25c84f5054201ac2dd86a4816324541388793019e133425d804513e211e448e86970b1d02763ed86790169025e002891b122a246422b8a3f0c760cdc47784b90542149422f888f0a9a02ca045c919164e14dc48b40819232245422b863f11fa11cc28a86a480ff2464455889103b629cc4a28a290ffe20240ca4079922a151c23040518dea1b2a025c04f122e24540258005179e16bc328404b809e245411e804b00a22b1c09e80790f162adc48f407980a2246c0278915047a2b1c025813b0dfe247a028c04b0da2247a025c04f122e012c29c891b0b5e194448a404b9242013c467811900a2245411e87bb00f209d417182e504e609bc48f807f0f76013c11e88cf0232245c47788e311d21dfc3c8891b0bea06744b286bd0a96178c19481370a460a34435810d0c6228841b6802d123a125c025893e80ff06c43d5807e80f31eec027823d036a046448b808111de238c474877f0f22246c2fa854b00fa04f409b813915b6037c0ce88ff065230942f1886b181a043414f8079051a0db40128631123a00b44a0849703bd01e648d85f502720ca409b88ff00fa013c11e81ab15b604f4467891717561f04000891f184e2f7404b8079123a144c3188a65088202bc37e40818f76013c11e8119122e183c02781190102084c48e87ab123d020603e804f0232020448f83a10dfe0f740de4081923a1eac48f407f923a0e841ee4051809e245c0028bcf0b5e194448a404f924a013c48e821300fe00e44928bcf0302013c48e82130f52014448a80810ca6247a040c917164a33dc3498c19033600145c68b4f160e0b1c1628a9f0572161c3b887990f7631f46858315023216ac02f82d50bda1cbc1fb83fb16c60e74056891f006e30b458f8c6701022c1c15c8b4f10e22e3454780c88103026c02385a90af200841b48c911926286421188e10eee0de453f830d16fe0d8c6428031167208ec3ec8a8f0db901fe55289208043319c5a78b07058e0b1454f82b90b0e1dc463e89170136011c2bc83e7190a2dfc1e185270041017e48a8bcf0c6e0cfc1a0897900be1ac4147824915b225aa02fc28d1222116428040518f6a013c48e8213030224945e7805100be0cfc1a086b10eaa25e4158824880bf24940c082d5080206044928bcf123e046402f8925179e1ed448f86f311ae19f408c813d122a059c1fe405f894a248432986f311ae19f43da891502ce02042298b11093218dc1f98a8d1411014613c8910809f24945e78917009e0144027878b124a001448b820d027a03ec48a40519242)) (q (ReplayFast.packedGroup 6 0x8ac119864e815702ac0678793044a259c50380b306560a3c0b98b990d7502ce143829111fe25e404f40ab923a24544a7891f0bc216bc31b8425119e051405982fd0a7a124c04b85d509ae078c05540b3919e16bc48a8637028a265c48e894f123e17846168b8d16c62a7c1b58409182e12a437488b7084a319c5a782c50c5e2a3c055809717fe0a2c47a89a70a3211341038c7d0bae29843b8825b160e08542718241016e026c2bc804316fe2a5464280988157247c330866f04561e9c3274099922a18bc5c68a130cde047c23e8bff0516149c31380bd100e342c2e2405f803a04942d78123000a245431b8615110e03ec0018921065624d448e891f007200a44a78c2d171a2d8c54f836b0812305c25486e9116e09c40e081b507be33e4653805918ce2d3c1628d1d00be03ec0e083df0656233c1128967133e102c31182870a3a0a3c47f84151731017e3c9872f0132247c00e80fb122a0494091800312420cac49a891d0cc225c44a7827103820f7c31b85af119e1e4c0678145012e102c02f86488133033c18e8317074e0e6c0c28b07151e31bc15c877110e2090458f8b0b013616a45bf8043046a2a5423e809901de03c44ab849d0156269c28c867b08162a0c286805f18fa1534209834f190a2cb45e981f9019a0dc45378bef020a04b458d846b0b8102ae48a8637093a233c2d78145123a253c2f08615084a0a1c13180970926184c22680d70ce61b842ea84d70d2a08fc391825d08d202ac08f85530539026600e88cf024a16bc48a86370246033c0a280050c2a221c4a780fb0c92293c2058631074620a43648262812f245431b828704c6285c2268b7a80bf001448a81250c6e048c077849d036e09c407d80390a3219ec20580c70d462fdc20a4003824a048c0028b8d194e319c48f8915003a18dc2d780fb00722d3c54f836b058a233c5b188ab0fa60acc47588e5016630b41388003122a247c09282710566239447581230c6e03ec333805f164a084c3c98917019e026202fc91f0cce016409280b300be1bd43e988ab0246001448a8637012e03bc24e891710b201fc25589270ab21ada04bc91f0cce016400e81250166017c48a88ab0c6e16bc4678097042e02d44cb86a1122d02d64b3891f0cce0bd400e812503821f4c4558915119e02d409285ab122d02d605a828f142e23fc28e814e816b0a1c4a78916812f247c02c81250166017c37a82f5122a09c415988e511d61f4c45581230c6e03ec46787930c92033c161840b012d000e48e8c19164a084c4f8809d027633dc3c9807b0d62105448b8b0701de255c067872f03b208440ed82b9093a05141618a3b00060a4c3d286c709de2a3c1038a730a9a085436e8be7089a059c3b8848312e2141c04d835f18161f6463e890d163616a413d81a91a160b740218a9508d60532059c91f024a270c07d405f824a017c2d5891680bf245448f801d04e207046168307024a0acc47288eb0fa622ac0918005171a329c63386370b5e03ec01c8b4f153e0dac16288cf16c602cc07780e912ae127448b8b07143a0ae40a282c3151e081c43880c90ee2120c1af8c0b00be007448a81250c6e247c15988e5024623ac16188cf0b5e05140e087d31156016407d866710b21adc4a78a730a0615641438263164a106c06984930c26113436487230985017e48e8c19164a084c0e1805f013633dc53981db152207642d4804312e21c7c3d289af0006243464986dd06f6059c68587d9016902ce48a891f04e2070409282b311ca23ac0918637027624743d380d1016609ac067899509ae1e4c2468493042e249c14382fd087d034648f813b123a199c17a8271060e1f4c45580fb119e052450e813f029e147406886228293247c09d891d05ea0704092801d056623943e988ab0246016448a86370b5e03ec4678145012e085c602814908a60a1c50b84930c26144c39189ea816b31f42bc80b4829f20445cc87ee812f199c31b8649149e2f7427e8829127e1b2404b413b922a247c13881250566239447587d3024618dc07d88cf164a084c4f8809d068a1e4c03d86b1122e033c5278bdd058620ac414813b14e6147433f80c712e2261409f8810829318dc2d788cf084a17a42104145922a12344a485d4827709443e984650e1a2474059821316790496002891a823f246c431886715d624c4315849c80ff247442c807e81f703ec002891a81f724540e0801d0163017405840df8e9e28241f940c39232143c0d140b19232191c15f4097922a085c5008493016101fe22184aa803b001448d812300fe1f4c48f8917122a007448c85370c7618bc24e8625026a21a422b813b0aea15542a68401163a1c3200ec01d122e03ec48f807f012e01840434097803a03ec48e82130e5d021e45587d30cce21643978227044a272c5f68928803b0e9c48b80fb123e01fc3e980051236048c00e891910d214dc48a842508ae18bc31d8575093a100413886250a9a25b4187870c803b007448a808700c21aea043c087000a246c48f8917003a0e9c03f80970fa6048c06383610e1a037c48e809d122a1aec0594087807204d448f8917003a03ec04b807f0fa6021c002891b123e01fc09180b2810f021c48f807f0fa61fd40c94087923a084c1ce83a5147609c44f881450a76071c0ec82f7037e06cc0ba8179010e059205ec12d0ec2) (ReplayFast.packedGroup 6 0x1dd4492804f013a329c1098301000a2e3417582f3153e01ec47a8bfd0d6205842c3848307961dc463389250dda342c15789210d2633dc6168925000a2e3463e80ff05322d8c648887104961994021828311c2279454a8b3906de0c340188362804f009c492800512362bd4109830104e20fa41a483cb122a236431d84570a3614ac4348507142e012c17582f3041a12ec067892104da04840798295180d009e49282130602001448d833f068225e423c804b122a167c31d845704c2245a00cc91908ae246429b8ac4801715342be400992460064024891509721eec0038539123214dc31d886908ae009c03384f500f21a7433981f30efa044c12182010e1d001e48a800700061f2c198800b003200240dd85af0092012c48c8537006a191c48e802b059501260058019001201f400380030b5e303c0248ac3123a1be42d7800b0032002403e800708f20c1c0288539122a21a448e853700ba18ec0cb894f08ae011402f83eb0c361ebc20d85550aa611b2028cac3123a001c00189150c8e253c1654049923203b429c88cf0f9606ec0bb85e306621f8448e83af17ba11e418389150c6e253c02282870c62285c489853508361fe440987330e5215442554019800e0acc490400b800e002c159892080172454109891d0df2253c251800700061f2c3f187e1008a018c0d582250426089c48e894f0596292c5b98098800f000c0d589b511de18342fd85ff0c16248c0348919007203b43e68539000e21ac467800b0b5617f44f886911229002e49085e3044a084c113891d13fa1be448a894f0016246407680488017002c113829111fe0b7c04f400b850e285c04c880d0331001e49188ef0bf6182c2ff87cd13e224744da8003122a253c04a8051124623bc2fd860b0bfe1f340348919163602144f8891d0dd230b460b8039169e002c3ba8a9f11ea161c45088b70a722d8c4388915129e233c30689b5005231f40768ca711ca23ac001892119f206d4055899518ce02cc48a8c670f66248c4f8891d0dd230b460b8039169e002c3ba8a9f11ea161c45088b70a722d8c4388c7d01da329c3738443000e085c4fb86fd0b26214c68585eb090e26a413f86ef048202dc5098146800f245405c80bb17fe248c0da89f1123a1ba46168c1700722d3c0058775153e23d42c388a1116e14e45b1887101da329c2f182ff075e0eac1d98185000e342c4d480190d0a2a3c01740b38166248c29c88cf035600e410b8225044e13944fe81f50c621e8c02683288167178c17f83af07560ecc0c286311352090405b866c8157248c4778921036a33e402885fb0c1617fc3e6806912322c6c04289f1123a1ba46168c1700722d3c0058775153e23d42c388a1116e14e45b18871122a253c467860d136a00a437c8c7d01da329c47288eb000602ac46780d70a26025c3f1861c815724fc0558217017611342f182ff17fe298454783af07560ecc0c284e3007600bc68580070d5102ae2b78923124206d467c89f1123a03b46538163127e085c2f182ff075e0eac1d9818518ce342c06d4099851e124c1a886c2812b16ac2fe4085924614e446785ff0c1a26d437b8915173e00a432182210f7e0374262406b8dee233c101875f04421efc22684c480d323bc03583070bf6182c2ff87cd1246014404c860d136a11e44f88217044e247437c8069087621a448a8457010a139409089130e320a1c14882de810b030406b851080d7026404a8869124617fc4da806900d602ac059807d00a2183421d80d701961b843398085122a21a449189bb05d209cc29c83290d0d02ce29c845b1482146c094821d08ae2452055c92300a201a4434860b0bfe239447582d701561984339891508ae0fac23387b30c52131a055c5ff10d2182c16b89b51246183421d80690df20a2c02f8914812b025448e409990d2113c647409591de2b0c49140858ce621a4067846708ae245202fc05d175d014649180371232017c028891480d724843e988ab10b21bd40ed89ae80bf248c01b88ef1246087c03e828d0a6603d419d8479060e246430585ff0bf626d400189f10d8a24744908441004e0cbc3268bdd0db6233c28d8427071d014601b800300a2009c32388cf0b5e0b2c20e88ef146a25a463d85090c9a10ba028c07d0c7614dc01b89ff12420b24525805f11de27c451a891d12fa31ec3e4805080bf24843e98003115615ac45f88c700fa00dc10f80950cba29cc493883110021fec2708411123e0c6c4f782ed14a624744808a0480b312ec042891a80532454246806b0ba9000e0018922803b18dc24985d4800703ec0258917003a03ec48a8125000a048c0018921065624d448e891f007200a413881c119f2329c02c86370b5e233c30a894f10f2017c055805f003a04942d78123000a245431b861510f203ec0018921065624d448e891f129e178421281c100b2233c07780e90c5e02cc653801d01f6245409280050246000c490832b126a319c48f803900522e345a78a9f06d60b1458382b9040e1dc4120891d0dd230b460b8b630c6e2a3c43880c901362dfc11a8a9519f2102425488b7163e16a402180ef093a06dc07485af119e017c4cb85e1084a0f7c4d385190cf631f42eb85a7018e156c2ac854d190a096c5fb86bb01320a043d3822305160aac26a40b3850e0a3c24584930d76025c26b86610cde)))) (q (q (ReplayFast.packedGroup 6 0x59c6858271008e329c000800d001e0044078803300f6089c482847718ce240412581350656057c0948277029603cc01a8a9f06d6245460b86e9089a2efc39b88f516d609540c440358a0216ac28c8cf90bae010c47a85870ee209044f28a95167223cc01a88470c72014c0c680a100e500d60188056800300e414c8c91055e31f42008b6311b2006c374804f0b6230b40108c17000a2e345a78a9f06d60b141b984a9116e245406781671a1609c40238ca7179e00d41538271027e2f4c0a08967130a006c02785b1019e2f3c46c8401027a0004157816700421ba40238ca7000a2e34056809c806b00d44908cf70d262a3c0908697144e1f546028b1b09fa046c01d809b0b662c7c1d8840d00862a544708b390062015a0a5c679086e052c233413580361ba402785b1185a008460b8005171a00e45a78a9f06d60b141b984a9116e0abc63e82991922319c125840116c6236448a80cf02ce342c0238ca7179e248409086930d2e289c3ea8a8f163613f408d803b03110486546809c81e7245431b8145096210aa056c6e9009e16c46168c17000a2e3401c8b4f153e0dac1628373095222dc1578c7d05323244633824b078a259c1fb8317063a059c6858ca70e5e0e6c1a78b07030a02b468d82b9151e09540ca8188813b245431b8b63185a305c01c8b4f153e0dac1628373095222dc685892119ee1a4c2d582870a022a3c2498457089a282458d803b02362c7c05b809b035e010c206809791c2061a013c65b02fd008600d804f179e084c180809d04e21e4c175807b0d6202e448f8a3d004e04fc1538985045e1cba00dc047009e329c0028b8d00722f3c5a7891d1832084c180819b013a245454f836b04e21e4c17580cf00f612ec35880b9123e236451e8c2d004204f409a8bd316c6000431b814502ce0abc14c82a703b2342c63e8c9103c2319c4908693122e16ac280809708ae006c58d88b711ea1abc12588710ee22c1c0c48bfd0cc9011e0238914817b21c43324047979e011c4a78916813f321405e404780722f3c25a8453051a013c6538005171a2d3c48e8c1904260274358891f147a30b4010813d027e04d44af8bd3034e1aec5b1809f0f2618dc3218a6111b22a7c0bb82a7053207640908c7d06d6342c63381e119220b144908cf70d26011c2a285070e7a21cc07981d30a5d011e58d86af11ea1dc4371824b00862384685813516c6013c6538005171a2a3c08d80470af22a5459c803100ad06be1d88633013631a401b8c2c830f198c0bf417989fe1efc0c3407580ea00545d2405780ae05e41df417f80ae05fc1f641a98f3a07920cac0390929037e3a680de8267184448c405980c60162085c26f0d45041e129830a81ff067c48b400384e2000c07f40eb88a612d432140658f7e19f405d844d0886019423384d510c60aaa06dc91b00c62d3c34f82c4819b113c6474065820e1ec434640558c7e275456d403d84de09d41388923123e25e402a82e1007a068c48a8439156e036c49080cd082a172c5cc810b126a0192066c19f122d028e58385de80b3246c31085d080af0654186405584e2015448a819f122d015609e805700aa0194491891d122a01ec02c82e1007a245c21d826f05be04cc20a82910b960ebc05180b3050d01964918c17123a01f448d8a9f171a01ec10d82e1007a246458d8197034200e439788f509522d3c2c387710f32245c5838bfd06ca24841cf839b00ca30b43748b1f04de2b8448f8c67082a2d8c12085cb10e20ebc1d986651a162a3c04d809316fe16a40758adf03061f6439d80ac80cb248c01b891e80ab248c48b805705c206a403e891b122a18dc0d789190a6e146c03d818b027a0b84435856904de04cc4bc842f00aa033202bc05700ca25e20d7c07b027a00f462e8365124106a603d85cb00aa0b7a0d3c13f080d0696067878705d9068e48d8a55158d068648c8039034d065e48c8039169e1dd20cac39100060d8a010c003004100d60018034804f000c013400980122492035c06b124902c6058892481fb03f4492407180e22492027c003009d064e00185408317233c492418980060eda0c3c4c5124906060c4892482ff000c1bc417980060dba051c0a3124905de001831882eb000c173416780061ea20b2c425124905861c6892482bf000c2524157946e24920aac3ef124905460af8924829f1784492414d8fba24920a4c6f91249051e4f1892482771bd4492412980062c52092c5bf1249048e57e892482272514492410580062a9a07dc7d7124903d6525892481bb183c49240db9466249206bc9ad1249034e110892481a318bc49240cd92122492065c4331249032623f89248183116c49240b980060b5205ac40b124902ce323892481571214492409f80060f4a04cc8a312490216382892480f316ec492406d938a2492034c7031249019e3e9892480bf2394492405191d62492024c9b5124900ae3f189248043009c1048b4f160e0b1c1628925062a30646168213060200145c6802b006a248467b8049009e027417582f3153e01ec15c86b1154e161c24183cb0e5e0f64036839d015a01b46338b07153e0ae45a78925000a2e343d482af062e03fc14c8d0b18fa06145b18c910d2621c41258b0b0041012648b819f122900d630b8924805709c44924027924a09c45838917004e2c6c48c8039169e) (q (ReplayFast.packedGroup 6 0x246c48f8923006600dc0cf40339236007429e827d0d3e01645a782c5171a1b8c34f891b003a14f402c8b4f058a18dc05e84d1052233e4490892301fe329c5c68167040e1dc40cf813f0a32269c62b84f70a9a169c05b8be70086009c31e8b1a804f2c1c6338241182e31f4616891f01fe329c5c68b63004e1a0404d8579012d0076490891b124603fc00e828d129e24744f8807718ba067a00ec921124603fc00e89f100ee01ec62e819e803b2d8c34f8409171a305c254891d0dd2246c48f813501ea33e4491863701fe329c05e81670066246c48f8923003a00dc0cf401d9236247448f813501ea18dc05e8167031202a4258801d091614b42498a170a6a014450480af0306247448d891f026a0144057892112460c8c0b38443016220744108817075e237c0a382170e661cb454886b283070a2c33986611012205c34a8729028d00ce68580c7033e053c0a48183000200ca0c1c037050e01145a78c2d003a122c50b82c5116e02bc13e858710e21dc40c18443030e1efc032867d04ba2c420c3c1611a3a1ff40c34189923a247c0a48286830f113468d8d1d107e211440284870da9060e67c891f01fe329c5c6856f02be058207fc0ff122905662d0815918cd060605980be81ff248c02580fe82f317e42e38599012501ce0008072812b000404a417780021062004c00100110526000814882eb00041bb40078002001c492402b800200aa035c00100d5047e000811f1249021e0008087124902c600080b0803f000400f892481fb000407e4071800201c20b9c0010d8905ae00086d882cf00040c541658002134a0a1c00102850586000848082bf00040bc4089800202220abc001094d055600083111249054e000823082a30004165414f800205920a6c00102c1052e0008156828f00042b541418002055209fc00102a104ee000890b124904d6000814e825700040a64129800222ba092c001028d048e000813a82430004092411d8002048a089c00115350416000811281f7000407d40f5800203d206bc00101ad0376000811c81a7000406940d180021f2a066c00101a1032e00080ca8193000406440c18002030205ac0010169031e0008631124902ce00080b28157000405540bf8002269204cc001013102160008084817b000421c4079800201e205cc00109fd01b6000806c80d3000403440678002019a056c0011545028e00087ec814300043f3405f8002017a028c00100a10126000804881232a7c048409f974e06e4235820b0cd605fa04bca9516fe027c02b4093846a247a013cb0703d2245c34080270072179448c8b0b0f8e2ef2013cb4f004d0006000892281172d8c5a78093012d00160168b4f04ae2a7c5fe4001800a000448c4005800a246c28d800110d2022c48a409d8146245a04bca9f122a1f64356818280e7002421c87cb01ba181c25889a480bb21a458d885c80af33e4490846b091217740bf405390d20332027c0390b6a2fec0b540478aca28440c8403598fa0c7c2d18c850d55003e63e8c2d06be15e42b2800e8067018c48d803900ba08240a4818117e20afa016c0391232018c48d8915122e14dc2954027960e245c0f486810179008602589188003000448b401b985a305c05b8579001f010c04b400391c2009a000c021182e006c3748047009e329c0028b8d00722f3c5a7827102ce16c46858c2d00021e4c10b8225044e05d4001892116c61a4c42c85ab001e0a1c49d8659045a1a0c0198021009e09c40008793044e00e411281751242085c00d8047179e000c2d5800f050e19643418859127608b433c869316c6259c2d88c2d02ce342c60b86e9194e00145c68b4f002602fc1a08105123e319c53780b907ea19a446c8b3318fa21cc38e819718de09f43b886e3005900ce4bc82ef123e319c54f89010cd2058c1b585f318fa0b142048c6f095223d43b888b7005b21c405b8b0b0311003e00d804f04e200043c98227044a05d4490885912ce2f3c14788ff0d62105408280b907ea247c3338677018e20440b98914800309c40238bcf000202e41a0832b1242003c01688ff051e0aea016c01b04e200e400080b90656248442c869319ee0cfc1a0897906622a7c48a80cf02ce342c02785b10042329c0028b8d179e11e4480891f18ce1b1c333807f0956058c016803318fa19f415883f304920b043588415051600942478459143e119c26d84dd02a6219c431825880671ba46168c17169e0dac1628373095222dc125804311c223d42c387710482279454a8b390062015a007c01b04e200e400080b90656248442c869319ee0cfc1a0897906621ba402785b1185a008460b8005171a2d3c54f836b058a0dcc25488b7122a033c0b38d0b194e1a5c32c8c05045a23d42c38771001e00145c68039169e2a7c1b582c5122a006c34b804f0b62033c5138b1b11ea161c3b88c0504e2000405c832b12421a4c19f834112f20cc43748c2d0042305c1b984a9116e059c6858ca7044e23fc001824916c6247c63382b1025631f405b8a8f02360622007c4791202247c63385f3121e19a40b1824107162a3c63e80b713ca166c0218a951616238404d87830325000600081b50269000601c8299123e2f3c48a84010c6e32441578c7d055a236400d86e9009e16c46168021182e00145c68b4f153e0dac1628373095222dc18b831d019e) (ReplayFast.packedGroup 6 0x3243ad8123001e245403e81ab00aa018c00a80ef01da24645148521002204f403d8347072d00463a4875b123a245424c80cb01be15b44e38010802b247c044809e80230384237400d800e31f403b80c90e92247c3ad8301060e245424c800f00fa015448b891d123e199c0568077024604940b38859025600fc04b828b1402045c24f4007922e001c00789150022115c48c80ed123e007c0078015122a004422b891901da003411285e2802b003c48a801108ae246407680891242027c48f4011801e004448c80ed000e247c00f8015001e004448c80ed001a08942f1401f80121af200ac91f001e004448c80ed01120054561891d122a01f402a8167124204ac42c80ad0cce081400f4011801a001c01180ef0a6e022435e8225123e00442f1806e8047146c011401f8112247c0078015158624740068007122a01f402a807702e6216405682df003e004404588fe8047003c00a8ac3123a0034051891500fa01540b380b310d2067c28380ed0afe160c04485a709ca147c10b814d0c89007648e86e9123e319c0b18164802b2454025819f122d0036051800f122a01f402a816710d6029c00a81190096245c48c808108ae003200ac9150046033c48f80a702ce003c03e8055003a175c003807701ba2484014891f00fa03b41d58015015204240ce8009122d00a60cf89168047247c0538167001e245403e8055003a175c2d380cb1586247443580a3000e018c5a78a9f06d60b1403b8b630046245443583af1232115c2398916804703744908cf9005227e449f81ff0046031c0e9833118de114c2b983ab002a00bc112808f02121daa017c91d0dd230b45b18a9f06d6102460b88a1116e329c007807d122a018c5a782ff122e2c1c4a782b910e20162014c0a7123e059c03b80dd12422454007807d00aa00742e7849309362b0c48e886b000e085c32a869b14020c1c05f829103fe208c16f867f00ea1f0414281d7122e25c40cf844301da3024255401d8146003c561891d0dd230b45b18a9f06d6102460b8063169e0b1428d8b1b11ea081c45088b712320ebc28c851310e2342c1d583b30a3a329c0538007122a01f403b8167123e319c06e8149124233e40da801d089a114c0b1828704960a3c02187c1011e2a3c17f803b030a09040ab838b005e1a140b2401d814e146c48c83af02ce01dc48f80dd19f22484051800f158624743748c2d16c62a7c1b58409182e018c5a782c511ea081c45088b70a32144c4388d0b07561474653886b000e245403e80550052059c03b891f01ba33e448e86e9185a2d8c54f836b0812305c45088b70a32144c48a800f091a126424985c90836147c00e8a0116f21b5c46f89a90996204c4028447014234743058b8f02c100a62ea80150f82023c05482ff019e0914014867d00b1005603181b500fa06ac00a8139009a09cc3b587a3187a063a054c7c1011e1e4c4b482df02e613ec49040a7922a04f405e80890bea03bc29540a3801e028c076891501de14aa051c00f123e087c48a807d00aa02240418011015a178c4904089827a02f45634083876a24641d6851b10d6245448b80a708a211ca037c0ad1241004603b8167069a028a006c0c30201001e48f800d0022005c03b81670106003c003806f001a245448b8329033d020e06e892080df003c041800d0022005c11380f7051a01f403b816701ba248448b85e310d6029c086806f120e305a037cb8f001e018c5a78a9f06d60b1404180f7044e0034008801702ce01dc06e89210bc6043c47a82070ee2072c3cc806f036a33e4685807d00822d8c073804b160e329c17f8bfd18ce18e412b8088814f24540b38919030210ba003c91f001e001c48b409f80ee059c06e408b923a06ac147804d1402022a04bc91d015a199c072408f844a23fc52a84fa8117247420d86fd15e224041de407b8356018c1b0835b02b9005e09e80bd0345004e0098017026e068a03bc00f01fa247a02cc923036a03b403e8b8f131a039c0ce877106520714685863902c100f60cf89148067033c0d2803d05e5003e48b800f122900a605e81670cf219cc07984350515007628c8149050d003e0cf891f003a246c31b80bd02ce009c014891b001e030401985c900a6246c491891f003a009c0078121017a059c060849302d610ec48e863701fe0a344f8807718ba084c29b80d70ad20ce462681048067246c05e81670e79003e58d8b8d151e1a7c01c8b4f058a09f410387711236247c49180370dc6007405e8c6701fe329c5b1800f171a2a3c34f8039169e0b1413e82070ee2246c48f8923006e1b8c00e8c2d18ce03fc6538b63075e00cc10989f10b160cd403b807b0672046c0458cf701d2083c397835f020e2f0c0bc822f0452011c54a8c191882010c04f40339236247c00e80bd123a253c04a400f9a161a4c04a8113051a253c48e8c1913e201dc08d8c5d19ee003a013c0bd096a025200ec01d0a3233e448d80ff194e247c4918033097627c448e86e916c61a7c2048b8d182e12a4490801d00b230b445b8c67005a2d3c162808f163609f410387710482011c0218637017a032c013408f923a246c48f81350c6e02f40b385150b9e175c2d384cb08ae053c4348567015e2e8202cc0ff13e2247429e80a7011e18dc05e8167043e00dc18d891903e227d40aa81a90a2a1b3419181268067))) (q (q (ReplayFast.packedGroup 6 0x248c5c68167146a00544908cf70d26019c094805f00a2001443583af14a2342c27e801b019e245454f8a8f17fe0dac0d682c50b0e1b8c3b880170b5602d4584876d046e12ec4f88160802f003c48d812900a2017c0348085017a059c00b816a803703fc00389230f26084c1c38381123a021c48b4005800e03fc007891b002a2484094805100be019c491800100c201a4042806d017a059c0028d0b003605ac1468aa9122e254c48a804508a6253c066891d061e0cd44d080e903a90016007891b002a248400285ab122d001607f800d00722d3c34f82c5001e246c00a892100ce33dc4918001017209d451a808500da02f45c6816702d6245c58381db03d2245438085870dc6114c4a787710ace2c6c0028142803724842d58916802f001c033800f1236059c0678915008a114c3b685cd0999005600380ff001a003c48d8923000202e413a8a35185a00e40308c7d00d202145a780bd171a04c448b88ff183a315c4a98915062e247460b8a9f0dd2253c547836b01ea025405f82c50a1a33e41b984a9116e005400380ff124600e40988c57182e2d3c54f836b058a0dcc2548917017a245448e894f012a33e409a814f02fa21ac1d783ab1a1604745ff88f50b36161c4d48b0b003d00562f180f1082a2c1c3e081dd03d21cbc2c38771163e02dc021801505160044685811d00ba008c00e4011800e035420280168003001c07f8039169e003c48d8923017a2e340b380dd124233e40988011122a053c62b8061123a23fc48b8135129e00845478331017e1a7c3978b07092614d416283a7073607a42c381cb0ee2009400380ff001a003c48d8923017a059c06e8921002230b401c8131122a315c60b8b8d169e24740a48061122e2a3c34f82c511fe008458381e90b0e1dc458f86e3129e02fc249802b06621ba467c826f03ba1e4c54f80cf0a0210d422b856f16361a0401181af005221ac1d78d0b003619f433885130bb600042788924805303fc003800d001e246c49180bd02ce03744908011007204c448a8c57123a1ba46168c17171a2d3c0a48061122e2a3c34f82c511fe008458381e90b0e1dc458f833104de077454f894f00561e4c067850108ae2c6c3408023035e02fc24984350ade11640e3872f073606d418b817b0dc60e9c0228351026a053c67c86c109a203340db87a302da05bc0b88115002e342c00d867d0eae19c43ac8641069620f43ae8471023e0a72012c979082a2b8423c85e306060ebc6858029123a1efc33e8757048e1c9c4df80248053007c014810302222cac2f34029807200940468aaf0641008e5a786888043003407f8007004203fc0038167001e246c0a3809901a2097c49180bd01ba24840088131122a315c48e8149029e1efc33e80eb16221d6c394853505fa0a1c4c8813f039a0a2c0328916804331f40b3800f1236051c04c80d104be00e405e80dd1242066449180110262245462b891d02921ba403088ff182e30b467c8b4f171a253c547869f058a0dcc25488b700420a1c02284930a6a0d44633872919262c1c12581e90086161c3b8824113ca05d454a81e70046003c48d814f1246059c43583af1a162ce4479817f0062346c41f856f0e422f1c15586e70886113424384d88047178c36080f1082a13443e082df03ba056c54f80c5014a0852010c00701fe246c01c8923124204c40088c57182e2e345a78a8f0d3e0b141b984a900c223fc0a78cf902fa02f429e804f0a1a008401c8b4f12360044547869f058a2e3458381e9149203fc003800d19f230b401c8923124204c462b891d0dd2305c5a7869f058a0dcc25488b7016e010c58f853d027e018447f81c7029e06d44ab80f1082a1f0416f8a9f0e5e1e4c1cd831715ce05bc00a856f0516005c68580b51076139c11b81608043178c43583af0756342c08e8bff04fa161c3b8801f16162a7c2cd401f81fe001c0068c2d124604c462b8c17163e247437488b718fa071c0da81af003620fc167816518cd005e0fc810b069e0dc200ac007001a31f448e86e9182e248c0e38c2d007224840da8b4f017616540298bff16360654285809b035e00d45d3827b02b2015a008c0f91235003e003812f124614e448c8915001e03bc563892b0c16150c304854502d2247c00380bd025e06ac031816701ea03740a8892109260362007c0071246245429c852a801b03fc65340079246003c03e8007027a02f4521803d122d001e48a800718fa1efc48f800718fa2454007807d00aa032c008800d1242126400a89c7093e04645618a35123a113428d84210cfa246410b82e901da162200ac00718fa2454007807d00aa034c24c807702ce0fcc33e87568023003c003801102322b0c48e8c7d122a25f4006892104e601f402a826f002e032c28e80a9044e247c4b485e310d6020c33e806a8023001c63e89150f7e003c003827318fa245403e805504de005c069891f0932059c0a2849f02bd0036006826f04e6005c1b2400d801a001c63e800f00fa004411384790232268c0104011801a001c63e800f00fa004409e80bd0026290c48c89a3023211e417788ff06ae01d2008c91f00ee059c06e400d8602247448f8667015a001c63e807701921d2c007891500fa015448b8859001a085c07d80e30b1e02ac069400d86022474006891710b201dc183812500b6247c333800718fa) (ReplayFast.packedGroup 5 0x2449089230002007c58382c7058a2e343b881e90b0d000600080111a15000600f801d001a0064009891f000a245400786e900122e340118c17160e0b1c1628403095222dc00b8c7d19f202dc0218003152a319c12089e51922324c31b87770001002648b80130012247a00bc917122a247c009801d001a00844908009171a001468d8d1d06fe2124537800f06fa02940118c170dd231f467c800b032e06842548c67116e092c00b80430ee2006c585801f151e2a7c2cd401b923e0064006801d18ce001468d89211a3a0dfc4248a6f0046305c63e81e7190a04b43258056802f007c13e85868017004c48f80090292006c009800b002d008e00380ff1242248c01489190262315a007c00701fe248c490891d005224640988c56800b247c00980050012245a002c923122a247c009800f123205dc33e80b90c761d7c002400f9242003c6858011800e04c403088ff075e0c8c01180111015003e003801f0026007407f800d123e006448b81770cfa2484098800f18ce2e3405c8cf9160e0b1c1628403005604d448a814f0ebe2a7c01282b50f3e0a0c023804318ae079c0498a950006346c68e856f10922114032402b81fe001c48e89210262315a007c917001e2c1c0f4400f801e004c48f801b00e62452007cb1b171a2c1c54f8bfd151e003a00bc5370295003e016800f07160852005c0130c76115c00b894f00160a1a014c013123e006c48b80731229002e00988690a6e145c0058140804b0084003801f06d60b1415c85870ee226a45c680410a722b4c1d44023875e1054011401b8026006c29b89168037004c48b86350092014402f891508ae001428d85070276006c2c285810be22d02011c55f000d006e009891508ae18d4002851b145604ea009c007003e246c5c78013124614e400d4013800e00b407f801f003a0064006891b025e01f406d81ab171e247c6338061004a24644918013158e18640778ac3122e23fc48a8a9f12d2148c48e81e7012211e422587930dc60a0c067802301fe247c1818ac3123a246448a8457015a2164333807f09561c2c014402399f2008c434813313fe31f40b181748053216448c845710d204cc1f580670a9e07aa012c007123604bc4a689228047001c00c891b025e17d4294402182fa001a00fc02d169d0076616801880372a7c04e4019800e03fc491821f0032246c009812f00fa2b1c07b85328033245c00d8919123e21a449180370032245200dc923000e245c29c891b006e247a00bc07913a50016002891e802b001448f400f969e008c1fc8256800b000448b819f1229000600380ff001a00e400080b900c209d45a7800f1236)) (q (ReplayFast.packedGroup 2 0x245448b80270c6e012400a8bb70129000e48b8915123e00040018013000a01c40a94005800a24640144005802602f40028013123e00041968935122e245448e894f012900160028001123e04a40094005800e004c000891f15c20a3448b80490129000e00080ad123d000600089171232003c00589148003) (ReplayFast.packedGroup 0 0x9230002004c48f812901fe0004009891f0006247410983010066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000008000008000001000000004000000089000000020100060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000008000008000001000000004000000089000000020100060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000008000008000001000000004000000089000000020100060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 44, 53, 84, 87, 91, 122, 156, 183, 207, 231, 234] 0x48000008000008000001000000004000000089000000020100060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
