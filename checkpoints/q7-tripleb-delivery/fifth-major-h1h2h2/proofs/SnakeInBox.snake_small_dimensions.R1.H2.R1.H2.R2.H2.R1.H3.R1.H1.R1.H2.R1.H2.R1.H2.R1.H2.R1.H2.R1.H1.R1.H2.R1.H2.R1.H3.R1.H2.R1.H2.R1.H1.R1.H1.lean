import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d82a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023846c8a1)) (.fork (leaf 0x18628c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe24e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x160eba572))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb7d68236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xee5d53a8)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124818)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x108e0a264)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d432855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2844e895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdfdb836e)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc4581300)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfadee25c)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11a804)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615429843) (leaf 0x123816)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43685d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2744a815) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12589a)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10ae0e41a)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf85e925a)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x131832)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc9d8c240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd8daa248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x109e0c416)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba372)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da39471865)) (.fork (leaf 0x15a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd55a3246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x107607262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x12622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe65c5388)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x152874))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12681c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de39c718c7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf75e725a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239464869)) (.fork (leaf 0x10d197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x103e00260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120810)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0xb8d6a236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b826)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd7da8248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba15426845)) (.fork (leaf 0x1de2c45782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10960b414)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b9370)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f80e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394718c5)) (.fork (leaf 0x1962ac45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a824)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3945686d)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd45a1246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121892)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x20238460881)) (.fork (leaf 0x1171a1) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c8a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb024a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x72064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf95eb25a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd259d338)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xda19416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x105603262)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546685d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c124e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcad8e240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbbd702de)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e470881)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf15db256)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd9dac248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x151872))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c457831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfcdf225c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c48821) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeddd4254)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x132834)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe6dc638a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x102dfe260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b3364)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c63867)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc157b2f4)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d8aa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe37a)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc8589310)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x14620c11803)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xfe5f525e)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2744888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeedd63aa)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852))) (.fork (.fork (leaf 0xba15429845) (leaf 0x124898)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10960b264)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe05b924c)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfb5ef25c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123896)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106605262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121812)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x130830)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x2023c460881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c828)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdb5af24a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc5788f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1338b6)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2744d895) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf8dea25a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c336)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1318b2)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xca58d240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba56d236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023e478881)) (.fork (leaf 0x1c22844e891) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf0dda256)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd95ab248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12781e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xed5d3254)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10760740c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d4598a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe6dc6250)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xce595242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd3f8)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c71867)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de39c71867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf7de825a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x103e003fe)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf37c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x120890)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb956b236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12b8a6)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x109e0c264)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c457831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2744681d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba24c)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16626c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11f88e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd4da2246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x106e0640a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe65c5250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a473869)) (.fork (leaf 0x10e195) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcd593242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x101dfc260)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf3de0258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c63867)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12e82c)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd2d9e33a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x105e04262)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c1380)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x12581a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe25bd24e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc758730c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x104169) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d5254)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd65a5348)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c45782f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1328b4)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c728e3)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe75c7250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x102dfe3fa)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x4e01c)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fc268898f07b20eba269c9850842020c0e844d18c0a28742ff44cf930a26441fb802d03a1133607f810105d1132e49983fc89931d9c3b582ba881f262c3cb82430f350b56207865285a30b5416882ac898f25fc197807901b1130e2cd89850842263a25ac2d905ae0ab2258c33f06861d9440642bd857a0b0c17444999c5638ea212c42518cd125e2128c64892b10946314493884a3182248c42518bd0e261c48b7e891f0e245be448d87122dea244c38916f1121e1c48b76873b0e745b84485873a2dba241c39d16d912061ce8b6a88ff0e745b443a187422d4a23ec3a116a111ee1d08b4e88f30e845a6447787422d2a22ac00b1685114e1f78aea88a30fbc574444f87de2b9a226c3ef15c9112e1cf8ac887cb0f9455c444987ca2ada1f3c3e715550fd61f38aa8872b2a6c1fa83951519111e1fa8a88888b25f4261444392f212d2220c279075d10fe1ea83df131e10f62cc86028877181c2c685ce887315642ad899c886b263437088a710d910c637088a70e1110be17f84a70ee6126a216c0f5130110a663c86f318f5109662d800118b90fce5aa859516ad0fa65608ac3074712c44c143a1968e0c345a4439d96ca2d9c0a1c59d130a050c4c7439396aa273c5ab438b970216dc5c1438996e60cb45ba40c189e203044c340eb96662cc458289c9160d039e58d80e71639002e0058b2d16362c741c3800b07da0fbc59680eb15b62bac57e800b07de0e7c59680eb165e2c4c58a8b05160e2be4574842515b10e1e57789c715e103ae58e8b1b15a226f4569400b885203ac1f78aed07da2b7c1f48acf07ca2afc1c5838907260e741d08387001638e471b8a4e8017002c52e4387870e29aa1d0c3a114e90e761ce8a8287270e4c549438987122a8a1c5c3a3156103ae1f783ed073e0f941f38b0116062bbc5788aeb15b62b745688ad315962ae455580eb072a0e2c5458a8d150e29ec0908a7881d72a6c54a8a9701d60fca214c3ef07da0e7c58b8b19160a2c1c20d8afd15d62b74212cac9158226e4561441b960e2c1457789c315e10fd61fa8a7705fa29e21fac38b14f50fce294898087df2b841898ae287db0e7c1f48acc873f0fb41f7839f072a0e2c54e8a9f152e2a2c5468a8714f6045453c43ef87ce2ab21f6c3e515750fa61f483e707462aba1f4c3e515790f9e5528003154d0f9655982ff15690e8e1c4839f15410e261c9838915210e4e1ce839315010e761d0839d14e50e861d083a31c6e38d452643a38016296a1d0c38714d10e7e1c48395151d0e261c9838914fd0e4e1ce839314e10e761ce839f1c6a38cc525439f801629621cec38714cd0e561c4838b14f90e261c9838914dd0e4e1c983951c6638c452443958016295a1c9c38714c90e2e1c48a6d07160e4c7178e2d14890e4e0058a5287170e1c530438987120e2c7188e2f148d0e2e0058a548713298c1c3c97b14bd002e4bb8a50801300244fd800a86fb00244fc800a86f300244fb800a86d300244fa800a86b700244f9800a800f00244f1800a800b00144d68006865b00144d58006862700144d48006800700144d38006800300044d28002861b00044d1800285ff00044d0800285fb00044cf800285ef25f44bc899885d325ec4bb8996857725e44be8994855b25dc4bd89928557002c4ba80088553002c4b98008854f002c4b880088547002c4b780088543002c4b680088537002c4b580088523002c4b4800884fb2594005427392c6002a138c961001509be4ad800a84db2564005426b91c6002a134c8e10015099e421800a84cb210400542638e0e001a128c705000d0916381800684871bfc00342418dfa001a11fc6f9000d08f637b800684771bd400342378da6000a117c6d10005087e367800284131b3400141eb8d96000a0f0c6c500150766361800a83a716ac00341cb8b52001a0e4c5a7000d070e2d28006836b168c003419f8b42001a0c9c59f000d062e26c80068313135c003418789aa001a0c0c4d3000d05e6268800682ef133c0034173899a001a0b8c4cb000d058e264800682ab131c0034153892a000a0a8c48d0005053e2448006829b121c003414b890a001a0a4c483000d051e2408006828b11fc003413788fa001a099c47b000d04be23c8006825b11dc003412b88a6000a090c451000504562278002821b001c22680048217001c225800481df001c224800481db001c223800481a3001c2228004819f001c22180048193000c21f8000813b000c21e80008137000c21d80008133000c21c8000812f10d4004409588620022049c42f001102461f48008811f0f9c004408d84e60012045c271000902261368004810f09ac002407f84d2001203bc267000901ce122800080e3090c000406f847e0002036c23d000101ae11d800080cf0554002406582a60012031c151000901860a7800480bf0534002405982960012028c1490009013e0908000807f0274002403d8132001201dc097000900e60488004806b023c002403380e60002018c071000100be0378000805b01b4000402b80d60002014c0350001009e0198000804b00c40004023805e0002010c02b0001007e0028025000d00760028023000d006e0028021000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e342238a8513662a1a41cc44f16361f644bf8b07161620bc1f34387960a2c2c1c383e6905f2bbc0548af0904f089c10546b19a3e1ac46904825930e1a24511868c90370a1c14682ac817302f405c82ac902b201c519880c8fe32ecc3078bb48fdb002421b40f781ee260221ec60708791f8626881930c160bda3eac7d50fb626723c6c78d1531113e2278b24881b10346ff47dd881a37f23ecc44f164d0fa61f48ac48eef1ddc56a42c5999a0b1466747c39a3e1f0c69047ad810620dc4c047a9851e0a2440447a5800a0ba23d1cc41045630fa3cfcc1517e62fea3cbc97f01b226fc06b47958d6e1a1a3b7c6990d110f7e1ef89888edb05041ba4745817e082a35dc3ad13da0e92293c4f1101914263df87bb133912ce3b684578a16264222ac4af096625fc07089b101b911464c6825508160d72225c3dd02b60ec220dc4610e8d08ae35d8987045626121f7c987042218e2100c20107db06ec0dc82ac874305140a68744873f0c2c3e1898a856b0ad44c4439d931a0eec1ae437186e2263a1c9c2fd08ad0e262c5865281cf1dcc3b782ba81cb33341678cce818f202c51b880680170e4c3ca8389073a0f945b183a108a2112c005839f07da0fbc5a18b31168a2bbc20d80e515e22bbc5998b3115822b0c063850912fd03965648add01ce2bc45778b3316622b4456980e50a4e2602073caeb15b22ba457f8b1301ce2ca2225c44b15f211540758b0e88a31154075845116262cac0058b448f2b0e2c5c64393973e2e743ca8393171d1e561f28b5f090a123c23ec38b17150f9623e8795089e2cac1f2845116291e565a0844f164a2c6c58e8b3f1666272c598444f87ca2c44587841b07cf0e5457a43e5872a112c57d4395889e1e543cb83e507ce1e341ca479787d22b1a3cac77715ad1e363c68981152e11d454a478d952a017454b478b989a001c6274789990e00146444787992a0a3c64b47859ab620e46ac47838f0626346e788d51ba11e0e6e783bf1ba110364c88dfb081a37e23bece1b06fa3872229ce2300123892228c44b15fe114c3bb83ed15b5112e228877d07d2112a3bec77715b10fa6560898315860fa42a7897e8853262463d8c79085209844c741d183a226123bcc5930ca51dde568808515a51dc65988b330ed315b42b382f68eaf117428d47558e1a208422f87468ea30c4c174473f904211a438587468e6f118c2e847338b321802396c829104a2672395c24f05f11c8632c8982872336bc1c88db089bf137c22e84568287050c04281d08a47148c15d47158bfe064c0a782f68e0f1e544c546518ca2260a0c9c5fb032617fa335cc05180e19ac4c1444187aa1102206c40d0e022632382c98109fa1adc29e470393120af417480530add1c0649889828dff26042a086d70dfb152c17b46fb876a0f044cd46f9878a05741d345218a4225fa37bc13f03a11bd61bf838105d11bce05580af05591bc61db83c313351bae3aa875f05ed0a3e14789888dd3262c3cd8a2f0f391b5e4c0854102c614f2369c79713151b46434898c8af31ee42bc87ae8d9f36bc4558db08d9b1f643ee82f68d97203c50a881084cb0784132899c8afb04a42be46c9875a27bc1d346c5931a0e0409483628407261c11681590405017602e898883d330140f48c068d87129428d46238c4a188c4ce46bf8e160aea104c2090e16202235ec60314061802358c7d30f9a0bda159c2b313111aa65dc8bce8d4f1bbc351c7b914161eca07cc0f913011a564c385b30d211a162c389828cff0f541d2466f8f3e262a327c8df07491906104870b101d08be1eb83a48413082411787468c7308044c34397872e266a31bc3d5074910fe1ee843e8c6b378c1b48de48c672774100457982e615e2318cdaf1b6222e445d82f681f703ec4c0462d85ee1b7c3cf44c1906e145a07ac981137603d2042c08509822602313ccf11a0d187e6b3835b1ad117a670285e88bfb260411680f48bef27c41fe45ef93120f7415945a78b4e383a2f4c5a71c19179e45288a31339175e44d898e8a8b150c501854484af095c374898c836b172c0da85c88b8b163c17b45c38c5216022bdc1810af517062d986b30c12180a2d6c6090c1a26721bdc36906f516ae6d783831b610dee1d9837b079a0faa2d4c7cf1339169e70483791c15167e2cf897e8b4b13a428d45a3930e06bc0ff41c391b20e9a0c3c18703860bda2d0c5fb143e17f22cfc51b141a14622cec6f3131d16262bf85870b1a0aec17b870b0dae1d1a2bfc5c9143e171a2bec36113d20d8a2bdc24305ed15e613182f683bf30140ef8c068ab325fc34f85588aef080c4c3440f881e262a0ffc1ff130d15c635b868a8adf262415b89eb05650ade15b898888570de42154085810a26121fdc3fb1321156e36c87468ab325fc41084ef0a3509ee13d82750559153e03e84b3131515364c6835d06ca018c1bf82e884d309a430685ce8a7f119c30585d08a6b1ebc11f87b48a6705041b745318c3e188c26b45238b3617ea28fc6ef0f5d145e3db8a310f6914560db89848a231a94356899c8a1f261c0dc816d03fd08de11b82bb109626444c6840b07f1143628f897e8a1710841fb4507906620d44ce44238846261226bc7bd09ad13c640d88151339137616d82dd055913664c789390dda22cc44b440f881e1e6c26bc7c105ed1356291897e87b3) (ReplayFast.packedGroup 6 0xe8c4bf4233874e275c1d74221844208cc4cd4701836e06cc15641998276219a0cbc19703320ba220ac701082a2632416c4f5105d0cce199882d1315225e4c588190da5223e4c385b30d321a3a441c3bb088120fe1dd8279075520a667d8d148f4733ec687478d99a633a23c5c42919791e266538cbc8f0f329c66147838f161e1a3becc0b183d1dde6058c248edf2f8c5fb473797c62ff223fc47f179d09ee13d8baa8d5b2e4c5d5449184f62e92240cb931749112622487a319a911262148789197d10a62148449090212446384429885232a2224c6350892223c61b4635890e220c6104487890e20fc6064487890e1e345fc4487890e1e0c5f2448788fe1df45e8447f8716121c5dd438b84f611fc5d3427b88ee0e2c5ca403782ce261c0b5876e801b003c00682fd00ae09ec01b45c38b7a212c186859b0b16170a1bec6ad06fa20a446b892d12bd12de4ab84b6872b0e5444b43f5872a2c841fa8777167111de1ca84770e6e2c8a206c6350819224e31a88928f0b1e1444948f39b5a36fa478cdab1b7d23be6d68dbc91db36ac6de48eb9b02365a474cd811b29239e6a2849491cb347469948e39a3634ca470cd1d1a61237e68d8d30918733c468448c199e6341a45eccc919bd22ce6648ce0915f332c67048ad891a32ca212cc2b0849227e6168424913b300c60b489b97b22fba005c00b178d22660058bc4912f2c8423b4395912e0e5457b489795e62c32229ce1308a5123e7088452890b384c70b447d9c22385a1c3c387175d111e1c38bac80170e1c0058bb087cb111c5cb4387912e11f42478485070e0f945b04897888e2e6a44ac4471731114e70a84528b4f381c2d3440d9bee1032449cdf508191f766f987dc912337c43ee46359b9a18d23c2cdcb0c691cce6e38732892f370c24b44959aae1252249cd550925187e6a9861f0f0a358230fc61f1add1e8e65d878988523292246cc770919122663a8488890731cc241478798de1202214c4910f0e1e24636842918f91e263c48c8a8f0f1e1c64c4425987a109223ccc3b08f1113661c844c8f1730d42244491911e12443c58c330f46310a3c5c78b18a1223e60e8883981220fe5fa878d97c21e0e5e6877d976e121e5d1847f87162e4223bcb3707e90e2e3bb838b090e11fc5ac8b3508ed0e2e1c58b848eef2c7c39bcaf316110fa654383e889332a141f444538932114c3be8e2088a7114c714449989321cdc3be8e1e8e6f114c71346358c6a37843c18dd68c6b18d46f547338e66377c3c18dd48e6718d46f44497892e37743c18dd2892f18d46f34495892a1e146b244958c3e35ca249c4930f0a358a249c61f1ae11236246849308523212249c789192512363c38ca0891312242468429190512363c48c9089131e1c64f4483890612242148c8089131e2464744838f0e3272240c481090610a463f44838f123232240c7871935109621284810f46312a240c78b18b111e624b84790f46312223cc78b18ad113624a844d0f46311a226c78b18a9112624984490f463112224c78b18a5111e223848d070e2d74241444787162e221fac3f50912120423c8b5a87eb0e2c5c343e9889a1ddc1f4844907ea111c3c644a19bb20f7c6ed4343907e26041a1898882470c340b2813b02450fbe4c3815f07dd126e17f84a109351b0e30387328afb0c3409381228a2b182c39b407585fe0284041807489bf0bf426f450b931a0e042be443192fe139c36143eb9322251428a83f687a3001421843858a162642163c3d106d20e1416383ea885f140c315842e886f0f6c004833d086d14764bf851d140e135232dc8091426204232cc9830cb6282432c4361931a0224045836081eb03d407c409f8626027a1fec3fd132122061fb899087ff0ffc4c8436f86de263a32bc6571305195632a89828d8f001c36342f985f2262a36ac0010da921fe1b488e490d721ac4c6487d912e263a43cc89f131d21c644c898e86f30de44a34709800a1c22437c895131d21b644e898e88670df421940dd81ba25fa28dc51b12fd146628c897e90d314744bf468d8d1a261a344c689130d136e18984da8f3b1e744c547998f32262a222c0850889091e00082468f371e6c4c5448b8006122a422c35b10890d761ae898c90cf0c3409142fb85f6262a180c30113150d161ad83448b5f0cb42d7486585fe01d206bc0d712fd0386070897e81b303644bf40db81b625fa06fc0df12fd218e17e803686cb0d944c6485386c226321afc35f13190d8e1b1898c86ef0ddc4c7437586ea263a1b9c373131d01a600180688b030c342c041d583aa261211cc0070471075e0eb898485630ac44c4485190da2632427c86f13192136438898c908f0df44af42b985722622157c2af1311210e00489668d1f1a3c4c348418ca6260a41dc867131903ce079898081e303c44c0483987f22642102c205130d081e10389868a87150c4c0482f85fe126a2a3c547130114f629e89808d231a444c345418a822602345c68b130d1a1e34389868fb3002421b447b835e26121f3c60d119617321c3c47b070e2cec59e8b33166203ac3ec8387167603ac5988b33167a15444c08b1d16422c2c1f38aef01822bc23ecc97f020e260458d8b2116160f9c227caef0a022bc21c3c7d9089e2c7458d8387089e2c6c41c87d9105e0f9c5868af3089a1ddc1f4844907ea))) (q (ReplayFast.packedGroup 6 0xfe2130c26113111e66075847714922c6a2b8c4fd0ae119564c58a070f3112864b984a10ca925ce4c684a11b5223cc52f89728923138434843f387e62e844f28b0709221fc435448e78942270a44ac4a112e520c641888e6892f128424b461f9062187a3c1c3f3112910a64d9878287d30fcc4d983e90852330a241c9b30905121e1f983e9090e3092244c9b3091122b64d988ac888f0fcc22343e587e60f9213dc3e907e609ea1c3c3f3070d1e2e1f483f313661e2a224c3e907e626cc2248ce894e70fa41f984908c6b0fcc1f4863494e30fa41f98487183d11fe1f983e908fd0e2e1f983e9071511de1f983e908ed03ae1f983e901d5226e005889a8f0b12843c2440d89421032449c4a111251cce250873291d735d447548e99aea23a2249c831092512564188d47092929be6ba8d7c8dcf35d46bf44e789ce13ac15d42578dce095c4c547958f2a261a0ebc14103ad29a60b6816f055926be3cf8bdd17cd1bfe4c080ed08e21bfa334c51508c6182c53446658cd2199417b40dd81be26bc06e4a2b8f3228ac3cd4a6d9302029c07b4a6b8ba229a650c85ca94cf0f740b483a4944f2074513454f8a9e260a532cb330aa22cc2531c98702ce08941034a618f82058c3da4a5f9b7236ec3678d9b1b45297622e8a5b8d56172252ccdaf118e36c252bc987044e0294102446d87d20fcc1c587f10d5111664118329101d0e4e2368459072529561e2815b0755294e65c898919b63374528c2c5137b33046518caa937335d44188d85131a32e44c48cad198233746778d031a2e34b46a084931afe364444c8d8d1afa187c69e8d291a2633fc676894f99ae33641628ca30f1122662508da9085623cc44987330933169c44885e914a10e3e455838f131d002e1f9889909322e840cd894f00151266223800a8337066c5c743f387e6260a1f4c3e908d612624d9c9b3137a262a418cd4b1a9226e4418897e94a33864229494f87ca0e1a116c94f131505664c380a5045a0562527c15f07aa0ec227dc4fb08e62412526c3d506dd231e46388c505ed080e4c380a50405245648a898c949713ec239839294932ccc0838b30948f2634370874f04a220ea522c3270639290e05a80b31011290627b84fb057526ae4d5898a939f20644e74a3d80ae010251dc245047a1ee2020c04110c528be4118327101d28a62c385c8940b150c097853c92a325fc2a5846512a22814434495192a225fa513c4af0da5281e503866e8b3f25fc35584690b3d234e4698a16943f23442c9857e942f0efc4c64a13849e05324fdc74904821d1a4b2c9830d5625920a6c25d048d05260a681490a31155620184008aa715542a9899c93f3057c4fbc3bd074d26a64d4874e85930b2417449f58c0e163421d8a010ba127ce1d9899a932b261c112899493db181c17b49eb861a0aea32acda911e625cc215cdb91b7616ac6cc8da28823368c6da43f5882210aa1cac9830caa285c32b40eb872a03ac1fa49e98b26260a4f2c49908d60fa24f1ccab198127866d788c71b61066e5d9819b1769277626b86a30a2e1bb425e82f686e3263c1b889eb06e9275e6c68da293a72ecc30d8bb48d9b347c3668d2082e705cc0aa879a830319bc0c086d2939f1b9c4aa49cb835606b4156496d8102027a46cc46711b225b24e4c587057505664c3821102b215da4e3cbb30c2a2ed24e1c98f1b3616ac4768da71b7225ca4decc6904ae31aa4dccd490666352a4d9cc690dce31aa4d8c7b902e61eba4d6cc050cca301a2c1c215041e266a2c0c5830b0126ae36f874f048a19ba4d4ca010e99269e2c888a91075046e2a784af01b104665998b310232046c17449a58b020aea4d1c981045a03c24d0cd171a59267e6968d408e2b03b406781370e2926661448922932f261c116899582ce07fa4c9c3d5075d097e12f824692fb089c2d141478b92051c2e7497b942e172a4bccd9112ef369c6dc4975873e0ba24b9c7850e66169c448847d0bd2123a101c9870422080a4b8c5b10b6a0aea4b7cbe717f525b63a48a2b0e9525ae253882e92d30f5c4984967895a1e824b2c58d1081258e00082ba92c325fc2328749123a0534502852092bf128c41741c98da20724426495d930e07fc4e9820492b7119c3a4814f0b95116e22d839292b3151c505854092af1b944aac74702921d3a316c98b081e135c256862c92a311942a58520929f135c17b86df0f39252e0af8949877a1b224a3c9810a9212f42a14941877a112a49fc98b0dca24bc369493d88d223443a3493b897e20ba49bc3cf076124d64bf882b08d224ce4bf84af0d56146a498c1670749248e0b383dd074924864c3820f043a0812488c69f1221105649984151315247e4c584ad120124760a6814910d105e642081790e41179e4c688f50bcd246e34c8694815b02b405882ac92331a644838692922f0aec4858392922b1644463883a92271a64488c5b30d25047608f811d1335243e49789828d1b1a1c510868c921b117c1c9490b8b7e16f415d490982ba0ab2483c5bb0b720aea482c461072504f609e88669207262c253892f1203262c372889691ff25fc25585490a19179e4c6884d109e1b842c882f68887205c40f85e680fb262c03e844291fb212442582ba91f71b6c36a48f982ce1a642db869084670eec11948f78356048a47ac8a711520bda03ec07d0747) (q (ReplayFast.packedGroup 6 0x227a590c8eb08491e2e475878a889323ac2244b1f931a102c1b24b1989c6208440948f39b32263c30f8da7094223cc6c688951b0a1b3c6dc4b17881210ca58ac3bd07552c4e469846913f52c464bf882b08d2146a587c28912f30f741d248c19956331c58688af19de230468188df1a2e20c469688ed156e25e444a4b0d998e294a585c4e10d361a4a1c6c38d071e0ba2584c47315b921f6211842110f9199633289829383261c53189c113292c0e4d68982960330445ee876e95ff360c6c64afd91a60eec41d41d3828e074c2e74afb931e21bc51f887c95f31f040aa87b495ef20dc57643839b5e36c445d838295eb333466780e505912bce4c989d50cfd2bb652082bb0e1a203a575c5d1140328042e745958b2a260a574c0ed021608b2350c6970d422672455c8ab13152b9e304860d0a0d01664c2822703aa01640e84ae5931e29341ea805f06ed2b8e4c6839d0776018e03183648a7b12fc29e4ae19316103c2558a56915722ac207465593161ef432a4adf878a057c3644a4d949a263a4dac6070b99126e0408aac857312ec24d42b593120ae44da82b493fb0dfc26648ff999a1bac66743e3931e0f8c299452192fe14844fe88fe8ad3158c2b48630819b260419f805710c6033421648eb98621abc617438791d60e1c4ed8ba8870f0e1c5e049db97662ed44ed8ba0870736bc1c18db095bb13ac4864adb931a164c3728ad9907628fc368455d82960bda2abc5570aba0bda56bc3df07492b561ef83d510d918be18e832b0642266a1fbc62f130a264421082d307ed14ce4c784210a652b4e386845a947b058451e44f98c5e260a27ac4f509f20aea568c4a5105d2b3e3d78a350f612b361f688669597340c6dc8d171b4e2b266968633956e211a2bbc9870c6615da4bec97d130d1f1e3e18d288b531f1c2d444758c0e163c2e7405d88ea01744c046558dc6195252bc4d705ee1bb43dc4a298db624f2290c97f0956152429049c5930e18e44e28206913b22745f98bfe82ef21a40bb851a936706bc52b48e9925e260a3aec9811636113c07546e7999a1d74667404180820bf443182bb08d628a21dfc3bf1319125624a86e689071254474444d889a120a223c447178123ae1c38bc28dcf1b9c475461f8dce364a246c61f1a4a34fa244c4891366123465a4ac7891232c2537c489195d187e30f8a6e8927350c2494ab581862ad2272c0a909ca2602213c42713091406054850113011abe357898289ff02a427f898086eb00741ba49e992fe040453f80de93870f144e14491930e1adc24844fb8b6a13ea10bc211042e27a42e746ff81a21bfa51ec0a314792b16108821713d2172248dc91b130d20b631584a7105908ce14082328edb263c210876c95870a1c0a644df88e6137a49bc77f126d0e0e1cd838295272a4c4c34a2b9456262a346c68d130d2b0631584b9093e20b233ec1b10b6e19f40ff46ad8f061ab2406c81d09c6203255fc981010203da55ec4690afe234c36440b7816e219255dc6e5125e1e82279c587108102d640786cb0aee13cc05a897e95730eec1d34ab79a82124a55ac0c50559165e02b80f88b03165c2c043bf86be0d942ca83bf0b91030619f831c817702dc05d82ac815302a4060897e95671b9449e4831906223a2558c6cf131d2abe1658aa113350c4618887c313152ab64c080f7136a03ea555c04f05592aa669488bf94de34f430f4551917e36c2084c1090aa226022fec98100b617f2553c97f0a1a27f429049ed8c1627b20e9c1d305ed0c4668f83111a412a9600e801b16662cc408c810912fe29944c0499f9a2e267c2494aa38b5618c44c74aa1999a0b3466742cb999e33341658988859b0b344c44a9f8f02201a54ec713199d1afe38686be8acf041c2b3897e882b10544c14371931e0e0409c83708f331e642798af101d62c7458d8a65014a2c1423b479992fe2c1c0548af10f31037606e897e95372fec6074a5b88d2296a54cc97f160e1e624bcc6e712f129de2798a76941f20445078806944f289c4c5496d83d2077c4cd4375899a25b21b7c36f010e0dd254bc77b0efe0aea54ac2d704eb093413a814c93e70ee44f94a93840e27040ff4a91906e20522a2c54513012a3e4bf86ab0ae325fc410846910d1137e2da84de872f15c44c343919b5e36c41c883968b3b30143328c0684c309842ce4a7f8142028c156438387060e644c782e9117229fa466cd2d1b7235046d38493108f1b9c6c8469d8d3a23344234a8d86760d12455c4ab05ed0e361c688ab131d2a2e2828503057526fe07889bf01e504f60b2813c9433261c2828a1895131a644204a1d8dba0aea4dbc27913110bee4c58301136e0bea50cc09d013228644c345ef80b617ba435c86b131921e64c78879143a21c2543c05301e92a162c682f68a9f1a6c257851a8747153c1d14a8380060ba2540c35b1335286634c89070d1121ae4358a19109929fe00182f6833f067c3004a7d8dde1b5253dc05b130129e62778a779042202247dc70b11f529d62d9857094bf141428186be940f16cc2e7455992fe11a42ac4035885a00d407840a9815214044c042458e9e255412282f6926f13dc49d41b1836226120d4c3b3126d06965d98bb5034a06a417446fd8a921bf24f2c103020a266a046c08d05d1270e1dd898d0b2623542e449738d6e244a1fcc9910816) (ReplayFast.packedGroup 6 0x25da354c6a90e6d2e7e0778b9e860324bc1804bf9930e089c0d7895c97ef2f745384bcb99fe345c6898bca97eb11cc2fd4bf197e2261a5e5cd2d1a522adc5e54bf1835e2bc25f0c4bf0a892dc637686e30e112cbe66c8b708ebb08ac34741a5857a0a620acc75d089e056458240058d52001459781a4821f2ccc0878b3097ab2ccc5988bd5023127364c68365139a0d7a1e4c41508161b4a089c3c9080e0cac10d8432822304440894a0b865a2bd23a8cbe10851078e6d78db10c620e6c1cc87508333301460381e31415055e0ab81988efb0b2c214896d0ef926fe11889be97bf2fcc6078b0117be16720f3cc05180e16740f381e30f492fbe6028c0703ce078c15e4be5956e211c44c4be38c3e369a106c20d04152f865e4877c97bf274c3544145828a146a101c75d089e080c582411f9666047c5984bdb9a5a33fc55b8d13092a2aa42504bd9984e2c8a5decbbd16d92f5e66b8b7097ab0cb42ab4439887223d25e9c4810d51230667a88c097632ec46d848e7956e34a44734bd18eee23025e7c8e51a5a20c455b8bb6979b1aa45f44bcb892a239e45f88e697931aa43b747dd999a333c3738759133917a63ee85e8978f32b46604bc5917e32ac6948cc11787344c5e0ccd716e233fa453c8a716e112664238def09312eee611844c97731aa45f48bfa8933369c6dc87330931044e089899a8c6b18d42144bb791da211c4bbc97711292ec61cc839b05d10e366d7838d1b612ebe303858f0b9906660d981988087163434c81b50b9e11840e58b390cb10036021800c975b2e943d14ad388de2b4a496c92d125226725d5c2bb105b12fc41647958d6e1e54512868a8f171e2c224878d174f0b146514ba58f121e325d1c6d914f92e7e06784d7097a13025cec7c114552e6e4df8980973326441698b3a8ef3260c49787788caf301432b8c0690871ae44214b9780ba218a5cac227017e07fa5c9c43d05ee11c43f04b9189ae145a5c6c6ed0d451986330899c9717261c59c8aca971324e44ce461b882a186a5c3c0bf12f90bc630584630b950b9617282f113bd2e160d881af0d112e0e46f8830970313bc271897d1301253e5d0894e828b05142864389895e24bc1c4494f94e6253a5bfc4d709561ba25b4c4af16d1282e32b82e8929f1fc435448a7997226246568cc1129d20f641e88428dff263437188a68c37195445546158c2a186c17b419f8396067a2a3c6fd0dfe11c45058546902720dc4094b7d980a303a5bdc6dd1671081e10389868aab10642aa4207841a08741034b79825e14625bbc8b1116e26725bac4ed08be146a448c8910bd12dce40e876515fd2d764c8840308320ff25adc403080e266a5a9c415125e0d7257fc4e311e720dc407480d8eca20dc40648c196b62d7446048e796ba23ca250cb5d0c3e12844738afe884b2d6c5ae842493732d74250489996ba22621f9cb5d16b626e2054c0a916a60fca236cb53015211b2475cb5d11cd22565ae88948f1b2d6c3c643e996a602a447583e8890f02a45a9848691872d6c461462796b6189a13dc0a904f51e2e0548b530f1529ce0548a728c6b02a45a9863494e302a45a98a7088ff02a45a9847e81d702a407546a996a61aa244dcb531135002e5a9800b17b22fc22d3cb5d0b4d17a65ae85e896e32d6c6764b6f96a62f525b6cb5317a52dae5ad8cee96d320ac49f4b6786ca0d9c1ff49df93220ffc4ef883896cb138437e85248baf263c2cc88a90bad2d8e0d881af104903ce04080f2824f049c43341318262219a224cb5316b602a465c844889332d744498498871b0e3418988c696c32ce448d4919800e266a29dc53b12311dde3bb844c96bf1b9459a4b5d96ba263c70089451c052d7670084271c052d6e671878119c92d66600879e830f061c5ab45ef8bde26225abc50d13fe135232bc1e71309061e42081870cad0666093819896ab262c3b2881d0f352d4e5e481b1179526be5f98bff135d2d464c8840b05a620e25a7c99105a60fe223ccda31a5211e25a6c6b713011fde3fb87e30cdd2d2e4238da6969313c433748a7931a229c4264b41865e2d021cec98d04aa0e72484c16112112d1e40e87a0968b1df42144b43931a095420583649683011c14c425194d20e9a11ec23d04a221e259fcc0503c6301a597c1e717ba301c5f38a9a95e3261c11380bf12b91ece113815f04220294105423f847e098c43c4561931e1bb443c82630d45157e5998b310ac2157c4ce438b8152260458e8a4907151ec63d98a390f612bbe2778b2e95330aec54b86d488ef0a3c4918988889f02a423b8a9881532bbc578844f0152260227ccbe917f62c020d8c1b109f2261a59eca6f19891c1e4c5882b095e1c1a59dc40b07f2277c1ff44c58f020fe225bc4b709892ce6314862b057511de23b80eb14ca2c7259bc45f0e1a20843a64b35931620643374b2f8d3e1a2a27dc70d09f52cb61dd83ae9657057c1e283a89463279408e85408e2f1c5c38d851a8baf175c518886c965305940b484dc964f05840ae84dc964b13b44864acb930e1a6c412457d889a303c6114479917e3632180c81d08f10be6093835c807b0be401e830088f312bc3d0413f827e15f2226c8eb08991096475889d1802109460988ad184e22f423c862714de237c662883119b623b46778acb112910a64758428964723ac23c489f91d6)))) (q (q (ReplayFast.packedGroup 6 0x26344688ada8c471eec26b84670c452d96041872c88371c3420d49cf836a2d92036c75d01e101ae2d9806b051209e440c828f0eca1b2c41b898100b60d0c1ee89cf130626b40368699130a08c45cd87ad10361cb40ab81b30276048c0ca8c898b2a183c57549cf9032260c12b898d125e164c4688adb1076273c4c2876d118e321e3b2896698bb059c62e88f8990b277c4c24c838686145a523ca7d04c20f8a247c6590b9e051c24749e782b62c52208c83709fa20521abc983131a24bc4688adb0b2620ec3b2881912ce1a642e481d308c2291c633806f8e162ce2035c3dd00d601bc4f383ae86a7263c6cd85ab082101be1ee8c0107ba2eac40c87651306095c1ab858d0b0e0d4c03782e7183e2dac17f87c10f3d0d4e03583dd075e0d4c4ef8984980316dc1d249ad92fe12bc2ac479f8d7e09121abcbdd113601ac4a08b8f07ca0e1c5f5889d1946248c60c85a707ba0ebc1ab8d85069236bc1a983a502ca299c6e08bab10321d943e189830d32095c0a38a5b160e113c6358be718021e7c5ec8a6f190601bc1738b29183e2c0469a8033135a26145f98bfb181e37bc1fe8bbb021210846cc4c8380d60f741d78353130a277a279c62909e532062db8b0e9757234c1d74b018c5a135c58044c989922eaa633c147130624bc0bc88c70eda2612035c25707ba260c2d9869919021d9440c898d04ae0f7404489830b2624bc41d86d1147e263c0358c67183e06dc4c24c6795e6319c0a3862d05e932064c1898d125e02242c9883b0da228fc1f18984942306c44cc8a108e5b05a43964c7f91a60eaa310c6210a1131f630785ce868b04141a2451d9b821cca0a5c4630a3a052c53546238c46172a2a8c5511b5d31ee4c080a7159e02140788231130931e60da845d11f924f635f893c98ef12fc3d74a37946e1dcc07386bf083531d628f82ba8873228c452843881b31abc34f80d885eb0bd4173883898e72614210814103a131c62c7883a83af261421081d698df1a6459c868898db206435f880e95372f9c54d8bba88970f142254c6b8d5a1fc45de449b930203fc24d408991aa0eba03bc07701120ac2634c5b70749307e1ee8a670e5a0e92460c8c11b5d02e64c0816902ca0ab405c8c1e98cf2634077810d0b1e074c41d472d82ca0ab2312c6250c46052c0a785090e5913ae4c1897f09d60e242644abf930203fc55f4a118d1228443474c658d3630d62778688946b303c59144eb92fe13ac61a438b92fe2c1c1c54707946a1c1a631ccdb118531863ee8007155d1d1e372874698bf252c4c44c5d942a1a3a5becaf5062623fa475cb7d1a5912166c2898d11c23464242428589ae186428440cd850a0332242c83111d5114e24284529593105431648eb959223aa62dc2bb0db2259a62cc1b1110104fe0d9813e98af10544ef4c55810a03ea629c12d0e9931464978b9c989f2fcc22644f58d6e16f448584f50a792e762568b9c989b0604122866e890f03442434c4b9a52124a624c0a701812fd635b8bf4988f206441688370d7e1b2a622cac71989282e50588fe80eb06dc03a421b84362c5a4b3c7c112cd269648589a4975b328c5d6848c91f723f447d82ba988702e4060486d91ea23f44364c4191a60f143aa4c3f82c2057425a4bfd90622ff261ec2bb11fa162c3684c3b836e0e1261cc5050a062a2c47e86dd14f921de55b849510ed123e0e584d688fb11f42474b7d9862345a002c00516f9155e59985571661184e3088613133930de6518ba4986b25fc415845f0a9d0e264c186290d360e22619c0eb090130c666d8b6e985f342c3d14c2d89ba115a5edccc519b6230c46f8bda9857135c3374c29966604745984bdb99822dbc5eb8d1717b5309e6518bde984b26f45eb4c0980a601a25fbcd191a591cb6396884497bf1e1c5978cb90f112dae40c8b35160328243ce423980ba10b20d1c1a30471134e4c2823109a500165f9898517be001458048ab81de033c4554acd976618545da45ff8b2216ba084c4b502110a2e23885fe819b0b6c0a640b181620a2c066489f802a2b32244c89f09112c865908488915b227c45645a7964222b2242c5a7090911f62d3847c91872dac4614bbf96d634125b7cb6b1a05111e2238b6e870f0e1c5b74b2398522c8a5b6cbbf16d9061e0c3897e87b3234c1ec43bf939a0efa5c0cc0913211e563ca898696eb2dd44bf4b698a022e023d9c1af0f652cee59d899095d304345744a7b93120d0c41b8a7b05652c262df8b0896270eec58949b39366261a1bac01b06e90036051800c96af2da44c54b2596ae25fa473c70d164916062d8858088532fdc214487799fe3464696882911cd15e66d78db110ee22ec2bc4c23930227945364a8793020404543454188e2150222dc46f08b51da64bf851915d21da25e8c76f17a12dde5bb8db0984325fc415854f08be2ce212cc259048d307e04180f0983b2ec46dc4a7194e210a24dfc085137d2ec65d88dae918322c46d841099a162302079c981021203ca60bc4491a01210e4a1884292d712ec4b54c15981e1dda606cbf309f1302e6858d1296e3135c47a8b7105ed151e08a85fa890f26040768546889b121c226454f8a9e25fa604c40b096a277a15bc087056d300e00084e909da0aea26dc4bd09b519866028c070cd619825fecab712ef36644c7898d1b061b3c5db473791da) (q (ReplayFast.packedGroup 6 0x31fc40c86990eca0194266832d00be18b4233860b0b960ef4094885280a3017c1af806100a20652004c0090fb22eac21184c90f61076640c89830d32112c19e8981007200cc1ee83430eca12c440885030e161afc49189e7120e161c34785fd0072112c1a1833d13021d94491803313061a6440c84b10a06204438589070d1e08ac1a0833b00b60f743ae803908960d0c19e89810eca248c01989830d322064258850310221c2c483868f0d7e161c32c81d907ba279c1be806b010a14cc465898501061cb40a6825f131e1ebc3db89430a111d7607d807f0206100c4f983ae8bfb31fc2ef85ce8a671d9424787b70a2e2614130853280c7018c1ae407f93be2612032c07f0bdd017e032805f0329112e1ee83a5067a260401980391902029c19f89830d3225041ee8b29006e189452287fd10061fa45d5895b109e112a036c9a300d9112e3168c5713090d5e4c080f50aaa107c4f2433d89fa00cc1ee8983006e0e92159c98100b617f43ae842c83af0cf420f87ec83430acc03fc07f055d06162d983dd074a00e44c183dd0066059c01b8a190a06061447e83af069a1db44c2418587ba00e404489830b261a644a08147125e1b94439817911ea319a090c69f1869019e4f2833b01e900b607882af005a01c43964039932216cc4c688d107ba260c44a88d9030a18a4315898506ae260411881b100b626342c986990066112c2e485cf007223f409089230bbe1a2a01cc98507ba263c3b6853303ae10840a08c7300ce096c12e84cf00721cb417481a103290d5e4c6892f0b261b9456d88190d7e20ec51b876d12ae259c4634185931a260c49785930d320f740bc818506ae0f7452a4357828e213c17b86e3107628fc633418593061a644c6892f112a260402d803307ba1b9456d898f12461a3c1ab822b02b60eac0c281950282261246cc98d11a226344c1892f0b261b943684895806617444c18991131a24bc34c803307ba2b6c4c785b3142226141c28b2907491f9e37e8aa68dff189c46f46eb894a2a9a194c32909ba3122312c329165231220cbc15b032e0652311ca3d055917463b284108b8b129c3bc455d8d32164c2e74521946e313204ac765106e31b2019c09513220f743b280330a420a1c1c48343106e260402d855d13061a644d6898504622e6c041881b0e5a04ec0d983ad0b66219c0ca88d30b2a31f22aec15b1291148601980950eca28544a9894d07ba31a448783af14ce0e944a083bb02ca20644c189ad130a2e0429083430fd620dc53d898100b608c41578b9b0106307c00080710086315c316875f11b114864c1869910321d94365870d0e162ce402184c916d61c6c2e585c90c12161c63684a712d628ac11689290c49134e0da86eb0e9111666608b6f17ae2f2a1c9c765124a1efc5af4033806626344c1892f15b504f620f83410fb100ce1c9898d012a1d944c883dd131e00cc1478279050e0e245598343106e1b944bf898100b626141188b9b005a206c39681b3027a0eb42d9818d06ad00ce4c78393012a1d944c88a1507ba31a449889830d32261421083e3028201c460f803309a6133c4c0822b0d2218a46234393931a0e4c4c1892f15b50fae4f685ca8727263404a876513220f741f5828f04f20e243ef88d10dca25544c18593125e259c1c9883a87d701ac4c7899107ba0e9437f89848727231c3b6898487130a3c40c86ca8467182c2e64095812a26420a5c6a10ba102561448a1510021fcc3f387fb07ba243c04a8c6912fe1a7c1d2815b068e08cc4c68393183e0bfc59481650296310c191838882970bfc1ee8c69142a25fc34f898d02960e940ad890f00d626044c285210dfe263c1f585c518f227721c4c9830712164c4978a5d143a289a1c9c3dd051231a41d2815b12fe1a7c1a38233131a00044c184af0b26297459c8778868f25fc58884690ae212ac0da85cb044327ec2ae4095851225344a98a1510021fcc3f387fb07ba243c1d783a5068e0e4c60f8b29189211641908327014e0cfc02d815b012a31a4372898306ae1a642c98b6b06aa123c0d88838812b26341d783b3012a32142018985044201d404180cb01f90e4e1448b291892116419f805b02b60f74634806b000203344c7862300d60a2412f83dd18d222541aa839307fe108c63d48958dca0d5a311c98d0726260c02186990992145c4df898489931efc31143479332306414483dd074a056c5c783e5070e002c58d80eb18d62fb444e8c3b131a08cc65185a7075e0ee41d98d8513022ca40b2890f18d237046f787fb0fce200450a806b1a161f0c1c98c1f13062f74642841508060d1c205898517e626bc4d58daf19ea1bfc0db8bd91b322204537841f18521324583846d09f21dbc5dd8cab161a331c5b788af1a2e189c4728d2d090623b444a8db91b4e211c2498d291a2633fc5ef8b4503be25b419b80ad0c5d132634c84af08d2273a1c9c001019a263c5cf898513be2e6420a89ab13061a6402182f70726051c2c384c88087010c4c14c3b87ba0a241d28b29130a277c03583af06aa277c20a86ff131e2b6c4c14ab390562aca21bc41f086d243e46983ae829725fc1ee814b02b60e922e2c98d121e17125c6c4d7171a0bda523c92f15b51b5636c8a470da9213e4c1858d0b9e072c32c46ff829a30ec39645c5931a23d442786ff0b8901ae035899095b7) (ReplayFast.packedGroup 6 0xeec1d74121824202cc05f89810fca074c2cf898286371a7c48141eb91b621fa0c5c67f131104864c889870b66260c090898703a620043f285010d3205140538795130104864c2898703a6200418d87e50ff2140409080ef0316260c34c8b8513be0fe40f5418b83a604844c288010fde1fe44c68987063614044c186990b2621bc344865118b2062c0b884230f6907ae20a840e825706c42118880824307ac4c281d310020c6c3f287f90a0204840d88987070a277c4c784150792263447a898310d618ac34c879511fa260409580a70a3507ae4c381d310021f9428081eb08f61404053898110021e544c1447b92fe1a7c28d812b18de260a1bbcc6f130d0dce19686b083a720040e98121130e1c343858b3913050d4634f83968243261c2d9850106a204844bf41d383a6260a18aca690749093e147889483a72624059897f0746128c25784a90e161c3405f8981016625fc18d87f9062a0aec4b8830d156a262c4c883730b0e1aac14781d311fa263c4c98af311a6296a0e9c9910b0e11ec4c2888110de0e1421184c3049e263c2b0825f091e21c41d283af011227540e94373931a102c39543518166029c4c38b4d0d190d3e4c4815b051e0f741d242fb8b0a2692094c98f06ee27441b9408d9a420c444ba403d86a204a41a782fb007a0232492c58714b51d2e4ff874a83ff089c4e581fe8d0f1a2c512868692231a7c2d98668920716cc23a4247848e0ab246cc07900e923566058d2e8b8b17144c148c791aa285a44ac8d3074d21be20a89de909f1fc45de48138b6e0e9a401cba1171e1fc45e947fd8f921f444ce47ed813a026404d8af68fd31b6c53e47b787be2cb23d6c97f104225423cbc98907aa097415747738f8633da028c051131d1d761ea805180a20ba236ac43717751b4600489888cf3263412a8ae2849f095c12786d111a22632312c07b01b9188e40d86228bfb0f7413c8a548bdf26341de82f985f226320f2caf503b62aba0eec37503ba07944cd4539808a1e5a299c6b30d72142228cc5091691123e1ef83d50b3621ba02fc05f132107b635781b103da1a22225c2bb1482241221bc44f0f062ea45de8c0c833b1ccc0ce43b18b6627d21b7c46911a2174a1abc32718910cf6315882e859f0edc1d442c997e629c2159cb771b5d087e4c08b1d149229ca0ecc3d707590676449889108f9061625d882e829716b42d9814b0d4228020a5c5b30b5a052a09ac28f13262622043c98b0ee6240a03fc0850a7203c2035c987044e272c4ae4061878a293a01cc46714d5002600489908067291c4c64009807200241448983135a1a6440c8287051e00cc1ee876508220e2440489810686018402d898d130a08c45cd87ad10361cb40ab813b036616cc0ca8c8910cd00e64c8898300120a1c1448819051e00cc3b2880909fe26b41c483430cb600e44c24065810e0ac2030c00905120e241a184fd1302016c277897f051e30e44c2830d0462206c3d68b9a8073263c4c0805b07ba050407a8a8704621db4210836f01fe2e6c01c82e880bf10841fd400980122642028c6f504b60dda021c97f105611a428c403981061cb402f4037894a2c42016c6b71221002600489ad130500261ee8039001206c401680431302016c4c189850462076431586290d3200cc0358c7f06fa00dc3ba86bf1032202440884ff0cf214145458343106a126c36c86d500fe019410f832d026a017c0cb876d099223ec5b5840b00a100de4c28981046218ac314805b07ba00dc35f8765103201844c289810362029c19f8c4903523164195835680c3202440884ff068603d40328103020a04d402f81950eda06740308c39030907664c080a7067e06a41d88b5d01ea0ee421b89e4830b2d6c1af4065930210b403284cc81d30b3c16440b9836a0bda036c6bf0cb5010e004803300d900de4c2841f18b100b6004803307ba206401b8775165217444c0805b130618a431589850d7e08c4404881109fe0d0c016403790320024019806d1302016c4c186290c56261435f82310eca03a40198039001216dc01b806d130626143b28981046218a431586bf00b620640ad81b107ba0cfc3128b4f01722eac62b800112b6010c31640e99012204427f8a8b068603c40008b6481230214556406d903213f44c186290c561afc020c765102500de34c8982801300cc1ee809100660cf44c089830d32002427f80a5104900262d9803713061a6419e898100b6061401c803300d60f7403683dd006e00e463f881900121dd44c1869908960cf44c0805b00660d0c40a88110a06279c38586bf00820c342c384b5028e172421d871b160101b603682b301d201fc2668051082a102c299409192fe1a7c2778c0112461a2203fc05b07ba019201bc00902d205940198983006e140c2db869918ba08ac25a815b0eea112c19e898100b60f7440c802d0686204435f85871756123c2e4871b16d500264c18699067a2604019800909fe0294412400993061a6419e898100b6061401c803300d60f740ec85fd03b2260c019837d10321a6419e898100b6061401c806b07ba056c2db8c5d00da0acc1158085020604143b2807f0bde0abc032841508160984266832d0c5a00242018b5b13e6024442985950a7d17f62d9806d056617f40748415081614ca2fec98100b60f7403682b301d2014403284cc8a67))) (q (q (ReplayFast.packedGroup 6 0xa743788761000e1d8c2b986c10ae903ce4c482b101e603a23fbc3a507be175a3aac289074a166456a41938f1a2624013898d03fa07ec3fb89910bee10844c788fd0eaa02fc144899913020e9435b83df0b7e11cc0c947558fee009c4c684ff03fa26244c881fb0f1a17dc210898f11fa1b2446988210e1a1d541a5885f10b61a043418671131a1c840e5836e8fef260c064c0c901322ce42518637130202942ac478d804e26344c1898b125e2d5c3728706898b0f6c2624731882a19522dcc2bb0d7e25aa2adcd1f060e348229dc58f06dd136e25584da898b107c3ec4459909a286c428434b901628e440442218b26174a0e2cbdd189d062e4ac8980829f12fc4af402d8ffa3482013c02d004e0a244c441319056156a063c4a9164902d6483809791a2164c52d40278f321e0c1c3800b026200b4013828f03fa07ec0fa84ff03e2025c01681fd09fe02940c58988812f260441b8991011e25fc5838dc1018e1a0434186770ce225344a98209131633dc1fc8781096a02d404b898912961b2413c8b8f194631ac5f6889d130a0ee41d988d3171e205c186899107f21e042fb842713e237bc4c08837163634d44e58b5d130630a42368be916b222b40e28a3b0e6206d42e5814f09f60bdc25c84bd18e9071658d8b8f08da234c6cc8d0b1302333c0e288d31a1616541a58359028e173c5ee8c0d1b5e36145918a6f0c0e16b4358866b17e62f420e2c86711ee07145d08619180a2fcc3f8843b089a2f7460686b1195618d45918cb919822f7c3c48a6f117a331466e8bbf19fe1e343138d1711c2235443b420990321d9405a40c7953e031c1fc898a831709e44bf86c91296234c05c8982826307f427f898f0262260405280bf12fe262444186c91296234c05c89828263263c016828f03fa07ec0fa81f1026200b414781fb011e0a244c4413192fe02cc04b84571309025e41b89910f0202d440c898b0bee10844c2408f96e620844c584c515fd00b6098898b03f600b45a8406d8b722492016c9f9171e0f941c3800b03fa2ae465183a707720e9404783df1b8204c467b898b03f634d43cc8c6b17da22745ee89af115a00b44bf8b07015e029458d806d0d0619dc4c88def0bee0fe40c58097096a263c685898516ba0494614846d181a2c8c53789891972248c6628ba1087a22bc3f889a516fa189c62788df19b632ac22c406d805a25fc0528981130604c44c581fb09fe01b4519820880db25cc1fc86290c561e04036420987f220dc54f402d930607f455c89f9112a04c44c581fb09fe02e40528981005a2084340868307f224943c08aff0c6e1afa016c5b3104227e423482090d321724492802d0946190c225853b143100b641089f908d21a642928549044218ac0164637894624da05cc82108d21a642b8855902ee128c110870b041227ec4b086830171088641084690d322364483858d0b0e172c35f8220826304c44d689828c4311a42e4424b8496096226dc5490f82136a226cbdd0fe21132279c4f3130514c62988620826307f40fd81f503e202cc0528981074a0f7c3b289890c6e00244c786b70b6610f430c8819173e2e342e8883709ae2e4c21389d1016a1b7c2fb84150fed049609281309077234441d4a558d32287a2e2c9830d321712527c5b70749291e2ca8450947b164c46c4a37842a082a516ca01168925e613c89789403195c5004a219442171a50eccff14162f5a50cca410d7e202a50bc01d003e262413c82bd04b60f5415a4a0d884e2202021c97f126a1aac2578a0d008528461dd83ae941f11a450f4a018b3a26140018b3f05d116ee04c86bf0b7527fe14785ba93b3182c23786008eb71bb43e287b88c3311c430584d083af08a41ed81d682132c8c5378bbb021107ae3ad861903d5275640d892293a3264421383fd035e2612101c387088e0f943c18ba104062e3a4e7c81b0749272e4c8841f132206bc1fe41098212137469a49bf835e26124d5c2150865269e0d88456934b1ac4001808c93471ecc4c0497591a61b224b5ca9709c1259e19386248e9b28b43a641d9877a07624aeca9711f5049e09382ac8e8f20643a3495b85122bca02fc9910816017a4aac98f08420dc24a8cd831a32239446a8bfc928b22fc4a0cc2f1a5524c6144882e8b7716ec4824807900e283c40885011046189248bc5690565236648385c891570a34533489f87ae0eb2438cb29045d20be16983568e9f08c402d81948c4b25fc266862505d11d2e3a5874e8973127c25c882e90d706cc0db881a884f109c4a2898e9087042c0778a490aae2602416c4690d3e149238cc2bb08e6245a223c44717660e1c1f28b8f13b22ed228cc51913151486290898a87d71c6436f871b07d5112e35f844a865309dc19447e99602262a23fcc3d1319113621b844c83ff07fc4c3443788fe10da36ac47f0da913d627a898089c321243f4438985120e22016c4e100591fe6632898684370cc410d47ef934e26323f2cb9d13151ed6628898a8e57237442146c5821622aa346c76717451a265af898a8d0f003c44f45f7932217dc440459f8d0e261a2c2c2d911b101fe115807e87270e4c4c54561851a28f228dc76b105902360468d1e85ab2ce425182d48a172b0415d44c396d6262a24ec32d0a161b1417b84150301061624e818488f70e944ea83ae884706c420a883883a7) (ReplayFast.packedGroup 6 0x453442a3931e09741f1429185560aa415182910c121a843634543944217320acc387088e0f943c18ba102b22e3a2a0c97f09521562292cbe11301142e4bf84ef0a9d13e604e809911a2118446c42058d5e1a6410244eb884e17da1b5c33f017e0b4c18e42bd93120db41b58139057a0ad2250c98d04aa0eec031854d057a2d02240c10d0cc9116613c8af288af32e44c482fb117a2e9c53744458d6e254c4a18444859f0f3c167444591ba20f221cc98508421bda07ec10100a603f2204c70d16110f4e0af85768307060c3a743cd97421fc40fe43ab935e2f621bfc17108890dce3808456869b0f341e9899a868f253c3b7431b931a243c2c9811084b71bbc54c408d86e60232016c02d1a3d04a64c7825b06fe04a217dc8af1972331214ec3dd139d0a4e2278480847f095c5a9423d89de2b2a104c3c5075500160028bba840726fc4c341fd97522ef20fdc459131907de4bf881d09d21baa0dcca75130d064e10e82291335044656c898c8213261c35b869480e72e1c4c3407193161d94337402f930e263c0178985006326440d78248805f26444c789871b82366c101800b1bde306c4c5802f02be059c0b6816f171e2e843f883e517521f0c5de8bed113a1e644018be916b22f642448193006226346c285ab00e601c46514073981a0422038c883131100c60dc8d830326261c017803114d201c403982030016057c3f8816717422e3c1f28ba9177a2fb444e81110f32200c5f48b5918362f64244898b131e1d9469a8d0b1b8237bc4c4899317e6263c4c483d519720f945d48bbd13161f0c67a8d9b09f22eec5638cc5115e294c3138b6f11be345c4188d2d156e211c2508737117e36bc6d889e11a5223141c78d1319fe229c5be8bdb1956328c14982b513022c6c2ab898308522d5c58341b98326261c017803114d201c4039898f13120f544c9834d025226120c9c987005e263c0fb8385130904464c3802f131e05b40fb816f02222612017c98f005e0f544c4402f930e26440c981b9005e273c4c441938d760e940fd83ad11a6262c40c8501051e261c3b2880f131220dc143898101762714052830d0d5e25fc0fe89871296064a0fec347162211a42da84a502620aea0c9c193131907ee144898883eb2ecc5da86170c3a26720f8c81d032f12bc292411d84f22caa06bc98111ea10e42a040ab8d3e260c59c85930946210202ac0d712fe02cc0528981106e261402a802703fa07ec27f811d070a09243c0898b0156262208ec98d131e260c4c085c30412170c4c086b70bee109c08e84fb152d047620881f10d0607d408e81970dde142a104c98b010e02520fac70d149507c64c086b703e2260441b86d7097a04542a28a970312145a0f8c4fb032f260441b811d0dda1bbc17b82bb097e281208ec83704b223ea06bc985004e26340fe81fb09fe035c0528197049204720cbc98f032e260c4c4898d0b261a6c56f8abc832f260c2e181918d3620842d9859308d215641b78177094627b4370893c81af009c4c681fd130207ec02a898509fe1adc2438191131e26244ba86c9032e035c4c08411106e048458c419793021adc243898d106e1e043bf877b128e20e44c182f7082a1a6c50786e1188211fa0c8c991049210844c583fd096620ac30d40d789fe260435b84871322261402a8027131a07ec06b8191049210844c583fd09661cc20c8c027131a13fc02a89810d6e121c33880d70dc21a040fe898f13121b2437689830c6e170c5078c4112b904764c1898b09d62d5a06bc98105ee20dc4a340c9931e1bb411f823d07a1031e34d80c681570e2433f40a987aa0a241d24055930a009c0fe81fb03ea13fc0f880c912fe02cc05280ab131232e414e8981106e370436483a50d76273c469828f19460c34104898b0492263c17d8981132220dc1478209131617dc685841f083209246f78cf711a62c1c2278783070e002c58d8d3512fe2c0c1968d83131a1a043418671129a254c06b878110721054204898317ba16445f58bf30e4222745ff865d0cc6072c60987dd0b9e22b445e83b70c4e30a413d884f17ce2fec6078b2314de331466d8b6f12a2345c67f88e517ae20c4660897719562adc3bb8d2d0ede347c6908311011a02a418580550276065a06bc6710cee1a0c340898d130220dc1478209131609244c784e112fe260441b898b051e28bc186831b1322262c2fb841f0832234c4c0883712fe12fc49b8543074611d41e183b7023a064406b431b857611cc4ff42fb88220d2c54f877f0ef620e420a89830fde1ce438c42b18b322fd214ec989019225fc052898113de0f7c49183d50b66263c35b843c84cf11a42e342598efe31da124c991084217da0c9cb5713050446616899081e7092412c40c99312009c4c681fd022213fc0fe8989032607ec3c685f7084e2644210898f004e2634454875510421fdc147834b0ce21a0c340841f08321b242cc85d710f2236c13086ef01e6099c4c481fd0d9226440fd878d0bee106420f8193084e10844c78027131a22a43aa88210fee13fc147834b0d0619c42eb88db10f2098407986ef050e02ec18682bb0192260a133c98115fe1dfc17d8a9682231b2446983c5063503ce013898d11a60c6c1e183b7131227bc147832d021a03bc06881f509fe117c4868b090e9201744c080a510d2044413380f30676)) (q (ReplayFast.packedGroup 6 0x293c4c582af0a9e22344ec83af132210841fe8355082a0db45b882f7048204421b6c59313050abe00482ae8583262c40c89010a42054435f42bf931609e440c86e50cb101ae4c8842115e60a3c146828710d60dcc12483fd0f02262c20a88190d121e9c1c4880f0a0201aa15ac69f0d2900ee01d81d483bb1afc39c403f84122a54484403b86da0ad415e82c1057e00ec01f81dc850b1efc3098284887306cc21c43ff87fe067c009853707aa212c4248a4f097e112a1ffc2870026067c296814d11162224425825907fe23f2009c88b11122604009825911f90c6e4c8886b00bd004e4c08013109605344248a41002a0ffa009c84b029a26044248a410636004c1ffc2fd0132264404a898513161c04124431b8a8e0bf418d898710920ab404c8989050e11ec0a9898286372124425814d14820c6c445888904b10c6e4c28031012a262a0a6c14d051226220a9c8d1118505360a683d5131105360cf814d02a60bfc4c883a506360b4c16d898b14d217144c3431b833e05340a881531322261421084ad07fe261a0a6c14d07aa26220a6c47b131223f42df83af05fa26144ef8373082a0d540a6898304ae0c6a3a3c98b0eca1b8c61545bf93220224527888b111a2224443878105a621c44c589d90b7e067c3d3898b11d21a222dfc9b114ae153e5d781150d85151e1ea898887ff0ffc4c184150b262a22273c4e70d3e1d5a256c991084206bc44082db05ba0c541ea8988833f067c4c242af930e25a44e0828f04f2153a0e5c25911f9067e425819f039621244c38a8b0f9e260a0e5c1cb131222bc445888d1112221c01882af04f21b9440c8658833f072c4c488af111622344448887033e00c415782790dca206432c419f9322072c2108989111a212c4438849130e1ebc2fb876507fa1054256828f04f20e243ef86e50f1a21644308c4d0e8e260c217800911fa151c2df81150cda19cc0cf44ad895a260a32cc8d1083623f40438982855f26440d7842112d2293c3d88acf106e1ef43e08343130227b4113860100ba1e5c157831506da133a0cfc19f0cb11e364c48279051e264421083fd082a17dc4258a3f0a41194e3ea89ec895b26244c381cb115e264400484210f5e0ff41d7835515e6243c5278415111a221c424842f0d32164c18d88fd0f1a173c371811513da168425686730ca51ebe424884b130e2a2c0d88983085e23dc47e41cb931222bc4c8888b1112212c424898b0062261c54581cb0f020b5c3d887af12562534124898310d61c045798a4f121e0bf447e86990b260cf40a384750b9e127c47d8ae69257262c424884b0062261c54589830f9f261c2d9859f0f9e0dda486c7c7135d15ee17e8376839724ac4c8898b130621244258031130e2a2c4c488af111622241c28b3b10de269c435890d15e6293c1d788fd11a60cf42c986990222051c2e78721039615ec3d8492b909624ac4868a96925726444c584210bed24364258991109206bc4c38a8b0362260c47bc98712361f3e46888f686f30de43e788fb8f960bda47bc5bf0d3216ec23085db044102ae4c185931092297405588fc91b31aac50748c585262f22290c98b0dca23446388520918711843c648af87aa262244dc2db14d201ca43cc4e915a121de60c8b8f0fe20f940fe877681d703ac5de8b6d13b630ca439c76707991c1e383898a90d31fc45e647078dca24bc3838b568757226c1d547778d5a1f1c44e89af0eed09ee3b3827a90bf33745b7485b99ba2efa428ccdd1185213e66d8bbe85f72b1c17d484d958e331a41eca6f05f5202e5378cc690133044591480398222eea223c44717d51ff62238bec8017111c0054387870e2faa3e3c38717d91ab61c3800a88db11b45f4444f889e1ab23c1c44f0f0503ae07586ac8ed7234c1ef83ae832306444bf45d391a21f1a250c0ef0ba510de13c84a0817302e44bf41c5886e07120b5c16b18b90f8e31483e286e70dcc4c840ab813202aa3b0cb61130d1d0e21b8c4e8d2f16cc35986970d25185e30b8986818f031c4bf469d92561a722ddc09b0b750ae63b582b884b320dc12c448181a212023a0c9370b7117263a187410b911d5660c844f0f060e1c3aa884f0ec11fde23387430e7a1fa23ecca9708211f1e2c988f50dca24bc43947a58b6627b4110477b8e1613863bd84e08edf132c31645d393da16342e947618ec21dba3ccc4af10591e3634c8a3c8f132ea43f88bbc875722741d5476f96421dbc5ec43d384220f4a0acc15918361d845f68b21135e2f623bbcbd916410eae1d58b208edf2fb44d7476781d61e0a3b1c3870ec3002c5f6889c8eab260458e8a4904f51d264558b808e332e7c5c6426184c21c6239cc82109de0d2a1dfc469077d04b60968b788e6329ac09684d085231acc14844f189e2141c365471984ae091a37bcaa5021e1e943b846eb90521f1a093c909024d01364c082e9099a013407a46c18d4a1b1a353c981014a089c24d46a193020294543468f8ece1a9a337c8370d9518764f685b30d3227d417b84670a7e186e2e5859511a60d7230bc4fd0211012e235804b0b91171e3478a150d2116f61d887e88b2333dc41489408aeb260423986b7031515ce32e85088a9f2acc4bf454d92fe11a40bb454785761afc48585470e8d0f865978cb90f110d061a083e10fb10f8e2de8b0a85572bcc4c742a98576) (ReplayFast.packedGroup 6 0x25346c2814705420a9c3ee802d1a5a2adc42389b9057e11d46c6414788d232e46f78dc112a6253421b88d30e46232c3888135194600b44ce8ccf1b32051a23acca3178910de3f885cb0b5a19ac5a28bdd17910e066188a5110bd0d7e4c48def1b821cdc15f8d990ade264c4c188d30952134a18bc98706a60a4c18b8b070e160ad459c8982862f0a4c18b8c3286a71fc45e682ae862f2c1c15e8b1c857313ac0d8891b1305067665c898919ee370465688a7198233fc42f8d1911aa344c4728483156e211c4dc8d8d117e34a42c88d1f1a420c443e9838314160afc61b40ab9732261201ac98d006a262c0558b99130902ae69a8dc1006a33dc0b78c1902c22e3c1f28169079a1f1c3f88ba101562c1c1498bcd16b22f64005889d09120abc17d862712fe26344c58991081637bc6cd898f131232e46228d0b131a16ac6c2819d199a333c07282c50ebe328c0468cab11be3304418885f057106764c685ab1b0a30c468b88e5106223b40ce8db91b4e211c55b8d2d11aa0c4467f843718490ae64768d17119a0672157c7f118322fcc073cbfb029900d64c2898d131e00a401a83bb1326262201ac02102de00940b081691322263405582af18322e3c1f283cd0f8e1fc45d08b0705262f345ac8bd9001622742448bdd0d52053417d8983130e1a6440c897f004600a417e85b7194632ac4268395006a0e5c4c082b90d0a039c4c489550a8e133407a8343067e12c452f881085731a644c6853f1312260434c8819131e0f544aa8547175613342bf87650b7a03d438d8343067e1b2a01ac98d055e263c2108317131e10842ca8685006a261c4c689830d3225fc205824916760b940d882eb05ce037c30b835f13020e044fe4035806a234c4c98988806b33d417e80e7130e260c1d88699103200d450a89830c16039c1d8869910320d4c2de81b10db21b7c15c82ba86a7262c3b28ac907f900d62e584670d9a00d420a862c862f261c4c183b10d3214fc366881919ea00d420a804c855f261c4c789830d3225fc1248b3b05ca06c417580df0c2e26244c089550a8e1332026c7650c5900d64c38dc1142a26344c1869912fe37bc1fe89df0362185c34884ad04560abc69a8317131200d402642b9857227b2055c98f132226340b08169171e0f941e6816f130e2e84012802300520bf42db869f09de37044c483d51106243c178882108d218840da84751946263c35880ab19ee1d941a981b1049226121a9c4691042261c277869f0c2e0ad44c0822b0d0a04c4568835318a902ae4c68d0b1832002c1f287c7113a169c65c8989130e1a7c6c2854f0362185c58e898517e62e644aa8bdd1a6a2df4055454f931e09244c2447593161a144c18131095e039c116862b057101364c083710a8e0cfc026429984aa0a6201cc8d108ea27b401c82f68a8f263c1ea8128889f36144c6844f105222fc6978d8d17c90afe6e08883057d150e30c8b8c8a5b261c27e8794814705744a4404d9302028c026452187ba11ea25bccab1015065e34d81968077017401d44ad92fe26045248b07163a30643f88b8f17e610a2252c9ed05ee119c2a14497907626321d8c699076106ee0dd8a688247003c3808122891732b43c344858eea2202227c6eb0b210ad615a898688632bd44c44395872a2142212c7f118662f221ffc7f117910e7642f8395997233021bfc981067e2a1a1b6c3df075d0d4e234869f08621294083882c829325fc17b89ed08c605242b6848a86271adc2d98b9285831abc34c8638857f366439b41318d7e04c415d42bd90422bfa157cca317be1e1c67f885f0909074e1ea827903a509064c080bd0b2d07de3f88bcc83ab16542c9898d08160e720e8c8d10c41067e436898e82f3113c5de8b6d13b60a4a0b9c38f012505365ee880317e62f220a3c66b084902ae4c785ab088e366c0758c33135e2f9c5ec883d167a189c61888e1106223b468b8d2d156e211c6d38db90e66103423e85e9092e0d4c6c688bf1a52344c67f8bd7198232ac5fd88030fe22f22049c8bf134a34a203ec98116362994539406b977a066c075405984ba2932009c9890026261201dc05b0bf5004e1ff83d5002605340cf89911112212c424806b007600c41248987036206cc4358a8b1306293c1d780890b26157434c8147170a254c4a6805913061a642c98a3f0b8a24bc3bc88fd0f221e4c57e841a80b3016443789270f0212d417e88fd0c0e2b9c2d684bb02e501664c186990b2602ac39081791082054403e84b706fd00ee0cf814d002601ac1ea89911112212c424898b0eca0afc5278089007606c40d78983130e164c4978a8b0aba1a640a38607104a05e452b82f70fbe1d1a01dc3d5057e0ebc527898b0eca067c009899108420214446884b110e28fc1fe841506aa024c16082af00b223f40ea860b0c02180c097822b03ee0d0401d81d083ab067c02c88fd0976262c1ea82bf055e0ebc4c8842107fa0d5420a8089149e02144468887147e0db408886e305ee27b421e85af045619940ea41738eb60bda02cc19f029a004c035898b07aa0afc1578a3f10961d944c8842107fa10541d78355058202245278085111622344448887109227642a784d704821ee450b831302e205540b983430e060af43ef805903a208ac4c38983072a167c2828b388483221c0cf814d002601ac1ea82bf0112))))) (q (q (q (ReplayFast.packedGroup 6 0x260458e898517e6342c5cc8b3b1a2e34d43c088e5033a20c421481471662043c407856d011a0d0c696863306bd022e15a81b116a217dc69a8d0b1a2e2394418808b077628440698911148e1452069c2bf07be211c21e80d2811734d465c89891b82328c6558cc101162adc42387371b3210844c240d985fa262c06c8b8f07ca0f345d080fb019e262c07786cd19ea30645c783e50f8e26bc5ec800b113a122422b86271972262440c8987142a361468587650f82237c5cf8b1d18660d4c62283811a2e34b424180e5037e05544c240e5963a26046858843019e26244c38def1b82254c4a68d85131a1fc460c8b8f160e12b44538cff1a2634a424988471372363445f8d350fe60cfc28b808502e2058c1208bf3052204040f188a719fe344c6948d851b8237bc24988471372363424687a31972262407287dd0cd60a8207dccf518322e3c1f283cd0f8e26bc5ec8ba10016227424484570c4e32e44c4898d1b0a262c06c8819130e37bc153822b0d6e19b458e89851a1630cc24d87650f860d4c505838311be31141c08d171a5a120c07284ad08d206d43b286b7130237bc6e0894d11a6232c4c985331b321cdc42380fb156d06d617881b5045a12bc4c142a7931620644c38a150eca260c34c891b0ec21b642de80f10a7d0a865ee878a837f12ac41641559302159c0b18c8301e903ee69a87f3067e01fc28b40e5914e33fc07240f18c86191444b40e5997226246e08d85131a344c6948493108e26e415f8bad1b1903664c38a15126a260a069cab70d6234b2045cd2d11aa0c4450e40678ad22a8c2b582b280c7034c4c68987142a02ac5c783e5079a1f1c4d78ba10016227460c8bd9091226145f98b3b05ca1e0417580d91972115c031898706a6039418b4063988a019c4c3898d167626241708d1f1a160b9c1728d351b0a08ac35b849b034a328c6558063072a2e0a031cb8f130e1adc58e8c331302285440c898d16762624115849b0d6632e417082e70f0234d42058def12a625346c287f1183232ac6608063130e285459d8cb91956330435b898114922c744c4822b093619cc35982e505d603641708d1f1a161e0469a8def1b821fc460c8b8f0fd605541f88bdd0116260c4c08469095e07c408380fb010a21e428b8c6d0f1e13ca045cb0701be27a425681051762229c42d8d171a5a2adc42389b90e6e36346cc88bf13260d0469483b30772344c4b68c1680c7203c1a18833150e03d407882b30206041403189891a3e342c6e08d85131a0fc40df8bdd180a2f245a288a710b6345c6968ab7108e1cdc6cc89930dea0d041fa89f280c717dc5ae841f13e6018c1b284cd01160ada033c2b90d2206c40338b9f0c322e341d8898280cf261c4c685f7083e2d740558b3b1972262417282eb01b20b8468f8d0b05ce34d42058d8513020a9c11181c106ea06946518cab19820e5446f883105420ecc1dc806713e50a9e4c08987131a17dc20f8b5d01562cec65c898905ca0bac06c82e11a3e342c17387811a6a102c6c2849b034a328c6558cc1072a237c41882a111a60ecc1dc89e501be03ec216846905e202141a181b517210a864c382491b32263459d82e11a3e342c1738781103234d46f78dc1142a254c4a68d8500c60d74218859517ae213c5758d170c1234b40aa8ab7101e211c41982b30e6d06964c6840b077619e40d241558fd626044c38b3b05c2347c68582eb0f020b9440c8def1b8228544a9894d049213ac6cc815507062ec457c8a61105a27a20aac737108e2adc6968d1710b62f5c1f08ccf0dce1f7450584ad0e1e14244c1892915f22d1a072cc330d6e2c72069c98d130e28540558d8518322e3c1f283cd0f8e26bc5ec8ba100162274069832f1946169c65c8b3d01ca0d4c1498c33160e2c7434f86b7092206c41fc8781062d039667b898919720e046858d171972208c67b8d35130e28545c788b30c4e239441880e5052630cc5838b1d0d3e1adc24881b107f21e04337870b0ec2260a072c32f194632ac65c8cc11312208c67b8d35130e37bc50a819d02aa34d44c28469130e1a7c6f78dc112a6253460c8b3b05be347c6968ab7108e26e46c688bf1a52344c67f8bd7199a333c072875f0eb2078c39b8d991326234c5f9843682ab12b435b8837130a2cec3c086cb0e161d844c140d399ee26344c38a15015634d46f78953129a36145c783e5079a1f1c5d0800b0fe23064069822b0d6e1acc3368b1d130a2fcc4d7877718662cec5ec8bcd06a61e0417d8d0b0c4e0a843f187eb131232e424d8c45033a0e042568d1711ca20c40a388c105660e0c2b285a9105a055428b42a1931a261c59d8d0b0f02260467b8a15015634d46f78953129a36144c48cb9188a0674256882108d21b2c1a18833150e03d41598107105a0e0468b88e510620d7c4238ab71a5a00b404688cb05e1034e4c68987142a02ac6c28b8f07ca0f345d0898516761e0418b8cf7171e0f9460c83cd130e285405589850eee1f1c4d78bd908ae189c65c89890572342c69a8def188a06744c38b3b0f022854055840b1742260c1d8891b0ec206c438586ef049217dc5ae8d99083e0a841a1883701ea26042568103020a034c4f98433075e0f3c4f242a19a1634d44c38def1b822e8436589b1104223fc2568c310c32345c3588631179d051e65c8989131a342c6f78dc112a6) (q (ReplayFast.packedGroup 6 0x86e1e1821a856b007400d801712fe029c4b342a7966615b459842a18066262a13ec1990af909de2148225003e2f52122cc070902301200fc01f003a10c2120c0cf01a223fa112c10b021a23fa00cc017003210c20b5c16b130a262443585210d32164c4688196826f04dc62941f7903e1a720dfc4bb093e0cf20dacab71bde2eda0c3c2a30e0105ae0b58009131105ae0b5869911a2164c0cb416b82d625fc0ad898513120f744c58471037d05ae4c483dd02b626144c5897f037e26244c281b5131e262c1a784e102b613ac1ee85e312fe05ac1d283ad050e061c41b84fd131e17d42f885eb0bf2170c239844515f6167c54b82bb16721bb44a684b91276171c06b82f70c8e19342d741bf930216141d68183139d06e620c8400836b06d44c28248836b1b444c541a58eca19ba0d0c7eb0fbe09120cfc8d3113d061e0c181d0805300a4004898880532614277898b005217d434d8031049206c42f58690805300a44c4416b844a084402a81af041500a60048028816f1aa40a6406b87c233fa01acba900d500a64c480350c5600a42fa80b682d3232c2e540b789de23e45874035931e00d431486bf016e138405a802902d2262205bc029131626145cc898c806b00a42fa869b131205ac5874029931617d434d802905fe18ac31b816b130a26040d08989131a26441ee86c9074a273c4358183141d00a601a81a5131a02dc31486bf1042178c01440358d3606944c680b70c52077433d80350bfa262205bc5f50d3605ac4c281a5131a26442778989036a06fc43581b9033e13bc410898907ba17d434d816b075a26144c68991131221ac146828f07ba05ac4c588d309d6060c14e84b50b0a020c4378961131e17c42f585f90b8e2bec05b86ed030d067e4c08837128e26044c584eb0be217e42438473033d06fe0df8988830f0e8c0c341838276060c43340298d3628a44838028837323440dc41d18b0a188a0dfc5f50d3605ac1ee83a48373208405a806d0db624f20dac3dd0d7506964c585f5130a26240d081b10c520fe44c881dd05b20b5c33d872d0d9225243a488d30276219c2ca8a5a834326241ee869b02d60e9436488ab12920a1c4698b8113221c0409d886708d216542bf40ab97e602aa0cec66706f1065e2f18a0680c72f34031417184fa2e220b4c2890a4105565eb885a828f135c4ba87ee821f234c36440fb81b211b45fd406397e62fec031880881cf0c8c13b8c4281cb31141c040df9a3e0c3c69040d98fe20532049ccab0125034e3f88bcc81572f34073409b979a1aa2049c84d0739022e415819680c72f745e440358b260742014c59306dd009658e80eb17ba2f9c5fd89831302113460a8023821e079a010c09b013a139a008cba1163625fc5828a6514e607da007c16f183205840b48b8f07ca0f343e389af17b22e84005889d091216dc007801106a60bec4c8898d1b0a1fc44c38d0b00c6102c0108cf70c4e260c1d8852d130a2fcc4c08b1d1bde37045ee8b991a6a008c277897f160e12b45248cad109a009433c89a511be20c41f940259b0a2634651802480472634031816102de05a44c18985006a003c5cc8d351bde16dc2968c19171e0f941e687c7135e2f645d0800b113a1224008835305f6008467b86271a1636140118821095a32b4426819c804b309c3c38cff10b6346446a8d1311ca120c55b844f108e112444c8b3f01263632011c16f0b6e0d2c385857a804320644c880631a1605bc60c816102d22e3c1f283cd0f8e26bc5ec8ba10016227424485b7001e00441a982fb130e0094011802100522624045869f09de11a40dc8985130212c407a80d31305022e4c68b8f0156022c25640ab995a25fc4c6808b13022c746f787c31b0a1fc460c89891972311441788a71a6a0e5466088df10b620c468b8d2d156e211c6e088991b1a22fc6948d131a0225fc5248b07131a26145f98b3b05ca0b9c17580df01fe06946518ba508622cfc150408b930e02ac2e84063930a05bc4c3800f1312262c40c80250046022c35b898100c61a7c2778469096203d4069898280c705a40b7898701161adc6c2898b0f86342c67a8c1902c22e3c1f283cd0f8e26bc5ec8ba10016227424485b7001e115c31388df197226240088353188a0e0468b8d2d090600940118029095a370403140d39266041c0f8408b8b6e05bc007808b0a5a260a045c16f130e05842db800f15de36144c587c31a1633d460c8169171e0f941e687c7135e2f645d0800b113a122422b862711be32e44c4801106a631141c08d171a5a120c0128023005212b46e080639b0a32e44c483811a2e34b44538cff1a2634a4249884712fe26045248b1d160e37bc4c687f118320fcc44c8d351b1a0cfc1bf848d01ea1e8c07f8bb10e6e36641ea8bdd034206645f9878a8023261c1498c33160e0d4458e400f806a05bc0b48161004a008c01485b701b205bc4c38a15006a26440b48161004600a42db808b132205bc01a816102d2009401180210052004400782fd0b6e018a045c97f160a156434f88210ae215340458987142a24d44c1408b98322e3c1f283cd0f8e26bc5ec8ba100162274244829306a60bec67b8627131a261c4a6895300ce1fc45e6869f1bde28546c28989197231141c0808b19ee262465c8381171e0a4c23488210d3e37bc50a8d85131a002c3f886b70d66) (ReplayFast.packedGroup 6 0x1b3c6cc8ca3160a1e0c5f98153130e0a3c0af83dd14c6063c1d4415397420dfc1b0877717b220f431381b502a6261c0af89c5031e0e9a0a9c01100fa2fec002414f9316261406189830492263c2e1897f09de1a6c46c88210e7207743bd828f0e1a18ac251877f091a0cf40c28b8b028a1c5c40a87130f561e9c47a815f0e120bdc2fb8ad70b3221f2090c46512fd030e4c5898312fe26140618981029e262c0a9897f130623640618981130a0a244c582d3080a08340eb805506d6057c19c8325024108364c5898512fe260c1698385131e170c277869b10422b2c31586bf0ef616e4485845f15ba2b4c5ba868b02ee17b447a863d0be6176c2ff82f711021bb443e4153931a2d3a0a7caf111b226345a74121859e0832062c3cf07660eba061c985029e261c144898b05a625fc4c18b4f131a236420281d702be081c16781d9063e0cdc18e80c3018a04844ba8385131e21bc23d877b106e2c6426f877f09d60a241698a9702a611fc1868261091d07664cd86f10425053e4c582d3130a25fc4c18b4f131a0e144c784ef03b210243bd8a970b722ce40a74405880a10641fd420d832608344cd4213864a084c58b41b9880a06e2232c46512c224743a6448d92fe128c2d24481873a360a23bc82912890c0e6058330828326846258140836b328c0498303036911d6303858f0b660dba238c6070a7511b64c08837128d104e147867f1311050624181408177261c05d897c86730ce42094123917616ba03bc98d0dea0ba403b89cc803b32ac6608d991b0a00745eb883100320904046812286cb2e941b2444f82c6145a226c99708ee29da225c38705fd00766cc898f1b0a2634072801c887301743f040498586012221bc3d51629048e6c2898d01ca32ac4d08cc1156e048c5a58d8d11e22aa41518d1308a633fc14c8bd70e66006460e443394d2206c1d2442b8c362baa209c31f0639103625e854488030a2416e82db06290ffe16e889a87c724244a443658f460d921ebc4690b6a0f5a01bc97f09d200da0b4c5ad02d2267207bcba107c5012602480f680fb2c1403e897e87e72aa45be8bc287e32dfc17b422f930e26441c2822f05ba0b6c5344141931e36640a043e3971e1fc446243d78b6204c21e5c35111e21b3c6cd436586ca275a1cec5ab15610dfe3c183cc86c31ff44d7434f895e259215cca0105710c2e68f8d2106161f343f88a010ea10c5e2af86d4861f101c4d543098eca1fa20cdc19b02f10c1e3c4890c8607347c1888316856b0cdc317414196961b3c0a0423181ca26820cac40b096a20e20c3c29908f9059618183091335056e68f8d21060e0c3c2c1414191da0f8a09dcd8507ad005600a80091311048e6c2834f131901961f888cb0a11016e03b836100ca214a014c981014e0dfa00eccff02b636bc6d8839b064620c46898331156e2d2c478815b054636c422988bb053226941ce401b8036007415a8806802b26144c4805b106e13f44c88029131a0fcc34c898b16761e0416c82d70822061c60f894d12a61d2400a828f10d6048c36582490b2a205c2d98aeb0b5a177c2f185e50bb21b5c26c89ec80b726044c48991005226344c58699130a161400ac23100b60f743a48141002a059409d8123032a16cc644434f869e10ac39982990796114a0cdc19b03f90fd614c845282b70c8c689883106620fd2075c0eb0336056a1fac8ed156e126218bc09319560c8c660883111da0a8c23e82990e6636e45a58ab713420c5c6908d130fa628721f9c029131a262c5cc898487af36341eb41b591be268441881b487c70a8c6dc83e308f902b6056886487e313242c6853115d50f8e399829887af36144c6834f08561ccc14c847d079710341e1c8f106a216ac6cc439d95521ccc6c6842a871736341a743659a5212321afc61f11dd0d4642388ee869f211c6d443319a3234ba191cd1711c50c5e68b8d2e85ff1ab444e400b80162272151cdef0f090a766f78892853337bc448425b84b60aea142c6990f4909ee3dd8284846f043425041538f0208da069c0eb01a5026604c8152845f2e544c341d98d6e0f8a010c02112fd067e2e38986802300444c0405980b2263a0cbc4391309060e28285ba81cb03944c4416b82f211b207dcb1d171e03ac583838b01f5056e13d8bbc82af189c47040f787960a62003c0070de1032e06580f682830f740ab881b13cd00a60b581410ef6170c014815b106e13d438284bf0895056e4c0814193120f744c289910282056c0cb86c90366060a0b5c141131226144c783d702b626442fe81d9045e067c0b5828f13161db449786e50eca206448a8c4c832f05040ad83dd139e1614004898a831b20640d24029805226420c3c3dd02b614841d6829d050e063409141418d32164c0c389890b662bac30785df02821a642c984f90b861dec59c8196828326442d98009131626144c78141130200c429641979516244a0a0c98f054605041ee85850e5a1d3a0c3c6990b2613e44688a150b66065c575860f0bbe262418b85c30ef60aec59c876105fe261447c818707ba1d3c09d89d4862f00244c5816b1309061e4c088370a7905ae4c8898f049222ac0c34029805205aa153c97f103a142a033c9170aca019a012c2a700490b7e1dc8413066226aa15fc00b113a2f7422342b987fe2d1215bc7270e5e07ea0fbc94d03ed))) (q (q (ReplayFast.packedGroup 6 0x262c49785d7081d031e27680c6863b062404987f101550bfe4c0854908190bf6245806a85e325fc27187e685ab07d43ed8acc855f20744bf42a38cc622d42d742918a5e0a4214ec6c3140610f201bc97f131612bc26b840f0f3a105414e89d1006d0a764bf84af0dfa0bdc286864909b50a46294851682e72d2c478819508a60a640db82071b6227840b989d6803f007c1128a2c84c306dc0ee83f4848733dc5e04221956e12544768195044211f20c3c1b703ba061a11dc29913ae081a0c7cd0b031d08865a58213836e0a62106c743059232b41f4419b8f06066c1bf403590e61d9c01a42079b7614720eecdb9053906de6dc851c836b32b442641959b820a8a0c8cc630645063e42883228313189c191418598c6237a0bcc85111bd05ae0b58b5882ef2f345ac415387c2216a0a7c3e11a01051e5eb8d0082831e2c4c440b99296262205bc0b9016d006e535842a802f005c00d409d832a264204cc09d013102e605c88688277263455c800f170104c6004898f12fe262413c83d511061164527898d012e260a063c0c712fd04861f8898a804325fc4c584af0da600845bd410f82da2ae205ac6ab016903ae4c584af08760bc420740c788ba24ca05dc6090c1a194a05cc0eb06fd018613c8060816b182c2318220803b25fc355846910421232004c989003a260c4d689910012261c0d78984803b02e44c380bb016a00744c8897f08d2260c34d898b001220842a0848d0b66261443581b317020bf400781c305e2162205ac0bb0172261c4c6801d92fe11a44c1869b1042007424680b4817726444c58009130a06dc05d8b3b05ae0f8a05dc0b9001226444c2897f130e13bc4c1886b15e6263c4c685c3032102e64c88009035e261203fc05700fd019e32f829080470d840318a35004629ca021c3d508f5009658e8bf3160a0a4c5ee8bc9130a25fc0128742803b234436d873e801300244c8401195521dcc23b400993060044004801d076226144c480a3129205845c089ad13150076004897f1306004434d8475131900264c4897f1306004405d801d142a031c004812107f232e416b82d91a162c143c1837f0f8e0bfc5d08dc112a6253469a8ca3008636140338983003a004450a80b90492261205cc9351315019e4c78d9907c62e3c4d68541151e1fc41498cf711fe019c5e68b59115a22f43138131017229a4087413198320abc5ec81b4824324d44c540438e0e23641fc8c3f129100264c48983002200740638a1512fe208434d84690012262c1fc82d905ae307c396828f0d92234c02140c793062634008801d142a031c4c785c30321031e4c1898d12fe1c1c1248984817702ec5a78983131624d400884ef12fd02ee4c2801d131a25fc4c1870705a60e144c780110d3613bc41089df09d620043f987fb0ef6048405d82f70dc2032451d874b166e215c16a88fc8177031c0c4844e80fb262c284814e80872c4c0bb896105ed00de121823b0d4500464c3898312fe00443558469130a2084246807d006e2d3c1fc82d905ae1e045348b690a9a262436488d30262260405d830d0d7e15fc4b08b13150900de4bf8821130a306c6518b050f0600445c781790f8e0bfc2d389830d5600744c58cf5006e12bc3b28935008636146e084e516d2201458e89950b6e34d45d089f50fe20a4c6858bcd0f862ba45ac877117b21b5441e8cab0126189c47089a110622adc09d8aa91a2633fc5ef8bdd059104c64bf882113061aac2a68469091a1eb43f6858880fb260c4bf801111b2263201bc98b0eca2d5a008c011130e057c4e28989031e1b22008c98718be260c4bf8c1b19462c143c1898d1b061c1c68589850492263c0a08ba106fe00444c4807d0f8e2d645f9877717b22fec41e8dc10262260c4bf898d0e0e261412481411b822c141bf878318361ddc65187c700222d645ec883d174201f44c78989130e057c1038d0b05a6075c1448bdd080a0b3c05b81d919560b2c2ad884d072a237c0198cf7012600dc6898cff17ae32e466041319a6a0014098803319ed05064c48985130e298c0af83dd031e0eb2098c98f0d9e36646518cab109a0e5465c81b481a7262c21084b30edd02de3f880b681870904358401d803a262201bcd830282263200ec983018626b460d8ca3160a1e0c0a38b8f02f21f1c17f85a70186260c0218b1d12fe26040c28765130e26140a986ab006e20ac2578b75089a2e8414980d316b22f6441e8131118e24d45b485b713ea1fc446c816f044e13942878dc11a6a1f0c2348b8119ea2ba43b48d0b0c4e1dc455688df0daa0204041881b132632e400e4185828e030c4c180431302261c4c280730b6e25fc0a98935095e1aac4158185169e0ffc4ef8765006e2dd43fa8c57141a0f244fa8ae10db2272429f4185930208bc4c7415391b226320a3c9850186260c0a3897f101a26045fc84e51269051e4c3898512fe030c4158983095e2fc44c0876509c61eb44a5895b02be26344c7892f0dca051c55d413188d204c41eb8924829f24b43cd40c3930a030c4c5898312fe053c4c68b3b0f020b5c16c815309de2da4534898682a725fc410834b0f521c343858b8b129629a444a86ab08d212342bf85870d7d053e4bf89850186260c46c814f130e057c5b4898b0492208469a8cf70696342c4c3897f1306236462f8d83197237041478c1b131e) (ReplayFast.packedGroup 6 0x2fc12084670c1622f426886ff025e022c583806301fa2f743a14187931e151c4aa8a8301a502fe67a8ca3171e0f943b187f10ffa30cc0bb88ad1a1626440d787c30c5a034c50489291b3208b403180bf0dfe061c0e28b07105a11a42b2856302d109764c08991035e2d7416f8b3b05ca17dc2c282d705c2107c53486c9104e0ecc10789e513360cec1a280f5054a0a7c1d2424393221d9440c851b106e02542c3853f0476263c12480d28477277421384eb0edd07c6033898500ad045e0aa877d02a5015e4c881af1836059c3f887c3103236144c68ca31a6a2e844c48cb912962e3c1f283cd0ffa1d8c2d38d0b00ae33d408b830717b220f437f823b1a161f0c67a8ca3131a252c5c783e50ec6169c1838bd9107a1bfc3b288191a6a2e7c47f80fd01560a4c58384af09c611a43558ae903e108ee58e8c33015608be0c380fd1b32090406940fd99462cf461889a1156e3614418898d13c603f40c34117994626444a58b8f07ca1d8c2d3898f1b3625542d58b7d117a26bc37f8bd90729015e6858c1b1322252c5c783e50ec6169c3fe81af16ba1f0c3b28d3505be2cec2fb824905b20b5c17582e1084e107c4c78d9914d22a4c3648057044e08740e781c113e605dc05f806313022abc0558b3d106e27744f1800300da2ec404fc117013d07fe1bf823b10e503f65e08d991a2616ac07e41f18dfa07c20e3c3eb0985042e41e810a830f328c04989e301373614418898d13422adc1108b4b1b5e36c447888bb073606545be847d1782026a07ecaa906a20e2c0c340d593c601b204dc2991a2611e4103406d82f205541d44067931226144c5898d05be33dc6c28ca31a6a059c5d089911676102c0d7894b0f020b5c16c8031139617dc5ae8d0b171e29a44c78d990fe20f9436483cd07661f1c3b181d300aa28544a686770d02254c04d898d1322252c0b383b10b6601540d78b5d13961b241d98c29171e0f941e687630f8e234c3f88d0b1b0a328c69a8ba1106e18643588bf3135e22b40338837104211a403686370c822bb2033cb070526018c5dc883d0dfe0354113882717ba083c2c18bc9067603f44c68daf1b6223041178243116e154c03340fd844226840498c15180a03f40f340d58fe22e3c6c28ca31636071404989a1044236bc6d888c1045e22dc25e85530a89026e4c08b1d0d4e089c4d789e5104e30cc5ee88ad155a083c0ad85830136071c557833b00c62fcc60286a1107a32e45e48c1517621bfc4f180930292088202bc29318662c1c58d80a503fe15dc146805701aa218a07ec1c701f9074e4c68991035e2d744c582df0816272c61483e50ec61f1c0188d99131e2cec16b82d914d2342c67b8d851a6a306c54985a70456089c0c9898116362fcc4d7883718662f64055883d012612dc0e986ff134210a41108b0709c60bfc2438aa28327156c06f8192803f2f0400f82fc84870acc1ad839084772c1c15e8b1c845f26346d78db111720d2430e41d39b0a342c67b81891062263417e80bd0606344c6d78db1156e0e6c45d8b4b134a23c4554823a835b21cc5d08b8f0fe230cc5dc4167930a00540b389888357029428088f31301059e1ee816713820e940d581ad10350516554830b174904866d78db1073222e415c40eb84ba188a010c0210012261407583bb13121b240b7816d1701042e37f8093075102f617e848b017903ae4c6898312fe23640048adf131102fe41e87f100c502f61818037831e0882012cd99044100864c880210012262413c892280432614004898904f2260c121897f0d5600dc4c580bd017e24bc4c683bb102627d44c1898b006e090c0108989017a02fc20a892f131a342c00481d31b323614162876512fe207469a8b050f062f741c3837f135e112c3f88ba1171e0a4c03184890f8612bc67a84d70f3a115c12b86ff15c61bdc418898b0eca04c465c8d0b12fe20743e18cf517ba260c5828bf301d6042c5cf859d163a009431a80e5178e26845e08ab71a262d2c55483e081d7262c4bf8983095e08b205fc98b0eca25fc40e8983095e103c121897f13061aac004898904f202fc4c1870712fd02fe4c683bb102627d205ec22712fe207435584af01a2033c0768463017a051417882a70a022da42878aad0b6e05bc0418515055a161c6014021930a262c004828113121d94157898312fe090c35584af035e00844c683bb0d92204c0b7816d09ba315c369873b01d5008601b8227017e260c4bf86ab131612bc098892f0caa1ba42c9877900421b144f686510cfa09a446e85cf0cd2233c2b98120804300dc11380bf130625fc355898b095e24bc32a85930ef21b4c36289ed004219f42e78669045e215418f424380122b7c4c44037806e2624004816712f100de00483f1131a0eec4c482790262260c4c0897f131612bc3db881d0eca138c409829d0d56090c01b43f192fe1c1c4c143e9870a0f5420043e1878608ee0ca823b08f9082613c83d50411031e4bf881d018d0f5e0db82070672275a198cd1306622adc24a8aa906be2f8c130433d8dfe0cf21d6c189075326841104395967a0cf64758220848725fc2318242867312046c2400b8336002a192c03500150c8e3fe800a8337066c3fe4035806a1ff2121c54b09a9053604d814c8293268418187c3048504b641a872a817b0344096814880ff0cfc05e807e863f)) (q (ReplayFast.packedGroup 6 0x6bc2fb8419083e13ac033884b1946059c5d08023057e306c2d38249197226246cc8d0b19ee360c4f0832d1a6a13ec0a888fd152e221425f829d098216dc3648a93044e087458d8873006a26bc5ec883d167a02f410d83b7155e064c19e40bd9946059c5d082bf0b4e00d443989af17b220f45f981a1017a347c1cf8118834b263c124898b103207c43388903034a057c20941f1932206bc4c7824913161f0c67a8d9b02ce2e84192803510e61fc46518c1b005e169c1e98b8f186605dc5ec8d0b02162f740a641cb910a0962094c6070b2603bc06888f50b3216bc27d88d10bce18fc32585810e81047e3d982ae819326144c881af00ce008c4f0832d02ce1fc46518d3517422d7468580b9131e366c210838504920ff43c0898b19ea1c1c5ee840706aa20643e181f1160e111c09a8b8f07620abc1bf829302ee06ac60d8b1b075605345ec8921107a024c37f89a1156e1254476819508fa0a640db8be31552344c17e82c9023e04641a68129131102e607780d111a216640648991035e059c3038b3b0bee0b5c16c8a691312252436483b106b22a4c11581cd0d0e2e04219881b0de60f7c06a80b90b4103264c5808710321b942e9841b11f902e62358b96811f0f544e74023930a019c4c881af0046033c0648023108626144c881af02ce1fc40338ca31a6a2e841ce8d0b0116262c67b824905be0fe44c7878105ae0b64534898912961b245c788d907660f9458383cd011e28542e18099017103266c1808b0d62262c124898f019228542e181a9013213ec4d140c982ce2e8415f8d3500ce022c4c58cf7132206bc124898f1a161b3c6cc88430fe2328c60d85a70342057c3d983d315262c6c280822b10e600d423689af160e2f6453980c883532a5c05c41a199462e8415f85a70fe22e3c46c83e5160e0f340cd8293135e018c064c0ab021502e60df85b88047019c4688593017206a405c8d8300ce2614685816717420afc5f98991035e23442c987f1194634d4124898f1b321b3c0198cf7019203b437684350d6213ac0a88981163a29243d98873006a2e3c46c81ad17ba26bc58380230e860682064c0b9130a26440d78249131e00cc67b80670ef61b3c6cc8d8302ce2e8415f8bf311a2328c69a82f713da119c14280d51836029428085a713022c6c41b855710e600d44d78bd9107a02f40af8a930456281406486188353262c49788190dca1d9401982130c5a31344c4898f0b62119c305828f03510686456810a82a313ec0e540c9897e25c205ec7f119462e845c788d9035a30cc58380d9085212dc04980bc8173019c46885930172093c0338985132202e40d788d10b2609241fc840b131e1e0416b82d913a229a40648991130a06bc1fc82d905ae29a4124898f00ce102c4e889cb0f020b7c0b380b9171e0f941e688d9160e2d741ce8d0b11a2164c3f88ca31a6a2e8427d89890d920ecc6148151106e1dec468859310321b945c680ed08ce182c4ab83a1094a03542e687ff014a14944b8415199ee023c2e184a5048a16e2064c981014a089c16085a30b861a0425280990b721b8437680c9034221740a88840849f262c49788190eca084c31685b10467119c11941a18a6a06843d842458dda0962047c991035e09246cc82bf033626bc456829300c620f45f98c1b152602ac18e82270326024c58d89a108522adc17e8495011d013640c804c8427262c043868910321b943cf42039032129c3d041a995e6173206ac8d10b260fbc50f85cd0b6e0b02057c57d04060fbc0d6408f91da344c0ca8aa908fa2f8c109408b925e20643728c8680db02642dc40679946022c0b3898d00ce26140f883b118362e845c783e5079a0c8c2d387fd0f8603440778aa3138e361469a8991035e0abc4c08b1b057232e40b38989130a26440d7898d16ba328c045806703e20ec460d8ba1171e0f941e683230b4e1ff43e180d101de2a8c4e38d851a6a342c047828f00da02940578b1b186605dc5ec883d167a06a42db8813149e2a4c33f83b907b608746cc80ab155e03520d4c28f0b32163430387650d7a27d413888db0c9e1dac13786a502da17342848b810e36130a036c28f02ce2e8465189c701a203bc55187c3171e0ec41f283cd1312342c4c881af16ba306c19185a70ffa16343038245054a248458d8c3302ee2f6441e8b3d052216dc4098a4f0582093c33f81a907720f6c1338d9918522fcc5578bdd160e083403642918b3226440d78b5d0c0e1af44fa827106da081413483b3077208a4540408f82ce2e8469a8ca3131a36144c2808b138e03440778aa300ce1f0c0f88b8f07620f941e689891a1620dc4c881af16ba306c19185a70ffa1d9412288190356023c40782a512422c1c58d829302ee2f6441e8b3d052216dc54986c904520ecc1dc8bf301562abc6148bdd041a061403680fd1b32092467a42918b32181c35e89f504e2236c13786a5040a142411582910c090ae6619898f1b3605dc1248bd919ea2f740a68d0b02150abe1d880a5054b089c0d7897d040a16dc4fa42698c0e16342cc82a313ea0a7446d8510845b0a4c1a78b0683e3252c4c4408b80ce1d944c28819131a34d40f880270ce228544a686770d06254c4c48cb91322252c0d782430d4e09740c38cf51946059c5c783e5079a1d8c3f88ba10ffa2c746198177115a26045248d0b0f86) (ReplayFast.packedGroup 6 0x2e043f882a518662f6467a8d0b0fee053450f82fb1b0a1bfc4c086a704f226440d78b5d07760ebc1e783db13360cec3508bb1197208c401240579322206460d80231a6a059c5d08985035e1d9432d8a431022260458e83d3068625f41138873006a2e3c1528bdd02de05b455f8205075626bc3f88c3317022f640a68cf51a160bec3e187f70dfe262465c8a1f0d4203946c28bb11342009644180248047015c033898b01de0a3c385898901fa26244c88985035e015c033898b1032008c62f83b10ba21a9c0c3802300ce262c02b898501de26242e8898114922c740b38ba118be2e3c1f287f103fa0df434c83b10b661d94385870d167232e440c8d35025a02e405f816718be1fc45d08b8f07ca07f43fe802300ce262c02b89890ba22c7461981771302292465c84ef160e018c06840bf8d2e02fc03280cf038d03f64c68087125e1afc48585c3131e2bcc3b2891f0d121a643de803881df26444c280ef1322261402b80671316206401181671742009c3b28a790d96196c583834313022c7410f837f0336292411387b3157e2e3c3f8816b00c6262465c86a101a2263c4aa84210eb903be033898b131a1b944978819004623443b2814081a3328c0b38ba10016066c5c7816b115a20f40338cf5130a015c685898b0f861bfc3f883b1103234d405c81c513161f0c4c881af19ea08ba02bc057132102be4c589d303ea24a4316405780ce262c3b28023130a015c3d981cb07a5015e4c280af0046019c4c587650f86306c40c8cf5194634d40b38ba1171e1fc41be83e5079a1ff419185a701a226146518c1b02ce2e845c783e5079a0c8c2d387fd00ce262c05780330fe206bc0118cb913121d943e1881919ea34d41ea842117ba0ff44d7815717b2015c41e858d0c0e047c685898116361bfc32d8c33051e05345d58a4f01fa2a742e640d19b3202e46c2805701a203bc2cc858d0c0e047c31882a313022c6c41b865b101a30cc68588150e162c1c0bb84f712e22f6435e810b11b6237418b40b9931600cc3b2877b010e24bc2c988d10d1202e44b8823309ad02be0578990822f119c305897b046502be0578ca31836059c5d08b8f07ca1fc40fe83230b4e1ff46cd898f00ce262c3b287c319ea34d40ad81b1130a108408b83fd0b56055c5ee8d0b00ae36144d7811f17b22c6c0e040af80ce262c4c4876502be317c4c68087011625d408c80af130907060858c330299056e4c78ca31836059c5d08b8f07ca1fc40fe83230b4e1ff46cd806713161d943e18cf51a6a26140d7842107fa132c08b85ab1a162f744d78bd902ae361402b810b045a05320abc1af00ce262c21084cb1032008c37288d106aa04d40a0c65b189a047c4c0411780ce262c3b281af131e108426587e5103234d44c68d830d121ef401789ed01aa119c52c862d023e2c6c0f8409b859205045d282250b3901461b8805080cf045c4c88985035e019c02a8023194634d40b38ba1006236640e0840b07f20b7c68589cb0f020b5c16c8b5d082229a44c08b1d104e1ecc4398035041e2e3c03d8323135e2abc3f88c331b0a22b4031883d0392328c5d08b1d10e60c8c4c08991006a26bc456883d0f661fc45c78bdd1492342c02a8d3509de2c1c3a184b7132226040d783f905b20b5c53488270816272c0188d991946262465c825d0d92278c67b83b310be056c0ab809a839320544c48cb906861a9c12e86c9167a1a8467b83b3176230c40ad83ac838326140188991022e019c011898d0b8601ec3d9898109f61f6203dc77b0b862a2c0fb80990b661a644688a97167206a42ae807b102a244c01c8ae70baa136208bc9850062263a03dc0990aba1a6459c85dd0d2500de0aa8149006d019e4c88023194634d40b38ba1183607242058201130a06bc16f80311072342c4e58b5d0bee36643c082d705b22fcc15f8a690b4e2a4c113821d039e07044c08b1b180a20dc4c4876710e620544a586c9121a14042718b8f076627cc5ec8067160e1fc4614819300f620f45ee84b701ee083431a81790892045c0a783310d9e0e0c5cf81d28403263c018898482a30dfc5d08a7302a107264c4899102ce008c4c681c90d9e360c60d8ca31a6a26140d780311b3208041e9815f04361ecc2808a930d92342c4c08b1b0bee0edc41b876710e607040c9881517e624343bb8c050eca2f6467b8bdd1536042a100c98d039226143678d831a6a00cc67b8b8f02ce2e8446c8b0705260f943f881fd183608045ee814c8403059c5d08ca3171e1fc446c8b071836002c2d383e503fa066c149817717b220f40188d990126342c0c4810b0192347c69083110fa6282c0a48cb913c5072e2808a91130107264c7803113090696233828483432c744398ba1043e05463f88bb8815f26243b286e5103224bc0af821113221ecc4c088370fda05444c886e502be25d433f81c9071202ba0a8c98f013f1dec23f89751311025628d809480f701ec182809e825326440d782488233262c3728819125e3134109828f18be162c08882ab131103264c78d990d9e088205ec3d7053102be0af801315e600bc14682870401019e60d80ae80472614033802313c2234469a8991035e03246c1811f13022c6c0d28167130a008c4c8811f130213ec06481af021a03bc0338033131604a405e88fd09d6072c18940bd930a264406480331316)))) (q (q (ReplayFast.packedGroup 6 0x186414e871880ab002c4c4828902ce00bc2d9803513222614059832717320b4c1b5898d148a26042e1859306861adc30c844509fa0ec40fb80bf05ee035c4378066809716cc35b8542806b002c4c7803512b6262201ac9851322263c21081af005e002c2d98699006a262c26589890512264c469843b022e011a01ac98f130a04a2017cc1b130a002c05983d3171e0f940b38ba10fe207f43bb836117b2264401780731636013417d8c3317ba15dc10a81af13120fa46cc898f03ae0a244908bf31a1600d44c58cf50f861bfc0198ab916ba328c5578093134202e46c284831972278c5e08d1318962d2c478819508fa0a640db820702420d9201ac985001602cc4c8802f0aee06bc4c481d705120b4c52283370062160c1e783a4806310144c8402f801626140598991035e24844c4816f02da137403d83e9131e0a84685816d02de059c2db8985001626440d7898907d236644c782890166248460d8ba107a62e3c1f287f103fa0d845ec877700622e644c08b1b131a360c0198c33009a164c46888d90d9e33dc17d8233160e00bc00580b302de05b426e8289148a0cdc19381d7035e00d4025402f99460c740498cb913c600bc1818d13090623b40ca847d053206dc5a58c4b1a3e348435887c900a901ee4c881d7051206bc05989df0aaa101c06282b5133501e64d080c30291015614e88dd04d1012e1d781b9079e160c58b899a806b06e437d403185a20d5a017cb1b13022fcc5e0827700d5009e19781e903be2fbc0cc896d13ca059454640238b26262c46888190dca08cc3f4400b804e002c01889848017008c4c8800b004e00d44c48279005e26140d7807915be13f435b85b3106e075434c8055065e17dc20f841900f60db456b876b07820ed44e181ef009615742f0818b1462144c06d407b806a059c00585b3131e1adc14e80231322009c4c48279005e2b7c27e81d500f6253403e407b80f6263a03cc027130a008c4c48279019200be0178984806b008c013800b130203444c48991152a0294197809d04f20f5401a85b3088219fc18a80890bee0f041da869903aa07bc03c804b083a105c4f280e2813b26444c6825508160eec58f809d15721aec06a82d916cd02760b7816d03f2027206ac991050609fc53483ed0d760d9c2fb40d193122604011802704f2261401780c9931e002c0b385c31322008c01387b303aa047c3bd81f700f62a2c33b807d8b861a642d988d114aa026457585c9046602fc392873d0e6a2a5c03e88f50d961bb438487cb15cd02fe04c81a880cf1b8424b4061971e1092013c98b004e002c01185b30d3226243b2806107be0474033844111a2270c21d87f680cf2624011806107be09e4508898b0066263a030c98b0eca002c4c48023004e1a642d980670882018446889c308761fda033c167001616cc033898f00462624005802715be02fc33b807a817f262c4c7803313161d94011898904f226444c281af001603245ae8b2d01a22ae2033c9810d6e019c0b3800b0b66263c21e898b004e24bc023407d85ee27b43984027931a008c01388831311009e00586990b6626144c8898b035e26343b28b5d00460eec0648027131209e44a586c9165a07bc1e783db017e1adc33b86b30cea1ae44c089e508aa047c40c87f7102a0df4419807d053605a205fc98b130a002c4c689890046059c4c881af01922d743b2898f077602fc13c8b2d0d92252c34c85b3087a03444c084fd048503461ed83cf03e6059c2d9802713ca034406780ed0c32182c3f08aad0c0611bc04280830b3610bc15440d182ce16cc21e81f309ae035441b89dd0982109c0a180d081ab07cc0b385b3004e2ab40428083085e145c5348343000210b402e81830a45034629b85a081930cd41e3830e817f26dc1b640678c160a2a012cb3f03321334012405784ae0f22026cbf317422e3c0d68c3301b1011e026898a806f0404012402f931a043c09d4025808e0b0c604400b804a262401187250e461c2c38e828f15be002c012898900462b7c39287230e3e1c7414783bb1026045c01b806300ae2612005c98d11b2287c3578067005e00cc0058984805f26444c7802f152a264c33f8a69052e131a033c98b010e1d944b884c3022e00dc26b40638612262a01bc58d1369009601289851312002e0b38023131609e402b898d0062263c68586cf132223446c182c51b3207543f88c1b1a6a2e8456f8b8f11b20f9458383cd0336002c149817717b22c845f980ab05f6018c2db816f02da045c25a8bdd10de03dc088873d0dc22ebc56282f70b3a26cc4218b45163606d401b40639836002c59082fb13222b7c5c7898b035e17dc20c841f058a09e40188cf70d760e9c54983cf0782089c0c98c291636018a01bc20d006d018e37f8429019206d4475405793222cec16b82d914d22ae201ac3ed03760032012c991130a06bc012898d0dca24bc40c80230066164c468898f092e108401884850d12060449f826313da00bc06a846b131209e433f84410b6e0a5410b811a804b015c4c28989004a008c13c8991035e1d941dd881902ce220c4a583af1026263c1ef829d035620dc407823b0c32045c11582730d6a14ac136820500ca145a012c991035e1d940118c1b1a6a059c5d08981163a02944be87b3136621cc01a87c312422f740b7816d171e1abc10a8159135e) (q (ReplayFast.packedGroup 6 0x69c029804500d100fe0518b8080331f141e840118016261c02885c30ef62a2c4c4893100aa342c0058987002a1adc58e88731742288c4c4893100de2c1c10f8c1900a21dec2e18a8b011e2fcc0d0800506c22f643b3877708ae32e410d85610b0a08ac01386b90d6633dc01f80e500be06246cc8bdd001601bc5838987002a29241a38d3518321dec2e18a8b011e32e406c8ab70d9e1254476819508fa0a640db8be300e6002c60c8987003207dc199881708860042039c34b0e1a0dda01fccf7001630644c3801517421adc58e887306c22f643b38777144601444c484571a1632e4498806f160e087c3bd85c31516023c5f981a1000a03940c4858503ee1b3c69a86b90d66360c41880b1010201cc6cc8bdd007e328c06b8ccd199e090437387dd0862282c3ac8171124e2294196819c80e7360c68588ed00e60654025847d053206dc5a58ab713422f7418540b1931224c469a8cf7001630644c3801517421adc58e887306c22f643b387771446014422b8d0b197201bc583821f0ef6170c545808f17e6068400280e50312360c41885850d721acc11580db1b06342c2b0800b130e07dc36789311a6a2fcc22180d11b32065c00984b5055a0adc0678ac3199e328c12b89e303f605245e088c9156e344c01680b081b70d2c386837680ab20643b286e5125e0d2c40a86bf085e1e9c101402787b604f200cc2cb1542006412082c512da02346518b4513c60152008c00b183200440258bc1168a278c3308ca306d209e4024802680231b3c6898331002200b41858ba5119207ac651808d04f2012202fc05f05ae12d4484813e81b32684181804b17ba0c2a01fc3d504f200fa06bc9e302922f0455b8d1306a2065423e8299036e0e2c0a2801081ab26f45e040d19b06342c367800b183223b40398195009611f414c81b716962adc4d08bdd0615023e4c3809906ed01865d0806080a32624068898d1a16151c6c280511a6a263c0058c19130e00545d086b7163a21cc1b08bd90ece1ddc5f9808f131633d43e18cb908ae1bfc4188883013e328c5ee8ab7167a25bc4d08c310126006413e408f81a226344c4898f0b0a102c4ef824905ae01d60d98701001e023a034c06901d221fa02cc5850ac2263c2108249036621ac38084b501d6091c079805913be2b9417982ef099a06f4176807506ea07b429c82e881a3002c4c381f700a234d44c789891b36306400a8ba10d6e2c74439836117b21d9c3bb86b90d66288c6858cb908ae03444c4898f0112002c60c8987002a2e8435b8b1d10e60d845ec87670eee115c65c8d0b00a234d44c7898907aa366c51183b114aa025c02684ad08ce31145e386b102f201e467b808b11fe29640aa8149156e1254476819508fa0a640db8b4b17c6360c5548d13028e2e9465183bb04f20eba068c98b19ea0e4c38387c30eca1b9449787dd160e1bfc59a8519043e1ef43dd827b05aa154446480ab0aba027422c8ca280df261c39c87f90e1a01ba044c3d5049221ac23d4079978e0e0402580791a262adc554808880bf017c18d8a130e01033e13a8909041100de651803703cd01464c7898907aa108400589870d721acc51186b704560a2419f80a7005220bc55f898b00a21d944c681f707261b944978b350a3209ec464895b0ab9032e59389f6819308d41a0409d81260272062c0ed019e260407f849b01ea08ac21c40c388a2013c25a409d93c626845e08ab71a260272059cab7013d01f61e1807c813f263c6cd85ab013d02964d080a4805f2c9c017409d955202ca035c8ed1896027202ac06b00a902f655b80b1955202c202acbf7156e125402a8339066102c61c580b08173254c09640b3892a2f8c058c35f00f9029655b809f91da02765a5807d832a01f2044c49517c623c40ca80bd08f90036007800c80fb06dc14c847c80f7261c27e86b70b661a64084861902560ebc5cf807b17190096524800b130e005460c843717ba05d41a38025168901ee1ef810d062501564d08ab7169601544788d13032a2f04229801904820a641c681b680eb13fc27780dc80e7342c6c1898d0606344c55b805582e62d2c6d783cb04c1012e5e382fd174e2f0201ac0750106032a018c60b07b2045a017c2811571002e0b38991130a012c3d98989129600d4017800b02be0a24167898d0062262c37289811316146c4c6892f0b861dec27e87651032027c35f890b074a116c1ef82b10c5900c60058289035e0844059815f041608a410e82d3148a0cdc01881d8809700d44c28991035e00bc00580b30b66262414481d700aa262c03983b100662d74062807d067e089c3b2881900960b7416d8a690e8a070c51b811713ca18b43f480b9082a095c36f86d90c3a2e7c611842d0162021402e84dd085e060c4f5404b801602cc4c4828900aa262c03e833f103226440178985006a00cc3b28227018a06bc5ae81670762075c34c85b30182283403d8c570656040c3f2862d0096045c29f8c23085a234c2c3808501060174128842f0306258a03ec02f130a01544c5803513220ec44c0807d0eea20dc0b385b30d6e18640d78819047501f602a802f130a00d40b383b10b66260435b861918ae011a039c0551316002c4c4828902ce00bc2d98035130a26440d7807d0f6e2ae43b2816f02da0ca426e8981141a01ca03ec055131600cc01a40738d6e) (ReplayFast.packedGroup 6 0x18451187c10a66232c458823703d60bda030c4c3047e28aa02bc98d06c6015c4294035931632e469a87c319ea03944cf898b197234d43b287c319ea1ae43598b4b0786065423e8299036e081c6d78db11182275c45b853315521f7427884c31a261c7406a402781460ef4013842100860a1c435881b071229fc5ae83fd0106133c1a1849b150e101c556813905d20b1c4f24029804e0a2419f80a70052044c065847b093631244ef83cf064200d42018b5b07c6279410c824b00c20ba200fccf50d6e2c745f989e3003e2f741a3406b809226341158989004e002c4c386b705120cfc05380290226032c23d89f7093631241e78321006a242412582e913be100c5ad89e5043201860ed81a2801f00444c587c319ea002c4c380150d6e2c743b38c1910e61ddc5d0836117b2013417d86ff00a21a640248d85131a1d944c48bf30d721acc511800f129a019426180610022262c3b2800b130e005435c86b30d32288c007894d00ca130c12b8a150f8633d435b8b1d0ece3064439877717420d845ec804d05f61bfc02883b1009236144c68819131208ac19f80a700521fcc24d85171762021403f8a6d00e6041c6cc879900d5018669a8831197203944d08ab700c21d9440c8daf1b62230415988b709e2141c38783eb0a2e058c422406186a2065423e8299036e2d2c1c58d991552220c6898ca317ba278c030801e801f00444c587c319ea002c4c380150d6e2c743b38c1910e61ddc5d0836117b2013417d86ff0d320ec4024898d1b0a1d9440c89890d721acc511837d00ca130c12b80751b3216ac02280a9001e01ca03ac01113160df43e18cf50016261c00a86b7163a1d9c60c88730eee2e841b08bd9009a0bec37f8051009226344c48a2300ea00444c587650016261c00a86b90d661a64511837d00ca130c36c87c319ea1adc58e8767183221cc3bb8ba106c22f6402682fb0dfe01246c2898d131208ac19f80a70052126c5d8806b1032002c4c384ef095e2e2c41688e7020e08e203acd3500de015465c84ad01ca012c19840458f8634d40378831197212b4072804b008901ce1ea8289019a2eac380811701a501ae256806b1972012a035cd1300d6268465c80e480d7120c03540498022262c3b2881900a2002c4c380150d721acc51185c30ef607dc1c9808701161b944978a8b0b721afc038851908b61ef413d84d711b623242cc8601022a0a12008cd0b131201242b08011131a00fa02ac8c10016261c35c86b30d6e08ac29980748093002c60c8987002a2e8435b8b1d10e60d845ec87670eee2624498804908ae32e43e18011131a102c6c28d350b0a014435c86b3144608ac0268699188a015450a894d13be019416b82e700e61d944c6800b130e36bc6d888c111720e6445b839b0a0e187427884cd0a2e06fc04286bf155a0c3453f407380e60b9c0058c19130e00545d086b7163a21cc1b08bd9131232e40268c4500a200444c6840b0d721acc5118091001a328c4f18155011e24e43ee407380e6014a02ac989126234d40088d8500921f0c0058c19130e00545d086b7163a21cc1b08bd91972013462287670eee115c02a883100a21a643f88b8f131a16145f986b90d66288c1158a4900de0df458384ad00ca2f1c03a808d1342014c55b8d9906a200e40ca8ca308fa0a640db838b1552344c0a78ba504822f7404d409185ce0b5c4c6840b0e0213ac04789e319460eec13c80c31571023e4c38699076226340468155095a333466782410dce2df447f87dd077e1d64496839b033902360aa8ba702a501d63b28daf1b6223041cc88b70736141c26685270a2e13fc0484049802226344c48cf700ea158401f403d931a0ef4205832f04f209542288b4300920be425a803c80f326346c289311a6a002c60c8d1f1a420c443e98383197203940c4883111da065423e8299036e2d2c55b830300962f741854075802226342058d85131224c42c28051001630644c3801517421adc58e887306c22f643b3877717e61ae43598a230762013434c82fb0026277c16b806900e7366403a824880d3002c4c3801517422c745c78c33076234d460c801919723114072805317ba0482022c9a11a2602f201cc3d5131a00341dd8451152a2aac41f4019836a1bfc65c80788027347c69086b10f921f4408b846711ae05a2008cd0b0016261c008866d00a2170c4c486b90d66288c0098cf70032158401f8032803324bc372876503ee026403282030b71004e0058987002219b4028801503ee1b3c4c489311a6a08ac0138c1917421adc58e887306c22f643b3877717e61ae43598a230026158410d80891b3200fc6c1802d008a32e422b86ff106223b40ca847d053206dc5a58ab7134200dc5ee896e8027261c2e1877b151607dc60c8ba10d6e2c74439836117b21d9c3bb86b314460ec40268a55012e02fc25688d105f6119c01c81b50aba23d435886ed0bba175430686ff197201e46cc8013114205c43a9801880ab0614528817880a7268455b8b4b036e0a6423e81dd11da20c40c78a51032100de0058c19130e00545d08b1d10e60d845ec80050afa087c60281e90cae2c1c0f288d10b260dbc61880b50c1e00dc59e40458d9e0bec37f8cb910620394052402d9a3e3484188855b01be00b43e487cd0fa61f441b488db114623240f582f713ca266c046832d0c26))) (q (q (ReplayFast.packedGroup 6 0x6469a8d0b001a086c007800b130e00545d08c19131215840018a15129a254c01f8089131a360c4c78d990b861b3c3bd80070d36067c5f981b10c562ce42fb86bf0812116c20f8cb9163a006c3b388730eee0d845ec845717ba25bc00f803319ed007e0058c19130e00545d08b1d10e60d845ec86ff106223b400f4007801a2624001800b130e02244c78561007e26343bd86cf1b32360c4a9894d142a006469a8d0b043600545d08c19160e1e0c1bf8007068620dc3f5821f1972005c0118b3917e61ddc1b0845b03422f640028457188a006c02980e5006633da011c0030016261c50a800f1235007e0ca847d053206dc5a58ab7134200dc072401b805a1ac432e8599115218442ff4017846a1312003c00b130e0054583837f0f0600344c480030112263c2b08585007e26343bd86cf0b8636646c18953129a285400c8d351a16086c5d08c19004606c43158b390bee1ddc1b08017083e10645ec8cf7003e002c60c8987002a2c1c1bf8ba106c22f643c187770d9e0f14651883d000e1bfc41888ed032a11f414c81b716962adc4d0801b0125007e364815d103611ec1e7801f003632e422b80348047002c4c38003142a003c48d401f8ab62464016401b8016261c00a837f17420d4c27d821e800f156c003802c802f1d9463640038b0a00344c485610032003c005898700de167c29684ff0a06141400d8013131a102c0018343150e005c0d88b390002074448481270bde0494129862505d20b8c24d81cd07f5005e005800f111d000e0058987001a26242b08585001e167c00d80150a061414009898d00be36642058ba10a5a00640378b07043e1d541bf8b1d1a6a342c5248c191972007c0d8862916722fcc1b08a970d7e0004377815117b21b2c00b81d11212001422b88190bde049467b803d04ae094c21880e51946096c403818900f2000c2bc809c803f002c007888e803726240058987003201bc0068058803324c44c440138b8616e2006c00b130e00542d9800f0d32067c314862b0d7e06c45d08877076230646858989001a262c67a88190eca008c4c68d85002202e400d800b130e005460c8ba110ee16cc0078699033e06c4314862b0d7e342c4c4800d002202e44c583b105120cfc0538013142a25343f980190db21d8427d898b1032002c4c386290c561afc34c85b30762116c482846100c6011c26b805d1252191407a857f07ce052c08387291089004e4c587651032261c2d98699033e18a41d8859f06fa2a2c36c801280371b2c00f8a15129a006c15d86d90986018c00c87bd017609e409b84d0803f002c4c38015183216cc34c819f0c5218ac35f818d163a01343e18ba1171e0f943f881fd06c22f6443b881908ae1bfc3b286cb0686167c02284ff15160094346401b9316206422d846100c6011c12b841512522b9c00d401993161d9440c80138986018c032853f0c1600c431d812f0d8d00462d983b113161d940118d85131a1f0c40c8cf517422e3c1f287f103fa0d845ec898f002234d40c68cb908ae2c7437f804d106203944d08ab7013d00461ea828901a62eac08b400d801e002c4c385b30d32067c3158629036200440068781167500360058987002a2e842d9800f0d32067c0d886290c5626244988011081634d468586bf18322e3c1f287f103fa0d845ec88770762007c05c8013003228544a689df049213ac6cc806d1b0a012467b8819031a31b417a8cb908ae2c74419804d188a003431586290d3216cc6d78db111820acc45c88b70c1218740a5801b0c8a118462d400d80a6014425684690f32006c0f0808f0122278c0068ca28033007c0058987002a16cc0078699033e18ac314859f0a0a16e46c28ba110ee30645c783e50fe207f41b08bd9131224c40378a4917e60e5c07d82fb095a06d454584ff076202e400981b1002234d42c28d0b0d7e006467b881906fa1b6434686cb19720d0c4198bc7011a00940298d990072221c43d8889111a26a430185c10e2a09ac13d8ae7125a0de431e87a08033002c4c380150b66003c34c819f174221dc60c8b8f07ca1fc40fe836117b22624498806f14922fcc1cb80fb05f612b41d880b9002606c469a8d0b003209246cc4051978e0232024c00b130e00542d98699033e18a4315806d1b0a0ec405c80131a6a342c35f8c1917422e3c1f287f103fa0d845ec887700920af427d88370c3232e422b8b070576147c14984bd06a62a8c01a40498016261c00a8c1917422e3c1f287f103fa0d845ec8bf310ee2c7402682fb00d100d662280e500a500965438db103c62ec443a80c480271ac4009853f0c1618ec268812f0d81007e00589870b66003c34c819f036209244c74011930e263404c85b90492263a007cd0b0092263400789890016261c35b822b002225343368949005200d2008c00b130e005402889890022262c024898d001e01ac69a87c318322e8435b8b1d10e60d845ec8cb919ea288c0378b07043e29245f981a1000a03944d08ab71b0a1d9c3bb84570dfe20c41be805506a2065423e8299036e2d2c1c58d991552344c025801f194609e44c68bf3142e009201acd3500923614008898b0f8633d40058c19130e00545d086b7163a21cc1b08bd90ece1ddc22b86ff106226341de876510322624028822b0fe205d40bd80271b3200d4055821f160e12bc2348ae900ae) (ReplayFast.packedGroup 6 0x1e5434580050c5218ac4c0806f0012116413c86f905a6002c35f800f049a097c2f985ed09d62bea007c13112fe2b742dc400d92fe13bc34d800d131612bc588400d804226444bf8003130a002413c80070c5200440024003800600844c3400392fe000c2548009001e1f0440e8765054e004c0018131142a25fc0078765037e1f0400685c306021b7406382ba80271cf43ce400f800604c450a898b001a170c4bf869b095204c44108b750351000e0018021130e25fc34d898b095e28545884003801e000c006400f8042261a006c009132209e400289848007000c2d9800d12fe1a6c238400d9322003c0048985026223d413c86f9078a0bdc1d38161096a21bc00780091322261400681d500cd003e4bf86ab0042261c50a800f131612bc588401182620074036400f930a25fc4c8800904f22364002400b85a6039a002c009131a0eec55c825508160d74027813a800703b446881a480032614009800f0362005c3b289890016261c00a85b3103218a431586bf00062c6c439876718321ddc4c084fd0d6e20dc04a83891732342c008800101960ec430c823a8003002c4c38c19002a000c4c08989001e06c43148b1b10e61d9c3bb862b0d7e005c27e809500262e6468580110eca277c00c81b1141a002c4c384fd0c52025441b85b30a5a254c4a68819144a000436c851f0d1e03c41e480850f7600141d180a3015a0f8a00cc4fb167100464c7895b0021005e009800f036226240018981131633dc5cc800b130e1adc59d85f7049200343c08427131e366402440138016261c00a80031312003c009898d125e1b9440c81f70c5218ac35f8a25130213f435b88370eca0254020838912a619ec00b8629130213f404a83f70066263a00bc39300e203c43dd800512b6263c2dc81110aea11cc464826507b1004e00189811316002c4c3898d001e18a431581b10492263c27d85b8801f002c4c3800313021adc27e891a801b25240b0803e800f08f44c3400595d616b43eb80ba8007002c4c385b30016261c0078005142a000c386870b0ec1000e0058987001e00340018013131a001c4c48005014625244a68a151316006405c83bd0eca2064365818d0686005c58384af15d2006c0058987002a1e6405d810709a2017409780f509ae028421f881b075d006e2618b5504ae05ec5a940178026000c4c5800d131a002c4c38007131200143b2801f129228541de817b004a000c4c587c30016261c00c818d163a0054007800d00262634003898919ea34d440c8765017200144a686cb1066008c0ff801f18322e8410f80ab0686342c6c287670eee0d845ec84570dfe20c465c80e513422adc0518a150f7e1f042d684d100ba00a40068013131a002c4c3800f0006001c4c48005129205ec0ba801f0362262c40c80190eca1b2c1a18017031a028c50a83bd07aa010c013805b050e26ec53f80f90036133459c832d08b6034a014cd9916960f0c0ca847d053206dc1c18aa3010203fc56980f91672000453f40258986095c36c86df16a6214c59c87e51456116c4f6863d0c860bdc2cc8122803f002c4c3800f000a285448d40058016261c00780050b3e14143858b39111d001600589870006262c40c80190eca1b2c1a1801f1b3217440378b070eaa292400a8ba1163a29cc439800f0b3e141427f8007002626340068989197234d46c287c319ea3064685888f16722fcc1b0868d03422f64002845701ca1bfc4d08831156e2d2c012807c8047271c057401f8016261c0078989003201bc2cf84ff0a0a10840058987001a1584009898d077a000c4c58819001e04d44a480a301921164021828710d6206c1b98b5d07fa00ac203888f02fe05f40ba8b3901c21b644f289a9059a0dea00dca87131a262c3b288190016261c00a868d0db2223444384c3007617ec30187c10f7a03d40998615093a040c07f810505d201dc1638b5a8033002c4c38015001a000c009898d000e26241de898b0eca029c144833f003211ec0608017079e0c844ef8b5b044601ec01440078016261c001898b003632e469a8013131a26244aa8547099a342c4c783d5001a0ef46c287650f8633d400a8ba118320ebc22c813501460a1c1c48ca303fe063453f8bdd06861ff41d589af01ea2f6414f883d167a333437f8c311342001a00dc98f1312256c00640139a16002c4c385b30006262c3b286e509861eec3da80870726002c4c381f71032003c00a801b0172170c3bd80130d7e2a2c22d806311ea166430986030bfe236c32e899c8037002c60c8987002a2e840018707160e066c1bf898b17ba26bc5ec83ab13120e4c0fb87c319ea0034524898f1b3610841ea895b1a6a32e422b86ff0036254c064847b08b20a3c4358ca3031a0ff458e821f016e03944f189a1156e12540118d8306722d742038c610139006e001898b0f8633d40058987002a00343b287b50dca130c4c4898f12b62e843838b0703360dfc60c8bdd075626bc5ec84570dfe32e469a8d9b0f7a29242e88b1d043e02dc07289a1156e125400d839d0a8e280400f804b1a6a1f0c198401b9b0634d43e189a1156e2d2c47887bd032a11f414c801b036d008e5a588f1032a11f414c81b7040e36bc6d889e113ae0e3c1f9401f98322d145f9834680372344142846714b1006618c80ca8007002c4c385b30005001e41880b28007)) (q (ReplayFast.packedGroup 1 0x13bc001899100120084003800b131a308438586d914f2289c0178422801725fc3838005930a16cc0068021000625fc34d84ef13222d8c0048279000e) (ReplayFast.packedGroup 0 0x264400180011305000e4c18989000600844c34003800a262c3b2800d12fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400088060000040a0000000000004000804004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400088060000040a0000000000004000804004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400088060000040a0000000000004000804004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 98, 107, 122, 173, 175, 182, 205, 206, 215, 219, 234, 242] 0x40400088060000040a0000000000004000804004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
