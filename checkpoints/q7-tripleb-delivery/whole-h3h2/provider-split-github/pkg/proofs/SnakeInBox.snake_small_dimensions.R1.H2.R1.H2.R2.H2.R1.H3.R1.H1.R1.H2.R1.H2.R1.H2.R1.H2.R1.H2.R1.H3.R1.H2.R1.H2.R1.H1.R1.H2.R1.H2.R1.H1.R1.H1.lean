import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a472865)) (.fork (leaf 0xee1d439833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba56d236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f821) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf25dd256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfadee25c)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xce595242)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe618c29833) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x112a23)) (.fork (leaf 0x1be2844f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12d82a)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10b139) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3945686d)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63d479873)) (.fork (leaf 0x11518d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4b857)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda19416825)) (.fork (leaf 0x10d1ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xda1ac3284d) (leaf 0x134838))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdd5b3364)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124898)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb8569236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf05d9256)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239464869)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1101a7) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39452865)) (.fork (leaf 0xea1cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xcf597242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdcdb2362)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc05792f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf75e725a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12b826)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3345686d)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xcd593242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1c62ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de39c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12789e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45582d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd159b244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1da1b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x73066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646a859)) (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd85a9248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb956b236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1171a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xff5f73ec)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239452865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x109147) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a899)) (.fork (leaf 0xd618c2582b) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844f821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10a163) (leaf 0x12c828)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2b45582d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd259d338)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202384688a1)) (.fork (leaf 0xe21b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfb5ef25c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xced96242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5a034)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12d8aa)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639471863)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043c841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x121892)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12781e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f43a85d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1d21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1161ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12689c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf8dea25a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10c169) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd7da8248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb8d6a236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3946686d)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c1081f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x122814)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x129822)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b8a6)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfedf625e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcdd94242)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf5de4258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x110197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b724c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e8ac)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd8daa248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f478881)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xffdf825e)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ae4e881ab143e0692171c61105c317642e742df93be1114528844885bb11144ef41419c7a050471f42db945a084a16ccd77066635e216bc1310e662012166c97712fe0a02165c94b1502254203ec07d139d0b1e6a48d5e858736f409f8dbe8557397c15542b78e72276a15ac3af09310ace524849e85631a444ea428d851a39a2155c28d1ccd0a8e15189d8854b12b4250426384c61cf44ed42a385f628dc17e42979c0e106c70442919ca612d472a428f8f122a3c3c3428d9cc6050c73242858faa0a12145c6e915021bba144c97f13d90a1e5258356850b1f4c09141ab83562742141c9d50d2229fc34442818f5a1ebc4f6427f92ea25f44f641fd98b207f462d4271920a243413889da84ef1ce44ad8888842b08544eb40f181e22762108c21113ad09ce2078a3b082109c61cd844a84df04c412d87430f4d0196032855713b109b64e8812f08de063a135c9d5130a1a1a134c1390c9e175c2e74267825e1022132c331065a04920d2c1a513a10986357825b8f621eac09842578a461ec43c64255873a128a129c3af09961262127c82f049d094616e82df024103c60788801049f20cc098424d899a1262124c7c50f92048a078c9d90ffa03c44004247858e0b0c090424580be03220d0c29d0341090616682cb024108fe7428e948323064465f423b832232f211bc191197508ce0c88cb8845f064465b415382a62f3a111c1531799083e0a98bca83ff054c5e441fb82a62f1a0b1c163178107e60b18bbe83eb058c5de41ed82c62eea0f3c163177105d60ba8ba283bf05d45d041dd82ea2e7a0e5c175173907260ba8b9a838f066c5a041c583362cfa0e1c19b167907060cd8b3a837f063458f419383262c3a0dec193161906560ca8b00833f065457f417d95e2067c0be8ae28377067c56f41b993961d520d6c9cb0bed06861b38356833b0b4c09041978b7616f44f641919966000465a418f834227420c4c05f00b101f62b5807d13a905d65cb81391731058e5da8bb70267274409989dc82bf2e9450d8ba682b7058c4e84153978604f45e2400b80162df45b5400b835a057c0cd8b4303322cd40cb8b2503262c540c8815b02ea06240c7815300163a4c7488aa48017002c559415382a62b020c7c18f159506260c48ad882eb05d4574415b82b62be20c8c191160d057e0cd8199031a064c0ca8b5716b22d1c5a08b3116662ca45908b0f160206740be815f15c22b8c56e8ad101162b3a0cecaf115da06720d6cb5b16d1067e0cf8acd026a2b3a0cfc15f15a106762ca89ce83372cdc09d8b38833306340cb8b22831b06640cd818d02fa057c5798af515da2b845718add15a20224567419b832a2c0a0ccc1931621065e0cb819503222c120cbc1931625065657d800315f9064e5848137161506460ad818d15ed056e0ba815b15cd05d60c4817515ad06260c781891591063e0c781911d223a3c551419180162ac20c7c153157d06360ad817d15c9056e0ba815b15a905d60c48175158d06260c4818d1d1e3a34550418d80162aba0c4c153157905f60ad815f15a5056e0ba815b158905d60ba817d1d1a3a2c54f417d80162ab20bac1531575057e0ad8ac302be05d47448e87153505d60058aa882bf054c55b415b82b6057c7458e891539057e0058aaa82b72ae40a9c9c91569002e4e28aa68013002452f800a829f002452e800a8287002452d800a8283002452c800a827f0024527800a800f002451a800a800b00144fe8006827b00144fd8006827700144fc8006800700144fb8006800300044fa8002827300044f98002826f00044f88002826b00044f780028263272c4e389e8824b27244e289e68247271c4e589e4824327144e489e2823f002c4df8008823b002c4de8008823326cc0054117935a002a089c9a7001504464c9800a821b2484005410b923a002a084c91b0015041e431800a820b1d9c00341038eca001a07ac763000d03ce3b0800681e31d7c00340ef8eba001a076c725000503ae390800281d31c7c00140e78e36000a072c7150015038e306800681c3182400340df8c0a001a06ec603000d036e2ff800681b3172c00140d78b92000a06ac5c50005034e2c18006818b160400340c38afe001a060c57d000d02fe2bd8006817b15e400340bb8aee001a05bc575000d02c62b98006815f15c400340ad8a96000a055c545000d02a62a180068137150400340998a7a001a04bc53b000d025629c8006812714d4003408f8a2e000a046c5130005022e28880028113143c0014087800e14340024085800e142c0024083800e14240024081800e141c002407f800e1414002407b800e140c0024079800614040004075800613fc0004073800613ec000406f89ce0022036c4e50011019e270800880c31374004405d872a002202bc29100090156146800480a70a240024051850e0012027c2850009013612b8000809705040024049827e0012023c139000901160848000808704140004041811a001201fc08b000900f604480048077021c00240378106001201ac081000900ce03f800480630154000402d80a20002014c04d0001008e025800080430114002401f8086001200ec03f0009006e0028021000d0066002801f000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb0c6e14233846608dc1cc8cde846f0efc6764233875633ea107c20f04660e6466e4233877e33aa107c3ab19f107fe0ff820f0732336a107c3bf19d107fe1d58cf683eb07d40ff839919b107fe1df8ce683eb0eac67a4191832207d41f08ca283eb0f0465841ed847607b41f08ca083db0f0465741cb846e072c1f08c9e83970f0465641c1846607041f08c9c83830f0465541bd837a083c0ca8bad03e906f60ac8bd8837706ec0ff81ed03962eaa0ddc15917ad067e0e08391073a06f40cf81bb078512ce2f289d2896300bc4e643b5876a2772257ce33079638d2254c8710bb6193c22e44a590b2273a087c13902ba04a408744a193ae05540cd43ef86d60fba24fc36b13b2256c1f7433b86b60cea170c13905c103a609b805f057e0162073c0e901cd12764f0895d10de2522129c25313c109ae13589de864b0c8c51d832485cb00d40208320842f275c1728a27042d126e4e9867514ca19ca24cc4a113c10a2e14589d6812304ec048449789322782249c4a113c1102620489dc89231a3c4ea448d8d162752245c67113a5121e33789d2890b1a344ea44838d12275217bc2f713b11206000872688ff222c4ed414f829e13ba066c0cd139911f637589d688ef1b9c4eb447382761612238c7ff13b106b609981ac84b3000412c446b90022762234c13f10c9119e09c810e85f30be44ec42fb85f6276217fc2ff13b10bf617e89d888cb04dc02c40c7818e2732068c0d11399032606489cc8197032c4e640cf819e2732012c1350049069e0d389d085270014149440b88162772209c41313b9104620889dc881f103c4ee41a383462742226c44d13bd111e22389de889311244ef44638266272c2fa445d8272173a0f9c1f313a907c60f889d483ef07dc4ea444f889e277a22cc88d13b5115e44789da88a722444ed444b829e26aa222c94b13c1110e4a789e08883251c4f044378dda275a21ac66d13a510ce44389da886325444f0442f929a2782216c94913c1107e24d89e0843308644eb441d8b5e273a20cc1370a99105e2d989ce882b16a44e7440d8b62273a203c5ab139d10162d689ce88071ba44eb44018dca275a004c00909e1077620e842313d5070e4ea8697050506560ee81c3171a2d6c4e68b6b16e22d7c0ca8b45014e2d1a0e1c1c316d505d64ee84d513ba04bc0ba427784ee276a1d3c3a702410ff622689de87870f0c57741c383862dd2148c2911cb10fee1488e56873b0e7458d439187222caa1fac9d90e7221343fe43f393a615541f8c9d30d3219c21f7c9d906e21ce440243ed98b21a7462d43eb9aee20d46bc43e998b21a8c62d43e78f1e00bc4e643e5800a04921f0cc99037e325a1eecc6718d2316462d8c4d146231121edcd250f66349a1ecc07d00ee0f5634389d4879b0d54507835e879711c44ee43c9825e10421e3c533139d0f16237826a8717104451d840e86a31554426832f84b60e2c09841a983522742195c2b906b509ae2268a3f088908e6418882d13d907164ea856904d506fe0df870d139d06fe4eb823913aa1c444e7419b93ae0884172419983b60764090418d8ad216a20bac47906a1058e09a851a82bf274c33a8a730ce1054e4e9895d0bb619b205cc32f065627aa005c15f078a054c0b18193176605d40e281bf001606340cc819b17262e545ad83c7168a2e0458b80b913990f1e58f8b33078e2d1c5c18b290b16273a1e3cb41165e2cfc5aa8b6516d62de20dfc1bf169e2d6c5b141c596b607145b28b7b00162e521e2c15917b9057e5f78bed078a057c5ef43c583262ebc0fc822303bf05645ed419383be0f140e18b7b032607145b343c59722070c5ba8b6a8387064c5ad8b62832b05f45a5419382fa06fc5a8417d83860f141e38193032a0f0c0be43c7873a2c721e2c39116590f0e4e78aeb0a662bb21e0cca5000e329a1dfcce1000a338a1d5ccef0ede33c21d4c9cf1b5e21646d8435d86ba276c71589071c510d7671483191c550a461488e55069e394a148c9db052239541ae8e5285230a444f043a19cea053c73b41c79cfa002473f41c5837e2d540e3839103322cc20dfc1c507420e740df43a187222cba1cecb1713a62c6403289cc82b32f445e9815913bd0e6666a89dd04fa334a0f7c1ef13a90e5e4e9895d072b178c3364393824e06bc0d44391964e01f4594438f9a3e34cc69a8d251a4e34645218d10871b27844ae8643129d0e2e39987908713212c42489ec870f0d7449284a0870b1a6434b825a87071ea43d180ef0a5e04c21bec67313a50dee70384211c1102ee4e780bb018a16aa1b4c3630d620a021b3c66b13a50d8e35986b704b50b3e4f089471522253a0cec2cf03390d76257834f13b50d4e24e89e086a309ec204415b82b618544eb434f92de274a050c09d014204821a6c3bd0776048219fc45508be27aa19dc859139d0cde3e087c3026102c64e785ad016216a2109c213043628cc37843358ffa2762199c4ad0746128a193c88913b50c76420884702610c6622e89de862b104c50f840c840b31641028c5a8523394c72a829112c22762187ce5b09ae3972186c9d70e0e195c37540e78f26039c3c6430b943a069a184c6a913d90c066058c2085eb157434642f194c616ca177c9df075e11b416e42eb900a2762152c39d05490ba64ef83af05cf11bc16e428992ee0a22172c21313ad)) (q (ReplayFast.packedGroup 6 0x173622e81228b9703841be45c993b2155405d84708b8f1d0c41545c58d3627b22decd6f1b09016e02d8464869f277c153834e8b77058410845b388da113a14fc039004d026604c8093080d0a66052836d06ae0a7c14c81988b63096c09887430f5116be1b583568b5b1cd43c645ab8bb6048a2d4c5191bae16946f485a79bfe384a2d2c4eb09d20a3427681df0556088a0e5cc4d0395168e34c81308b4312cc0c3459f86b629041ab459d986e31322cdc78b15061e322ccc9df08de162a2cbc6990909036e06d849a8ac31a642b084848b2b02941b5835a8b270c9c07084528b23147c0b142d781c6037c248424f8e72026e3c4809b0f2103c64ec80f1049e155416b434f869e277a2c6c5650831162e4ef816105b90d3e0b0847505b907964b8834f13b102fe21a80bf06f9078e0f181e5031d16164ec896d07e9028e04f80a30241160e37a856d0de116060eb81d50a6915fe2f088fb086515f60e885488af701f420a4579939a00ac07e80ca8aef060450c81868aeb052c173452984b61a9429440ff820203fc4f54573880229dc23e415182a204822b8c07d082915be395873f090115b63098611024515ae29081628acf04ac233447b93ba04bc26a81750f4e1e8c13e847b0811156e4ed896d0e7211fa2abc9db08a6115c39a85e1026103ce22b80f3064d15461c2825b0a9b1784243454b8e5e12022a4c0a509690e9e1da839b075e276c4ae842c874b274412c826c861706fc11a847c834b274418581a484bb0e941d342598462090c4f5414984ba0962013c0270146052401242a5854a27822a3c4770de2074438389d48a8b075c0ea81208a87097c12c4541835e06cc132453f844208ac23e41298252119a1dbc3b9076e048229ec1870a7706bc0d981248a7312b425144b5846a08840a3821a862b0c544ee434f869e12d44ed45378b0e10621bbc377109a276229ac2ad055e0482299c86f10e2048a296c64313a514a6140869f04b5149e43784e58e921202271cd851b0e0b646b58d4d1aad07fe4e680d11406032a0e5c4b909f23194261819118f2072c1d584ff18a207fc68384c50a0e319c1e08d31098e0b1c63e8d451ab207b41078d091a3a34cc6a38d5b0a1a35c42898d850a2a365c28c823b09d6375c1468de903f237fc0e38e13055613a427644e1939a03e403180cc89bf382c1ce44dd9bc237f226dcde11bed08de6e88da5046d13666be8d9089a7354c6b644d19aa6359a263cd2b1a8113166808d148783340468d41ff878207fa1d5c3c10755130e62f8c74897f317c63d44bd83f6312225ccc33189112de6198c4e83cf079c61043a997c62ff20acc15917ed0e665f18bf6845f08bc70684e51be908be11784e51bf108be1cc822f09c6374a1ccc3a91bc508be117823709c2369a117c1f509be364a0fac1c109ba35fa0e0c1c109b635a20e0c1c109b235520e0c1c109a6350a0e0c1c109a234b20e0c1c1098e345a0e0c399038207d41178cc887330e6468141c1896e07042628c8c896f09c42618c7684e3090425f8c60848307ec25e8c4a83f707ec25c8c3483f7079c25b8c2283cf07240fd8c0c839305640f38bf8831304dc0088241031105660e4815917c9027613889de80b304dc04e805f039e0162171c13910e2197417143a18e2617f21aec991131d0a464c885fa8497268c3ab4209934617e20ddc24b041105f60be8b7103760e845c441c982fa07241ae8b728283050414844ef828213ba275c4eb09dd14967028e188a3b380c70c451b9c0a385a28cce031c2d145e6ec8dee8a2b37646f645139b360e42288cd751b15143e6b98d8a8a1b35d46c4450b9ae63622284cd491ac1141e6908d368a0b348c69b45039a4234e2280cd231a7113fe1198d0c832332040c844fd9906064227dcc5718d513e662a8c6a89ef315c63644f5985230fa005c00b183113ce0058c1682fb13cc0be8b4c89e72d245b041c79cda071a111ce6b038d07e67368e7083bf39ac7384193832630020dec19317fd002e0c9800b180506560de8be6832713cc0ef822303f206540c98bb089e706f45f544f1837a2fa20e3ce6f038d0a36730828c8523394414844ef9c9e0a421fdce4d07f513b672583fa8283389c0a044eb9c4a05021e1ce23078513a671083c2873b387c1ce44e79c3a0e72272cddf0753138c6e743919b5a0e4211dcdab04750b0e6d482c3075236da161c2c31b89138e27084e31b460ea46d944e385863702270cd8f09bf35ec26ecd6509b7354426ccd3f09a734a4268cd13098f0e6467f423399a208ca107cccf041d07fe66681fe877f332c0ff43ab998e07d21ccc22f07560efc662839919ad0efe1df8ce487570eac6794191992a06420f6cc9303d9072e64881ca87c3323c0e543c199160702117c4c5045e0f0464483e119350f061e08ca8898b31cc261cc5d097f311c25ecc310973307c25bcc0903f72fd40f3c15917c107265c381ba82b30e840ac81fb03ce2ea45c281c882b305645ea43a196de0d765a48b5c833f2b740cf423f95b6067a0e3c23f038e0e8473d41c7838e3a0a11fc23f06ba0e8473c435d838e3a020a0c1411c760d747184141828239121e1c3c31c720d7471743c38282390a1cec39d1c6e0d74716439d828239021c8c391075236ea1c8c2c31b9108ee11d83a91b7108ee1618dc6846f08dc1d48db4846f) (ReplayFast.packedGroup 6 0xc9a054c56113a9025604a80a9080d022604580890829047e4ea855d0b2d045e23784508227274c34b854c81e3274c34b85e106f9039e483831913b5016e035805a805b277c4eb80a5005a128205ec5b70b6a27b2016c9df13ae02940168a2d010100b601689dc8103275c1108155042901be4ef815508b6111a016c5ed005a277c4eb806f02c22742037c9df13a625744ed806f08de2742037c9df08b60ff2022c2a700870dfc1e6402d93ba010c4ef8605053a01144eb80bd0086277c3028045054e1ec42f689d7094a273c29787a30f4e0f2c03780f104fa277c1e5829d0a461ec4001808113ae0abc1568199121a17fc3c580e713b206e4016824b09ae2684217811702262672078c3fd02c2274205ec59513b217fc05e83fd02c2274205ec46f13a101164ee89d713be181414e8043008a029405e835a81cb096c2d681308097102420882750096049205ec4a513aa277c052822102aa02f44ef85d102f60ff423789d0817b02f423789d0817b274c4ef844d08b624340b989db0bc602f412d81310e6a1e34318823f00ca10d205ec9cf13a627542dd86990aba0f1c1588133034d01164ef860500860a744ea836b06ee276430f834904b6179a021c04313a100b62048413008a011c29a8265005901be25283170bf901866a28d5d1ade17a2021c9d7014a047c1ad89cf07020de4252822113be055410a8605054e08b407880430f6214bc4ee87a708de09f4226845f08aa27ac2608061062a0114037802d0a69010e4ee80f11ac6275c11080a513be055410a822d036e047c1ad8b6b139e0e041bc8c8517be181414e85f5055a0abc61689d30332391c15383db19fa34442f6830f095e386c0cf8b451b96363469e8c7108de113422d845f08aa276c6ed89eb120e13040e582d90bee02e402189d507da310c60e860f0bc237cc5d3819509e605f40c984f50752304c27c8c0f184e06446128c3b09fe30dc6288507189a319c6318c7d18f207b41f0820f077e3424682838f1a32351c69785091a8a142c6ae80bc8087010c0a181550442274c14e89d5014a07743f787f7109608241f886990aba1214239897f01ca16e4140860b0195077639c89d30f221e243d98385005e03242ef82f304ea108c14940438086276c4ea813b0d3215741588133082207740338427084a14ec17f812504c600ac2d084328087096c09880050e6a1e3401780c9008607fa0e5c9db08de275c11681b716d6273c1c08379094a0884642815517be0ab415789d30332391c14e82a707b633f468889d5095e02945a28d8d1a7a31c44ec873907ea276c4ec87390be635346ed89d513a60fb42fa8c2d061e310c0cf8dcb183a04f434b860f0bc237cc5d3827708660654279817d01be23ec0c984f507522d6c24885a90826304c607892d1aee09d46138c250b9e2fcc61d8c3703ce072a1fac20902761a642ae85c905620f1c09981a70a760774208402d805a0c821c5c25b02621cd43c84209853a096c098859b000a00bc06580c9008700a401d85350a76010c0c3411f93a20d241b589d913be181414e837713ae05544e9811f07160ff423789dc823f0dac4ef811f07fa11bc4ee411f93b2116c4ed83f5120e0d42078c9df0c0a0a9c2f680f1023e08221a4c9df0c0a0d244eb8221014a055410a89d3054e17b403f80f113ba27444ef8155047a08b44ef846f089a116c24f46058c0a275a187c30f13b9181630289dc8bcb17943c845ff8f6217fa30cc4cb094501a6034805a8b7702bc05b86188187275c11a85ba816f02dc06184068c4b257c24545a9860a0c0c18a40bd9ade144c6c285a8815f02f405784068c4731643538c5a8c3f274c34c85550c3118764e986fd0d2a126a30dcd571ad6360230cc9d3090e29bc24542f593aa096c1c282f48c2f158c1ea417d96b605f2086c10d13d908fe01780c8833f08fc017819e8c2b341468c45d193a61a5c2ee85d1090d008606680c905ca0084092460f9c0e23ec704460d819a0084064460b805e166a0dbcc05036e301a1a1cd77068635e2304cde51bf5181e6178c36893f0dac4ec836f06ca276c39c85e1120e127c21980df0386115403e89eb06820c92302c59913a1180e62c86ab18b50c766bb831d1af117ee24280dd07a916c62e1846881830bac060833489031cb424040f193aa17b44eb80a5130a277c2d880f113a516c61ad84a5062e0c4c4e781c50bde15a44e98133090a1a642d883cb081103c61b589d912be03c42fd4601839a073c090438b88b6276c39c8907013501864ee838b00c21022148c7a315121e92104c20910aa273a104c7b10f4614bc4e7411f93ae277c4ea89850796162c15682af033210bc22289cf022e277c1e5807f038a03640d682090522268448b899d023e24522ffc523121a166a2fec52f038a1e9c0998751081117ee4ea85ef139d17e64ee8df3052e14646ff8e130b4917de6608263198517d66cf83771b4117ce660873b198503c61b5837701e117c639c88928bdf26142b481c501ba12122f6c5ed13ae27840ed81d913be14d44ee859913a117b64eb80a50942277a2f4c51109c6144c2d4cd970a2a08ec2d445c58d2a17122f3c131065e1ccc2f2ca610f1d177e4e982210192174c065803b090e178c259853d828e14f22eac5530245174e03280c88ba3019406445cf97062e0407c80fd0249))) (q (q (ReplayFast.packedGroup 6 0x13f634784fc8d731a3c0c845f58bea0492108c9d7046a0842255c4a709561a1a35bc4ab029d1ad64e6802b03fd1ace23f80f301c604c20f5c1eb03d2063a358c4c909ae110a357c9e112be1f1c22242939aae35c428885130a3213ac1468293055613b42748e131bfe18ec3308d8509c61ab61f58d628c0f319c1ee83ed0c0d1aae4e9838509351aa64f08657133625fc217452384b60cbc291859a8d4f159c1fa8124876b0ed44ef42198b92274a061c9d70432283406146a59a4a1efc69346a398ca30b425c469f9bb63792317c3f50c5d16ce4ef85b3144a0bba34ac1bf082919464e985530ca210d2317c5670c5d011e02384128d27277409786368c9f193c3288122866f349419b8d268d23274411a816104d91a3e643822b1909064e0c98bf317f5193669e82d51a75173629985cc8b730b142d740518b7216fc098404f809e014417e405580ae015417e4245939a04840518244856b18f4325864d13aa278426582c50569099e4ee84cb04cd16ce1d785b288ff276c23f8a8508ad1a364e8814b031d1a2e32689d28d13161c2c481228d0f06d40d889ea8d071dbc1ab467b9ab6384c6b78dff1b0a198431d467597be0ea46078c11036e2fc41cc42db93ae029411089d705b60852339cd811b060fac6b184d08ce302941f8466f87620ecc059466d9c1e0f0a27dc707080113de27d84f718b2316c6288c451462310a2efc9db12ba0c9a2a8c9d312ba02fa218c9e1085a29fc2184517814a029c23b45158aa2274a109c21308ed0e461c8851687c30e4428a43bf87c20efa0dec1bd1825064e0c98c148a2f177c28b42338bbe37aa107c20f05e608cc687454b841e342a11dc20f1a1102d66cc823a816702cc05a422b84562732025c04b13b901d603a854a8c930ecc4ee45ef8bde27522bac57513bd149e3e985268a6f19242a98536873f0e7c13c85428793277426583c8831300340c4414985360ec40a446479c0e38241bd864689670ecc259446b88d62762250c4a113a915ce2b989d6875313c41d4466b92be10ba334c985085d199e1d883b30241198e325842c8cc3365c11d40b5816a0482225c96b08950d9e4e983670869029e05389cc8a27144c28a44dd9bb6137470a84ef051a0a4c15584ed078638446f984da8bcf3604161c5e71b2a0b0a32fc8f11c11197623789dc8cb7006c00c85cf1399165e6ed8de51c021494275828d05260aac276859709d1195638389ce8ca734945218d2689b3136411b41e583ca274a066c0cd13990d9e53c83668c47275462183ed189a318a207c9dd08de103c51d863287270e4c4e8420593b6257422941fd840a07f44f544118812014c20843e998b2316c1f486ad13d90f7663483dd18863132199c2bd099a0cca301c6230c0604c2323c42713d5191662c85c918b5190611081808c7f36147098d971bfe08ec31dc5df1bd118e637b8903089518de4ee846f081118ce4ee846f0821159e21489dc896705742b342ff93b612cc21942f993b20bfc50182f88c6304fc4f645ad8b5a2732317c1dd00060492316c003067a0492315c95f086918a64ae89528c37186c05f414393b6048c2998142872f0e5c4e946278236060a30dc6f50df206021cbc64b072d046e08d84b313b5185e3f585ad05f5167e1ed8d2e88e70dac164859e81eb1e4404d80f50261074e23981d313a900ee064803b0195182e4eb80a5010118164e7840514ce10320a4c2bb04f205222ffc07701d117f60be8b6a848f091c2d745f98b12184c298856a8bef274409381af034d17d609e81308a9714cc2a545a5861e380429285970b49018618782a5069234d46a38d2f00c1065618c8bf313a22f7c0db819517f6303a2f9c30f0bf117b618785a48a270a94289423786920a9411b44df861e137a273c30f09cd0b0e15282c289e30c6427843ab85e60eaa1dfc2f3077d083e179820e89ff0bcc27f41bd863206f22f4c3190329064e18c8192897b0c640cf84bc84830c640cf82408383067c1798319038105660cf831902b109c60cf831904e231d20f3c319033e079a0e4c319033e07220bec319033e05f20fdc319033e07ec62744f5801613d2275c30f09d50506187814089df0c3c27743c3861e0f0a274c30f09d1145e1a485168a2b0d2428a423b854a08ea1c8c2a51b3a0e422f3c3491ba9177e1a48dd684c71cec13189d8825b04b423341f7825e07da0b5c16902d604822e8c3dd185a30da2e4c6b90d6a04c213ec22102aa05fa067c27d13b9033606789ff019911ae2388a8308d516ee3e687cf024516de4ef847502ca0b722d6c06513a511064f08657130a1102195c36b06550a8e4ec836b054516a64ec8d4f05b2186a2d0c9d70cae275c186870714ee1b9210cc9d702c208d410c45979c2a37cc6fd45959c0e0774704457f833e0c645f981e68ac3111c52a84488a9b04bc0d444f3851a13b41558292895f129419d835f013e14d2250c7070caa185a24fc76b0eda048a239c64513a50fd621589dc87e30a741acc36d050f0a1c1ac438f8dea274a005c31909e6002c0db8bf0801706f4005434993be372c1da8dcc86332e9418c8ba502362e9a18cc9db09662e9a187c4af13bd067e0cf89cc85e717cc2fb89d8854b17d44e642939ce6071a125c0a50b5d08264f084c90549077647d88f90261072e2bf89da83730dac1b041438e5e) (ReplayFast.packedGroup 6 0x664374473d8ac6105207ac96d01e9193605185ff0a6903d62aa864c817702ec057846a8183030407a82ea85b7275c0aa82da8e77152c68e46b784521ada39bca6b05611cce31e846709351cc625b81fc84a70754129472d83ae094a395c63d08ce19da394c1df04451c9e311869e8e3f2e0c0288b808113273c2b488550112058a20fca57083d1c4e36380f08e0b05f41cc46ff9a3a1bf669985a4898b0b4426245859bce37ec70a84e90282077c2c282228d93347469983690a161b22376cb8301fe2e02262c4c9092d0aae1ac82ab0d4a131432282be8d9334642d283591ade1c7a35cc9d3185a0fb438245858e12139c7078e11052e376c26d41ff99fa13f2068c0d1019607fc2d685848ceb35c46c24625819e0c5227ec3c107b60d62279ce070c5e38221cec233073a37fc14b8e130a4a13ca036c06d03e5083e27e820e8a131ae410744ff89fa13fa146c6b909fd077e14681de86d30da428445f986d235722d2c3691ab506f60de86fc8327064c37e44d798fe1b2220ecc110839119626b89dc80cb274c23280e900ca18944ec44fb89f6275a2a3c1d30a8d15de2d289d889cb1f1427242b78dda277203ac46101ce116c15b828e80e701cc03a43ad8736052c22d811682530eb4094427384e627721cfc76d0bf10aee15d839e89bb13742d443ab8c760e720e3c1c7075503765c18b810aee173a06dc0dd01b518b6115822108ed09c613883aa8b4f31bc34f44c398c612fa0fec1fd0d150f5e28c85a686030c0425b41c7985a09c20c2c63b1bca37fc6fd8e131c1e13a40e34183879e0f5c0c289ff030506560ca841c87f719d420e42ab9a621bfa0fec62d18c504061d58271098604040fe41f997062e0438985ce838f0504273828d07f607e415581c68e4b033c27644fb8d1213ea29bc5630a6d19ee1ed81ec8c5b0fb46224577800a01421f2c577030e046c1934201858619ec155414598b2316c100862c82530514094420398b2316c322820304020f92391c02901910d8e0d883628e4308cc6ff471197be27445f981b70e21066e4eb80a10335167e2cf86fe8dd3275c052819a8cab34641ac4101970604045c043418caa029c0528400867335dc6bc8339068227aa192c2b901720c92081cd1107b61ba2077c10301dd1c766b5871c8e3f36146ab86611ad60e4438ec5e7046d1c6e63e86c88d4f381c3538e088e33303c20e431f833a0c7a38bc31d09b10a4e6ed8d631ade144428989db1aae138c6b586611bb60a4c31d8e071c12183c1ce871588560c742f343599a5e1bfa14ac29506b11c4e09e80508e230e6418046e59a66142c1b485131ab614646b786e48e1f0c0461c470d860212e22facd771af20d0c2fa470987f60aaa2fac8470be91c1625c82be8de334bc37f8d568b4b256c2d241ed9ac631443038c7d0d9208ec6268c630a0a347463c8d3303da0da468285090dd3346403046a398721a8a372c63f05491a8e6218623189a1bc234fcc7903d913ce27484f2816702cc10d45a78b4e0a92347ce070df2382226ecd591ad619cc26e8d8086c7089c0c041638d12048c298816282530754094426186c60982336c1230cc7159429b44c7898a131a326c83308d50e564f0895f0cc507064e9896d0729067e0cf81c11ac60fac26c424d85a209321b3c9d312da178c1b344e58e6213922f6c5190c7617b2316c69d024917ce1a18125067b35dc19e8d788bdb37fc6f28e131bf619b4279431d9aee35e41a1862d0639169639c833481df03bc27645978e62149a0d0c2b9034115fe0ce835489db1e9453187a8843b275c10e810d845a0852083c1070219137616c8d4c863313b415542f385a20112149c6e9052508de37482330b4a17cc34f41f58dd213720cfc64d0d461b94347823705e6067c18c81f51b21064632686e903210e76374859686931ba42d240618c9a1ba4030430f8dca1a8c2bf42a58dd217b2117c64d0dca1a8c347830f06320d2415282f3033e08bc1ce44c78c9a131a284c64d0a110b1e32682c6897b1a8c37284bc84831a8c37282408383193437286a30d1e07020acc6a302b109c635186e504e1079e35186e503cd072635181c882fb1a8c0be43018dca0c020fdc6e50d4607ea27ac6e509e9002e372800b18523102146c6e905190aae37482aa8dff19346a246fd8dca309a20ec6e518490da63268d4685e30bc420e426186d2098414045a393c2124c517841e88cf1a5c2d14115822a119a279c6e909de13ca37dc6010a911be6353813b03b91bc66328c2f09711bbe4ae89d28ddb135434945918bb6177a295c52b0b211bae25c84bf897e07b21f1c9e112ba198a17bc3df07c60bda329c6531a211ba64ee8e5b09ae3972373cc5307b9172e07185ca8d3b1a7410189d48253045409446e59836074c60e45d193aa311462885d08dc302941b6835682af18ec6ff415182ae054215fc4c30755016603b82bf00b11b6e07384488bfb17f4351cb45014e2d1a345cc39189a1a8a0e9c1d30d16275a36ac23b1a390c7e0908077063d1b4623084488d9f03fc202425182ba059412845f5867a21042fa46cd83da318c63c404980920492365c4b10f1d19ee6f283fb1bf60efe70784e683db1a3c1df41918d1e13dc629819118ce13fc63e850703da0b1c11d850b1a3a144c69985191a8e19ec2f643ab8d1e0eaa364c68f03d9)) (q (ReplayFast.packedGroup 6 0x277c14e82a71c3626146f9875d0c061a7a13ecc450d161a7c6828df313be0a9c1ed8d331a2234641ac85f90a1a144c723829d19fa1dbc39c8e1b020614642938823104e0a947098dff0c7619846c28d7113a630b46ac85db0972131c12482bf0a62316c13087a681c3114c07083e50d020fcc245825b0fee1e420cfc11b13be0a9c68883db053a33f45ef85e90326002c4e881b717e62fec38c8c3d09ee05f43888c3918a60f7427f850706d60ab4157876f13b61ce46ed814b1c36275462186a3130a25dc26b89dd1be611bc0cf887f01c20fcc6f98985054e0a743b7873904b61e4442487f701a5067e70484530eba039c47e869f07fa31bc32480a504fa14d402f819f0d961eac3d88776887b11fc13b80e711fa277c153829d13a20ae41b589cf055a0abc3b7814b13ba11bc1fe83b30a6a028c02f836506b6129421e8381094a27444ef89dd08de04441b584650e7204bc2e580bf086a126c12d87f70d020e0c1f38915048a245c113822906ba10841f4898c887b27544e9843509361aac3fb87f50b8a16c406643e98626102a1f2c11113be0a9c14e89d1055a0abc37d8e470ede1ce41f285271046209c41481ad13a50f964ee8cfd18de27440db8bdf0bd22fcc5fd871916d605f43888c450d161a7c6828df31a220f6c0c9800b187a13dc61c8c5307ba13fc283871b0476347469983691c36358c3ae874d1c0e10ac2b385cf16b6071a0d6c9cf0bb6092434485310f4e10543818280833f27440db8bf317be21241c48b5b019a0fa42e084bf170612f206ac1b300560f92069c9d3185a122c1f684b90b8a12fc32f875c80cb277c19a82a7053a1dbc4e6878113b61ce46ed87731502266c4cc89d112620b443b580e7087e10f41938453023603842ea89cf00ca19344ea80d307e62752069c25b0f2221243fb80d3091e274c24585c511e20424392841281a72754070811b13a6122c2e2810913ba0e0c25984ae80cb1ce43b789df053a03842ea8d4d0182034c4ee84c91be6273c070811b13be0a9c3b789d10296386c12d806513ba0b441568581025a0f2429a80a300b618ba032c9d501aa0a9c1ed8d11053a33f45ef85e9032627440db8bf317f61c6461e8b6b02fa1c4461c8c5307ba1a8c26b823b1a3a34cc2d28c4313aa096c5ad8849001613dc27f8507058e273c16882ad055e363403e85691ac635bc288851300ca06644e98c2d18de0fb434f86b91a0a131c27e8d5909a6134433984e30586198431d8dff0a4a161426c846b033d019615682a70ede12cc29a80a3095e01941c189d30212171206ac70707aa04cc06a8409081e06b406788f1074213b448c89148ed7277c4e8814b06a22772326c2ad0b02043c326446b9aee35e4420871e81a7034c2aa89d281a711ac069848a8bab21341b580c086a3277c23783af07f90cd64e883350aea277219aca810ee61e044ed89cd0e7227444ef814b133626641da89dd08de1e0c1d986d108921d1405180e7050e0c9c229884d01c201d4143884d0e720cd4143884d0e721f3c4e985db0b76127c28f879106a21e1a19ac33501821db43b589d30bb617523c3c2610915139624f84e4865f0c9c22980e1065d1e162ba89dc8ebb34442a5875c8f07277c1d885748f0327444ef814b08b61dc44ee477f8e221df6301869e8ef727445ef85e9032606dc5f98bfb0e3230f46168c3718a60f7426b86030e2205f45b5477793a630b430186450d3e12fc63784b90df6310a138cc4504e11dd642a855f10551dce4af89d28207358c08146a18d4214a23b8c9df073611bc226476999fa131a3b3c4ef06321ca21b8c371139918de1d786368e8b028c1b582b906ad14b60e982110a5a2752243c9d312ba121a1cecdf3073a2772399c0a7014a0a2a374c9050dd117762b686a48b6f06fc3b344b18af603a214ac0e30e6e0b5a026c0a306ad00964e682950962013415389dd07360ecc4ed8739004912c614a82a708ea16dc16e815d03390a564e682a7008502762ee8732807324142f18276804b11d40518043052a0a1c169819d06e2059401c8025013a12c41474731881a29b4203466993c2256c3a245d993b624142ec887104ed195e4f086570cd119b64ee812f0c651086213842113d519ae4f0864b0cd50926124866c82cb059439847678266063a3b2c1b70e311d8e70d84e88cbf197c70343ab9ab2376c26e8d6b0586361c33083e107551b460a586d08ec32754265812f03dd07de4ea84cb03ed0636383818c830b358c26e84e3058602d40c2473182ba04821b0c37f06c11a9632586f508ed180e6168c370e62274a23bc47714da10da281cd110a0e140c6928d270d4a34743dc823b0c061d7e63184d68dff08ec37f475d9a3a1d6e6b1874a8113273c383808883db31bc0f6436586ca0de41ad4759986e19ea3abc707023d0f2e1e589de8eab19841f58d848ea706fc058473f855e1cfa3a8cd3306d11d3e15f83ed13a51d3667e84fd098e17e426e8d6f058614442718de50a26198431d83488e9733f41ed8d051a660da4081467b9a22310c4ea8cfd0cf51ba639c87888533275c14c86e8898f34441ed84c68e8f30dc31146b998861ae44ea47458a6610c211bc23709ba0b0a3a1c55d05611cfe156873e844714646ab82a51ae218fa100c5e10865077e0ef84dd0402088a3a0c9df13a211bc4ee473f93ae) (q (ReplayFast.packedGroup 6 0x275439b849085531cc44e7429f85520a7a23bc47713ad14f63e4866286770dc419d4329939a046c2f18221007614f205bc0b1016e1b0c36b848a83df06fc38381ee80af277413a840b00ae0ca21eec5d707b9113e4ef82dd144a113a1c3c465070d0b9e4ef842d13ba0ed417345c183a6119449c84968b6f059417440498352063c02445b18a6a16e22d1c64b12ba110a2a8c9d312ba12a42ed867906f913f6028873089db04ac09044c784c60bf20c7c1a9003e063a201c40314f610020d1c5b71442068a25fc33105f511064f08657152e110224dc64b092b2574222448f93a6192c4e985e30dea15421cbc5ad072d11ee7098dff0c76198416c8d8488d7052c22443bd939e1a2430243bb83ca25742d1419b87760ef424a819a808f011c204443d84da06a400f804a838f071c34f43dd8dea0f720c2c51903090f96325862887bb18ac4e943838bc6177a1aec95d0a66254a19ac05f019909f64eb86f30e0211f2050c22b0dea08fc05089d683fb02fc2e5813081ef274c4b686510a6500f64e6806306e603dc0634033807a00cc1914041808200d419141fb986e17446298606838f17f42788bfb0e3230e40fd81fd13a506be1d983b1014506b62ed8688833f277413c83b1056d040e0738276820313a43b340e193a206a4069c4110a7502264ea87070bdd01ee4ed89d30b960802032c9df066a27343c08ddb0ee627440a58d8d1c362a044cd899900ca0ed4496893b127a2774723846f07fa115422f89d3011201ec09d89dd13a214ec13a89cf056e040203dcb5b054e34441ed829d19fa2f7c2f48193001627440db8bf317f61c6461e84f70bfa1c4461c8c5307ba13fc283807b010a19142aa808308de0ab4157876f0296273c5b5871f03f6318c26b823b1a3a34cc1b483f313aa311437d812f097a31bc61687770916341413080e08113277c1da89d10296276c4ee846f07fa117c22a80e710e221bc15383db053a33f468882ad055e1dbc39c8ddb1b1a386c5ef85e90326002c0db8bf317f61c6461e84f702060ed44e889df0296276c4ee846f07fa039c6f9887110de0a9c1ed829d19fa344415682af0ede1ce46ed8d8d1c362f7c2f48193001606dc5f98bfb0e3230f427b808901e2276a044c25b0baa1e340178791139e2dac42485370d121c1c0be85330e22023461c87330516022462983dd04421bec3bd84ff0ba6310c311850701a5040e4ea8c450ba21bec15b84d5025e13fc6378c2d0ef609d431985070476072c68e825b1a661e345ad83690bfa1c444e78b6b0d1612e434f8d0501c206bc2e781c70e9a358c12488550a62147c13741018eae2752070cbf313a206940d483c7048611ec08088551ac61d32032c0650bfa1c42032c9d313a2019449f8e470f8e277c19a82a7053a0ab415789cd0f021dcc6c68e1b1502266c4cc81030df631bc0cf8d4d07b6344467e8bdf0bd2064c4e881b717e62fec38c8c3d1872314c1ee871b001613dc27f85070c061a7c070410393be0cd41538d1107b60a7467e8bdf0bd2064c00589d1036e2fcc5fd8719187a13dc61c8c5307ba13fc2838065127e391c3e3892f0ede1e044ed87391bb61dcc6c68e1b1502275435184d7047634746998369020627541f689d1036e2f7c2f48bf317f61c643518c43097e30b425c41039a0a03846a687eb0fc6273c383811f1be6040c7048595013621fc21a419f854e34441ed829d19fa2f7c2f48193001627440db8bf317f61c6461e84f71872314c1ee84ff0a0e0ab415786fb18de1c6c4ed87391bb636343f587e3054e0a743b78df30c0610d4245869f0eba0984704887f0f2103866ed83db13ba276c13e406593be0cd415383db053a33f468889cd0f02376c4ed87731b1a386c540899b13322f7c2f48193001627440db8bf317f61c6461e84f700ca391c22280e11a9a10f44cc899b15021dcc3c089cd066a01940708d4d088a391c4ef82a707b60a7467e8d11055a0abc4ed87391bb627446c68e1b17be17a40c9800b036e2fcc5fd8719187a13dc37d8c6f051a141c1f289df066a0a9c68883db053a33f45ef85e90326002c4e881b717e62fec38c8c3d09ee273415682af0df631bc14685071332266c54087730f0201940708d4d088a391c6ed89db1b1a386c0cf898513ba1dec2fe877f04f9067e19a89cd1332266c54087730f0201940708d4d13be0a9c1ed8d11053a33f415689d1055e1bec63781b717be17a45f98bfb0e32064c61e85d10e3631144ed80e7001613dc1468507088a391c3b787391bb6052c6c68e1b139e2dac0be87110d161a7c4ee846f025e0ff41d980a3033a274c13e8527102e208c413897510520fbc0d6835b08fe12944e889df08de23f4232887f0222172c05f825b0706245448b835d131a209c18987a7033e102a1f2c32708a617f43888c3918a60f7438d83e5053a0a9c4c289dd0efa09f221ec9d51886261462889dd0c0e13fc283877b04fa17f438886a313a60fb425f8c2d097109f66f98cfd1a0a08ec6888d630eba1b247038e090c1e10ac18e419f8a5e0772070c44513b6363421e8b6b02fa1c444e784451c8e277c14e876f13b61ce46ed819f01c2277c1538d1107b60a7467e8bdf0bd2064c00589d1036e2fcc5fd8719187a13dc61c8c5307ba13fc28382ad055e1bec637871b04763474699836905b2391c43f8e0904fa) (ReplayFast.packedGroup 6 0x59421e418d894a0d6a0b5c9cf10aa0632071c4c904a9028615885c1090500a61628538801b277c0ec89d7001a19c44e6400d83b2273400681d30c86275406189d0801b1ce448281d913ae02940068013055a0a1c1b8828f0a4227440ec89d702c200a2006c1d913ae1ce448285e3001a05ac4e88029026a14843b6856b051e166c4ea87e1070a121a014c9dd08de16ec09c85d90a6a0b7a006c1d90e7224144ae80290a421db4147859b0fc22744006856b03e214544ea402980220b540ec89d7014a1ce448289dd0f9e25742dd85330bb20e6c0718205109a1f841ab82210ede095c4e8821703e2070401480a101c908164ee85bb0bb20e6c0ec89d7040a16644e8420592ba27740ec85bb0f9e14cc2ec839b01c624143b7852313a207c6006856b0c3e2752071c739120a178c449800d13ae037c07189d105c215ac2cc89d506fa044c3b786210fc21ba20ecc9cf0f9e1f342b6864b03b227742f1895d120a1ce41cf8277112617341cd841b0266103c4e841d98f9e14cc1cf89ce807f11dc4e74035806a00fc0f841ab83a206864e98c2d0e8d053e112814e82ff09d4196832080930124093812482ef114c073846a80bb01744f041538a660f8a068c00113a101ee4ea8c4307da1baa02ec53312ba172a000c00113ba116c0aa87708037096c3d3400182a6006c4ec89db0db21b8c02e82d1000101764f0895b085a21c44378689139d00064e789dd003627644ed81550e7202b44e9896d0002176c193887104ba0ba2000c6d90036276422489d50d8a276c4e9896d07e605544ee89cd02ee02b439c807b04420ebc0a9846f014e1a2400080eb04b60e5c3c6835b06ae00bc15780d10ba6066402e843506ce086c08d8329045a08f40bf8187067e062c25d841082a7006c4ec89db13ba05540a989cf0b1202b40d089430b7609dc2ed89d28343054c4ee83af02aa0f2c0ec81db0a6a0ba20bbc29d0dc1054e4ed801b13b2278436c86e302a60b3c3e6844913aa1b1436f89cf0c561a220a9c01b13b21f344ed88710d12273a075c76f05d102b607383508037276c2d780ad13ba1b6437189cf0b1212d4319853300361bbc358405b824e103a00dc01b045a08344ee89db0b5e273c25a8633139a08840538b6b02fa112436c86c50dbe1b8c0aa89d301d627341b58221058211bc0aa805b007614d41d984b302ee1132075c95d13a6029c4e6832b07020dac25a82c10ab2162405689db13aa2774237853301d6115422f80e7087e0cfc05c81a102a618ac30b84a70885068634481430e5e046c10284b3084214d4209831101d103ae05381a1096a0a9c1ed8d1119fa0abc15682d913ba37cc4ed8589015a14cc62184f10326002c4ea89d307da13e46168c3b18a2319c27f8507139a0dac6c68ddb08de386c30383fd1c8e110c2e583b30c56358c12286890b7600ac3978d4f0d4e0b1c28585130a320a947098dff0c7619846c28d6f0b4a34cc68e823b09ae188c61b83fb004324141c1401b93b616bc4e780a7139a0cac25284b5054e0dac110876f03420abc1568b6b02fa162416080ad089227544ee846f0db21b1436f86e302aa086c4e9819913c2391c299895d071a03c42e58d630c561a242dd872f01d6353c0d58019003604ec031803b0042096c01787a70f1a0f1c073868d07fe11320d5cd8d1bb60b640d082a707b6344462184f10326002c4ea89d307da13e467e8c2d1876314463384ff0a0e0b1c285851313b603c44e6832b094a0dac3b789dd1be606ac1be848b0bc616b41fd860d186e1a9c311851909ae08ec68e8d330b4a35bc6c286610c7637fc7098e1b054906ae34c83850f4e0f1c29781ab0262001429d462b93a625742ed862b095118ce12e89e08b5f16bc4e689e1058a277412e824a8b5f18cc31b89cd014e16bc16289dd0db21b8c0aa822104960ab41578199043608b411e89db058a0ebc4e9835d08ca128c1b284a7067e0d4231bc589139d18ce2c389ce8c5719fc1be45af93b61b8c4e785890b0e14cc1f189d2896b029c143836b139911264ee86d90dc6055425a81d1039a073c4f089d30a6a0eb44ed895d0b5e12d44e981d113c227740e781cd02aa1b8c36c8535075a276c4ae846f05ce1f344e7868910e2176c08184488b5f276417381cf039a14d405382d50b5e2732314c45b0ee112d605384b5139909761d782ad055e06641e541158242097408a43bb858a0eea2d9c9df054e16ca300c3af13c2193c1d341f380fa15a40f94481893e120223dcd571ae21444289851908f60a921c1c38313b50aae1ac82ab0f7234922b5c9d70c02030a062c9cf0eea157c062840c883f184c2b5435393c2107c1a943d5826604bc1ea460793be11bc1d7844c8bab277c1d982dc84a30944174455986ca27322a8c29d0989153e1e385f68a9b2744237854c80130e04004441993c216ec1ca40858a9e156420c4083810a020c38f89ce865f0ebc4ee41bd837a30140c985e917be28ac603409b81360cba1cbc36d0ba9079e32c8550838f079c0e3438f871e0e5a081c45b0205047608e86a08bbf18dc4ee429581be0a522ebc6a513ad06360c689ce898b1b444ef437586ea1ada24bc72d13c1094e12989e0879713144f040f581ea27621dcc3cb122904b61dc81d502590ace4f082b3092d172e4f08443152610b2201c40313ad0b2e16589e08923))))) (q (q (q (ReplayFast.packedGroup 6 0xb3637b86f30599128e29a85b68127024c3c6449b876a09ac32e89de86a707941a944998e5e149a246c0a307e1068e24281a30919122e70388f71c11104e2308412890f1d44240833487531bf41d484818ca63462238c275057d1076289806107ae358c3aa863a8647133416883228533277c29a82e88483090420e8bf30535015661689d30d9a0a641f68c450e19013e02a804f081511460db8718888f06dc386444393aa274c61683ed0eb110f648285f0882f27644b68470880713240bf42798aca273a126c2790499100614a85d0811f1054047840287bb119426581bc879b1394091403180621c8a0bec17d083a2fcc382415580160a5427b85d102a90ea669a85a486d334d42fc43359a6a0da2187cd330bf10c262a5830885e3152c68f423b84760c2215ec23b1a3d0a66632869e8327064c61d4295832630f2005c193001509d618784b884d30c3c61c42418bfa0ea210dc5fd09e105f60be83a880a7014c4ea4037806e27420a3c14704e9070603b81c0816f02bc05b401380260cd203cc0790901086622889de802300444ef42138b462782071c2bd01c508164b48638804300844ed41db8aa2277a0e8c0a70ab106f624d89e083370bc44e7418b837e01f420b4187852a275208ec07f03a1036e5f981bd032a036c63785090e36081408e41558e3614220a6c17d09e1047661e8c390dcd03964ea8c4307da0ffa06dc00b187a13da01fc4d513b9007e4e78943003e27744e889df075e11bc21a84510206276c2ed89d2803f27744ef83af0992007c01f89371286251449f8a910f9e1f3416a85bb0d1214c40cd849f01b602344e8814d08de10d4228810301ce01d44ed811b0b361f7c42587b10b26039409d811d025e04b4070843d0ea5036e4ef849f026a1a240b1852b139a274c017862d03b6055406d86bd13a2277c0aa80a513ba0ebc237857d086a15d4228811f0206039c15689db0236155c0cc818703ba062c10d41db826a27741d784fb080227444ea81bf0296067c2a28218823b1eac4ea87070aba095424288570239062e0c582728337277c14e847713a1036e31685170a8e084a059c0070711007e4ef89d713a2051c00f873f1399007e4e8801f1286274c06d89d7028e02cc22340db8206116c22140b393ae05540cd89cc80df358c27186610c7637fc29284dd030a13441618e071c12183c2c283f50e2d007e4ef85bb12862a4416a89dd075e275c0aa80b3139a029414c83cd06ae0dc403784a5014a277c0aa801f0db61d02059c9d702aa1cfc4e6403f816600fc2dd89cf13be0e7c16d89cc807f02cc4a18945127e1f3c3e685d903b615b44ef83a313a60f7413486f5139a15543f087e701b6145c12d83f10bca1dbc037803e83b7277c16d89cc8167273449f89450f9e1f3424380b30482273a059c9df0bb20cbc0378155044204e429a873f03b602cc0df89d30b0600044e8448793aa16ec243848b139a277c0aa873f073e273a245c4870b761f3c16a89cd014a1b841ab8371093e14844ef86e9065e01bc4ed44878f9a251449f87cf13ae15b427d89ce848307c44e9415184820542241cd111a32167a138c5810c31068e4e881bf0266068a0a8c74f04e104560a8811487bb0f744e94235837e08d42b9447793be11bc262446b93c21f1c4c282ca88b3358c2d4408b81162782228c45b02960ff2224c9d30c4e186a19ac9cd01460cd21a6c593018107664f082d10925005623284c90889004623781d8801f0054007801113c20d3412644438bb6276a220c9e10faa1102059c013002202ca21ec371095e27321a9c95d06a501ae0358320886b277c0a586068693376c6f2834888270a74228440d819e0ada15dc2ad05750a3e4ed85db0ab508664e889d513ba11bc02941d1810e08620c0c9e10f8e19aa045c3af056502061da8784803f1db44e7853113b61ce41108155051e026c3c8808b016206fc10d808113a6074c36986bd0e1618e42aa81d0803b007400f818087f716444ed405393a227741e4826700a600da1ccc36b00990c2628085050ca6347203dcb6b02fa0fec388807a854330b40fd429b8bfa0e620d0c29b0542068208ec7af0f5a0474184852886e70e1c0784345855a0abc0d042fd93b2018c1a2837305f90f8e1f189d8880b08ec2838d1d058e1b92193c535079906860cc85a70a8a0682113c9cf0d121cf409141ab8e36135c0d58c6e83a309840af41a9864e276a03dc9d3185a180c34f807b03a231ba05cc9d901720be2025c18f009606a207dc22701f61ad204fc9d1013e067c4ee839b08de059422d83fc849b27842a2824c87ff314463343e393c2132415e8498873b23bc47a89ec871b34441ed86548413278415e8208809301244ed43838cde0d9a17fc9cf080a103403e81ee8093046c17f8a9708b100de4ea812f031e07dc3b0803700910d9e4ef846d06cd0bbe4ef82a705dd0d9e15382dc86a3275438385690bf50ace4f084cb05650ca64e9864b06f90c9e2298a7308b10b862f1863481c712b407140f981f2018c06342c1895a0af426684a28563241421942ab8cc20b0c1c8839c854b276403184be84eb049429d802b0c8109763d3862484ab02c420280ab026108b668c83590556349a112cc2d096e08162fe871083e317744eb41d987360ff2085c79f02161e9a0e0c9d113ba04bc237819f00e2) (ReplayFast.packedGroup 6 0x1ce407c8e1b1b1a086c4e78bf317f61d9414a80e50a6214bc68881b713aa1c1c0058c4307da13e403689e112ba192c723853713ba37cc299846f01a6045c23583471bb633f41ed802109fe2f7c032829b0d8e1c3c0f641798a6611aa090c11713b903e670d89df1b1a086c4e78bf317f61d9414a80e50a6214bc68881b713aa1c1c0058c4307da13e403689e10c96391c4e683c7034227746f98d6308de034c08b85f7068e376c67e83db09fe141c0bc82d916d603e40908b5b0436002c62189d507da13e414a80e519fa13fc68883db0a0e2fcc29889cd001a16ec5ef81c3097a09a462681d68243353c163850b0a260f5c31d86611b0a35bc37e81d90da903e64e6836b13ba11bc013870713c22574325842f05ce0e9c0a98465055a0ff409b85870ac6048429f819b0256069c208817101f105e65ad821b00160fb427c8cfd09fe34441ed850713ba034c6ed81a11ac637cc70d8bf317f61d940db8e47139a35340bc82c717be0a6c3878c4d0ebe1b543ae86fd098635bc288851307ae18ec3308d85067a074a0ecc75f189a30b461b41d78ebe130c3ae40f981f214ea0e9c5cf16d612f208bc461053a0fc40d78116838727545c180dd0b1e17ac0e141ab876a06f20d0c9e10c96110402e417993b22774237873913c200342f186f512ba192c17383a702a60ab415783fd026e154c09084170e5604ac082840f07a60ac2069c9df08de0e6c10c406d93ba00c64ef814b006201b40ea81d7053100c64ef89cd05e627744ef814b1a220f1467e89df0436273c5f98bfb0eca01b417483451a0a34644ea83ed035606841ed835906d20a54150800b188613e41078309090e00c44ec8d8d058a27341b58df302f211bc1d7852f0e0e386c0e984c901a6275438381d3091207141528133099a104429d40d39c9208246ed834708f500c603681d3139e2754383852f13be11bc174834702f20fac1e287391be60ab4157819918de086c1f68bf317f61d940d582950542002c62184f9041e0d1418486071a2206843b783af1b1a386c1e384c901a639240ec803107be376a018cd1119fa341468c83db06b20da4243850d185a0fb44e6841d044635c46a68d5906d61da415f8bf3036e00c43868bdf053505e64ef814b1a220f1467e89df0436273c5f98bfb0eca01b417483451a0a34644ea83ed035606841ed835906d20a54150800b188613e41078309090e358c6b7851109c636343308391055a0abc0cc8c6f0ede181c237852f0e0e386c0e98df302f237cc264846f075e14bc4ea87070e72034c72481d907be376c1a3844282f3116416182331bfe149422d8ddb1bca37ec70a84e902821ca438484e7068e383a069c4c908de0ebc298852f13aa1c1c0bc813b01a60f620bcc96d01ce007c29b853308b60fec2c98353024500c60b9817b02f2069c01884ec868f119c4ea41ff99fa07fc1e0836885f7276434384ab0a76018c1a382fa894339244ec8459058608cc4ee8209069106ae14a82a10355119e3478595036613341ec44139c0e382432f859511ee02f2111c2c705e21434289822281a704cc06984cc818f14fc06343d98d321d0a1d2cddb08f503e607c89cc86a715bc09842e18e1e2fcc0ac406980d214ea141c46f03b70ebc209410f8dea24142f184f081431bd448282e080db01b44ee4093939a0dac16e83fd055a05bc0b68171021e0912045c0e70c0d01b64ef83af08de27341e38435089e052c22a845f055a01b41a9873913be11bc0ed843501ce0ebc227876f01260864045896d09920b441e5801f0a020a0c299859307f6048c03c856f139e033c206846702621c1c05085de80db2754265812f05a218640d2816d0966028c29a836500ee01b41d242838a62273a04bc70f17e60562049c0970125022e1e3828313be0ebc237821901150a0e14189d486a7276407189d9078e0d4c4ec808a86a72754141c9df075e11bc4e68435089e052c01382ad0a120692045c9df078e0ebc23789cd086a113c0a5802701ce1dbc15685090506277c0a5846f086a0f1c4e68027075e113c1568509099a0f2c49a808b139e14c425085328507273c0d289df08de13341e383af07960b141a982b50e0e14bc29881a70256128c051813701d201f41ec8283126e1a6423386b30ade16aa284c9cd06d605b40b8816f0a11022e4ef808b075e11bc1e38435089e052c4e785310a66069409b816d096614d2284c4b3048914160ee85568a03276429b89ce814304cc2ae80a089e311fc07981fc8827052c2094027855e009a07dc9cd0d1e03ec32344e593be052c1e244d787521d72266c3c70266069a1b0c36b01460a9c1b044c586020152202cbfb08a10ea662283a882ab10040aa871b080912be15384ae897f0d641b441a18daa1cec0d08cfc896f12f426142f19a0a0bc2249c53104910ea638784b6845b353c02a8d0505e208b423d42f185e20ea2125c2b90496152402c81cd0a690b062c082c082031464080447b93b2353c23d43c593be0ebc1e2409193c213241d78492806b2754038869d006a0242225c6f708950d7e168835e897730b461b89d117e606dc38c821b17f512e60a68bf317f50b3e167801f12a5040631f8100896f313402a44b598de27440db81950e1e089402a415382a62782257c9df08ea113a15ecd0505790ac615889da87c707944b6895d07c5)) (q (ReplayFast.packedGroup 6 0x141c0a682c70326142c07285130e361b5437e8d6f1b0a198470d84a1071a34143938c3708a22fcc5fd402593aa27844ee84c913be0ebc04881e50c7a003c37a802500fe0fcc07780d313b903be4ed85e30e7200c41be861d05621a6c4e780ef0ede15d2077c739120a096c29182570262077407788ed04ba04641c4407b884a0492007c9df13c2277423781db13c227744ef814b00f60b440078497053101ee67e89df13c227741d78bdf0bd2002c63789d518860fb427c828d03b234441ed850703c6376c6c683cb185a01ec0c98d0501ca0e3438d86d50ea206440b983e10cc207b40f18ddb1b1a33f44f089df13ba0ebc1e5807b1a0a07641c68d1118de2f7c2f48c2d0326039438d86d50322198431d8d6307b6002c62189d507da13e414685070ea205cc1f089cf1c92273470d8349058613743b482bf16d6358c1c681551ade30b46218e491be602745ad815883db386c25041eb9c0e3824307842b01b9078e4ee89df029618a20ecc9df13c20bcc4e641d7878e09b20e9c45f06e9071631e87070a7d070e2388768836730b426241ab93b6241430886130285069e70d80968323358c0c841a386fe0a7c18f419189c605546b741739ac6143c2858d6f05b2353417841598392111a0aac30f09020da2030cd111a0a346411d86d5058e376c6b183db00c104460888120810f376c04389da824337cc4ee829307b60d62080cb5b04820a6c3878ddb0a260f6c67e89cd1a22358c2628d051a320d641b48d6f0756017404ecddb17062e0432d80fd0241021e347810080ff1bd403f80870139054e15f86610ed208da041ce071c12196c041862e824316fc35381018bea0402088cd110e76044204bcd110daa353c6b181111a0a35bc68c8d85055616a41ed835881270b4416a8430810b1f3c29b406d859a0fca02ec1510ed101564ec836b071e0a8c01f4043920a277421e827708360e6c3364027804e052c4ef4027939a009c14f89df054e11d4021819d0baa2772013c02713b900fe1c784c70041009e05484d5025e01b44f0802705aa363410d83c7139a273c5f98bfb0eca14c42978d11036e25747238df313be386c069811708de1a440cf8ddb16d633f42a781a518de0f6c0d985f304061a3c01f821b00160a5427b8cfd051a34441ed850717e600343e38bdf05361c3c616877b060201543ae403f93b2353c01f893b00ba0a1409c85db014611fc19586f907d101765ad821b052a2fcc00589cd1ac605540c881eb0e1e05fc02e403f98de278416a8b5b04360a543258e470016273401f8d6302aa06440f5809702fe173a02ec5cf02b100fe4f087d500b9009e4ee803f078e273403689df1b1a02a44e78a630a6214bc08b846f0a9e277c23781a503661a3c10185f307b61a4463780d31bb633f45b584d5025e2fcc68889e116b627346f9809313be11bc0d281b301a6273401381b713c21ce4042802102e60ed41fe40859be61a3c1018cfd0436002c5f98bfb0eca0a5427b89df0d2231bc1468d1107b6141c6ed846f09aa04bc4f089991336386c4e689cf0c96391c5ef806505361bcc360870f0dce1c6c042853d0a6e135a042c533037a02141e68123093e358c3ae807303220ea42068d4d03c606bc2ff8666812727641b582b901260a6c0ac8bdf0b9e0e3c02740938436002c5f98bfb0eca0a5427b828d0a0e353c16389d9034a27344ef80271c3606dc72389e10e1e1b9c0c8871b1ac61b5437e847b06b234646828093075104461ed86fc8127078c4c281ab0125021614785db07f6117406f86f9022223f436d868508c6102c140876f0742033c3d48919077100fe0368e1b13be36341e380a9139a273c5f985310a5e34440db89e112ba192c7238b5b007e1274216815313ba37cc30088710936161c042812f01a611bc1368691082233f42ca8c2d16d6376c2a7823518de036c1ed85cf17be1dec0e3850702a21b54682875d09061d440ff824908f5041617b877081f3277c4ae864b0a6e1ce42998021002a0e6c3b883d3081e0c5409980cf05c601e409140d984d606bc1f840a993ba02a41bf89cd053e11e44ef82a7095e17540d7819d06a902a64ee89cd13aa273c29789df00da278407c80a9125e24ec383864b023e04841ed8cfd034e27645b582d91a9e386c6c6821b17e62fec3b28d11036e391c1e3846f01a617dc0e986d50dfa37cc6ed8d4f16b6086c0058c4313aa0fb427c829501ca13fc28382c70a1a144c2ca864b139a0f5c23d863b06b2198468c8d851a0a35bc6b180890262037439a815900421c3c5ef8c4d096d02a64ee806d13c225744ea8df3034e353c10d800b18860fb427c89cf17e62fec3b2829501ca27344ef81c319fa13fc68883db0a0e0b1c4ec82d91c36363453185310a5e1c1c3258e47078e11bc06983471bb6074c36a86fd0a1a144c1eb863b0cc236146b78d63011226142b480a9038a04c40de81a301b21cd42e383b510de14cc344810503ae052c237890707f9075e2c686650865074e10d8bfb0eca0a5407289d507da310c0ec41c3822e27720d3c0f91c36277c6c6821b139e2fcc5fd8765052a03942978d11036e2754383800b18860fb427c806d13c2192c72389cd034e1f1c497800d1ac6047c5ef859505361c3c626875f041e048467e80650a061b543638c6f0e4e27746f9874b01a6376a0d3c9df139a) (q (ReplayFast.packedGroup 6 0x52c3148ddb13b6386c6c68df306d60ae41cc818d16d614d40be82950152004c2218e071c12183c1fc83f711f20b9402884f30aba0aa2041c29f033a011203fc0071c8e273c63789d507da310c5ef85e9001613e44ef89cd13ba005c67e828d029618a46ed89db1c3636346f98d63095e34441ed850716d605f414a80e50e361b543a88b5b00fe27544ef89cd13ba005c0a5862913b6273c2578b5b07b631bc1f68c4317be17a400584f919fa0a34688850716d605f414a80e50e361b543a880071c8e376c70d8d8d1be6358c16c850b0a2630b42218c371c0e3824393856711f234140fc838d02b206440a9407f9a9a1bf46b7850f0a26027403ac2690e4e19ec6828e071c12183c1c683f50322355c18e86610e39016e015802f010e1ec42cd400793ba277c0a5800f000e18a44ed89cd002e1ce44ea89cf0e0e257463783ed18862f7c2f4800b09f233f41468ddb1c3636346f9864b1ac624f41d780ad12620bcc2298593023e344419b850716b62dac120829501ca1c6c36a875100ea09a43938d0502e60e3428981910cc218ec6ff852500b6003c0038d8d13ba277c0a586291bb6273400b8cfd0c96273c4ea87071262047c4ed895d0e7224f40568593066e31bc1f68c4317be17a400584f9051a0bcc688850705d21dbc5ad8241052a039438d86d50ea22dac1d7845300ea09a439381730a2634141c681910cc218ec6f98dff0a4a026c70d89991336358c3fb8c2d004a056470982bf09d21da40a081de80b735346ab8d6b00fe0d0c02d831c80ff3604161858509b213443b482bf185a09d203ac65b01ba016e317805a804b212432f848b0b8a0e24379815e800f277c4ee89cd000e005e0a58116800f31bc4ea83ed18862f7c2f4800b09f233f41468df313be052c0db89dd139a358c00389d91a9e0b644e7819516b60a54072871b04760b1c285801713b6376c70d80251c8e01b468883db0daa1bf46b78d8507c23634330809716d618ec39383d703d60b82036c2b906ce0dfc15381af0371009670d89d513be27344ee800713b2005c6ed82d91ac6353c63783ed18862f7c2f4800b09f233f41468195052a039438d823b058e142c5ad8df30b6634441ed86d50dfa30b46b78c371b0a1c9c1f08d05071a16a405a863b1bfe14946c682c316d637942c28dfb09b2385426884e90ed2050415f872904ea2e0c5c0865b0e1203f435383be80330a6c1ed8d1119fa1c3415f876909a2136426d8e1107860504394870909be020c11740178296116c3b8400798de27541f68c4317be17a400584f919fa0a346f989df029606dc4ee800f139a257c70d8629032a0a54072871b0476001c72380171a9a0b1c5f9829b0e1e1c9c68282f100320ed40498d8d008a009200cc0171a9a31bc5ef85e9032a0a54072871b19fa06dc4ea89dd13be052c314800717e60a6c387872705e234141f68c43001613e4146823b058e391c70d8df3095e0e346c68292802f001c7238bdf0bd2003c32589cf032a0a544ea89dd13be052c31489db0e72376c70d895f18de0fb4621800b09f233f41468df3139a0dac15c8017076a06bc1d983b1074e0b3c195839906c21f343f187eb1b1a0e043b782af087e00643d587b1059a0c340d6872a80330f9c1b18245088608a403f4017829618a44ed846f089a15d4073876f0032276c39c895f0c96005c3f189330f2201b404d4019810a257c3258213085e03b443885330fc613ec0468074802f02143258395093a19a443884fb0d12023418682cd0b35001e4ee89df029618a44ed89d5139e02a400780850e0e1ce44af864b139a007c19785b3086a0b4405682e908be1dbc156811906ca02cc4ee89df029618a44e780ad0b660ba43b782ad023227344ea8b6b07b631bc1f68c4317be17a400584f919fa0a340ca829501ca1c6c11d8d110daa1d446c6843508aa117c168832f16b6376c70d8df308de358c16c836b0a1630b425d85130e4e34141c681551ade0d6c0038381002e006409386a704e6061421287690dda04fa003cd6318de2f7c2f4800f0c96273c0ca829501ca1c6c67e89dd0b66344436a89df029618a44ed82e909761c9c682838d02aa35bc61689cd06d6275438380ad0ede10d422f82d1003e02a40428e1b06b606341c0808f139a003c1b28ddb1b1a0f6c63789d507da310c5ef85e9001613e467e828d032a0a54072871b0476344436a87511ac60b64285851316d62d6c4ed873912be37cc4ee893512ee25fc2c980dd02b20afc3b481850cbe01fc07d80070121023e1f2835d10de21c42c4808f077a071403e80ee8167074416884c9003e276c39c893512ee25fc1a684530b260dc419d835b01760e0412d87a304ba0424059842083a30f9408f835d10de21c427d808d0b36096c2f082d7086504fe0ac82be82332774264800f13be2734197801f13aa021438389db0e72257c237864b014e0d04051830d027204ac2ef8273019e072c0398123011a166c16682f481df15e42708403024902461c4824e80ff192c32f8647027e0744186827d0dee0a22012c38d0525003e4ef800f13c227741688253092e067c251400f801e277427289e0801f27841688cfd13aa18f41f68c4313be27844ee800f0dea27346378d630122079461684f509f20a3401289d91a9e0b6410489db1bb6178c07880bf066e36341798d1116d6) (ReplayFast.packedGroup 6 0x65414a8d8d036e37cc63787050e1e1b9c38d86d50ea200644ef89cd0006277403f83db01b63444283814b022e33f46378bdf0bd2273c0ca8295036e2fcc382870f0dce1c6c36a8751000e0e6c70d83af1c8e36346f98d6305b2142c61681008033353400b8b5b003100c64ec8d4f05b20b1c2858b6b0e0a1c3c373871b096a045c67e81a68037033c00d401f9c0e38241bd842700d9001e06d89df139a000c4ee807f1a220f6c2838bf317be17a44e78195052a363403c814b036e37cc09784d508de31bc6b1866d082200f45ad8b6b05361c3c373871b000e391c08b8cfd0daa1d4400f8c6f17be17a44e78195052a06dc001829b0e1e1b9c38d89df139a277403f8d110296045c67e86d51c8e2dac12182311b1a37cc0a581b717be11bc6b18e1b01a60ff422f8455067230b42858100803f27646a780d305b2005c6ed850b185a12d46b785131a0a36141c686610b5218ec1618dff1bca17b429281f51c12136447c84d103f2017200ccddb1ac635bc2878513052602741c681c71a09001e001800f007a06fc4ee84d513be1a4c067866d139a01fc03c895d029611bc04581db05a203ac018800700d200cc4ec836b0662018c26380710276013419881cb0646096c046400793be273400189dd00fe0f6c06d8d110a0e31bc5ef85e9001e065414a81b717e600f45ad829b0e1e1b9c38d846f03b633f436a8751029601e45b58243046213543368d8d12ba37cc6b1800713be27742378003029613544e6807f07b6036c688850718de2f7c2f4800f032a0a540db8bf3007a2d6c14d870f0dce1c6c0ed8cfd0daa1d4407582d100f2022c5b5824304621a4c067866d1b1a37cc6b18739003e01cc00c8003001e27744ef89cd00f200c416881bf139e052c325807706220c9c09c8129025a1a24024830b0ae2062c47b88f10c5e1bdc42b80bc8033386c06983fd05d2376c22f845504e20ce461684b500ce142c68286ed067e144c1c6815106f205543b483251ade3534037400793b2353c00382d9002e376c2858c2d096a35bc2898d051b0a0e3433085a90c760b0c6ff8de50a4a37ec70a804103d207846228c590031010630389d903a60b442378455064a0de419f8421094e02e41388263010205da019c13b05a225743258739003e072c1cb825b0f4e166c252818d005e010401980a7018d01a6168812f08de1354208866d033e027c1d682af00d100f600189dd09aa277c097846f08220f6c0a5818f00120e4c2a681c1009605142f9813b010a00f2046c4a50f4d021e3b7844e807b27344ef814b13ba045c67e8e470362036c001807f1a22141c0ca8d8d1be611bc6378d631c36034c1fe8ddb08be05bc0b88c2d0ef630dc36a82250ea21b342858d050eb6025c68c8647022200f46a6408593be052c4ee8003139a01fc0eb846f09aa002434980cf025e1044336800f00f2257404289d9003e277c4e6807900062774007895d00fe1354336812f08de104434980cf0012052c0eb808513b21ce407581db0116067c30382d108b605b40e5812d04b60304051833b0f4d02160a580eb05a2022c0da81b106d601340e98325094a0de43d382fb0842096c39c8200803b049429d801d034901fe0cf84d504f605d41d981a280f3276c06989dc80d30e6c0a5812f0a8a186408a8069030501b60a582590d0e1532026c2bb06d60ae41cd82c101c60754026401593321de4102400793b20dac15c83a3095a0ccc16081d506be1d142a1825f06060be2001c9cd13be2774237801513b2000c0a4848d02ba0362001c0031c8e001c007801513b22734036838f0bc625744ea89cf13be0dac15c82d91a9e27742378d63120a01d44cd8999008a0e7c03c80d313b901e603c80a70b0e0cac299814300aa115c1718331060a0c0c099840b091e18ba03ccc6f13aa0fb46218b6b029a002c27c8cfd051a34441ed8507058e142c37a8d8d1bb6144c2f1895d1c361c1c1458bf303562fec2b1845103360a54072871b002e35bc6c286610c7637cc1eb865f0916065c20940758bc625742d085d70b0e056c0d582f70021000e007864b139e275438389df13ba001c00a89d9139a0dac15c806d071e01d4498811f127a0ebc2f1895d08de241402a832d0662000c4ef89dd001e001c00a89d9139a01b41c782b906d6052c082400381e6115c16b862f0262000c092812704e501d62d085d70b0e16240ad81f10a660414397802080db277406989da80a30c0c151401799fa34441ed86fe802b003c4ea89cf010a001c4ef895f13ba192c1cf80170bc60034482853301f210f413b801502ce106c1cd840f062a04cc06780790b99005e4ee80d313b5001e4ee89df029618a46c6800713b2358c4e6801700da31bc5ef8b6b036e2d6c6ed89d905b2353c4ea83ed188617a400584f919fa0a341ed8d110a0e0b1c285851302fa0a54072871b0daa1bf46b78d850cc218ec6f98dff0a4a276c6168c370e4e34141c685a9058637946fd8e1517e60062003c9cf18de27541f68c4317be17a400584f913be27344ee801719fa0a340a586291bb6276c70d8d8d1be6358c0038e4700fe0ecc0418d1107b6141c0288d4d058e2dac0be829501ca1c6c36a86fd1ade143c289809d16b601d2028c9df139a277403f83b3010606bc1d880071c8e27544e78c6f07da310c5ef85e9001613e400b8cfd051a)))) (q (q (ReplayFast.packedGroup 6 0x27540878329047e079c33e8095014100064ef800713ba0ebc4f0839b13b60ec423783b5000605844e6800113b21ce400789df0006001c4ee800113b20ebc4f080050d8e0192007c9d50df6003c3638064800b277c00389dd075e00044ec839b13b62f7c2f48241052a0fb44e680030766020c39c8d4d0ce236340db8e47076211bc1da816117e6386c14d870f0dce003c37d8c430009003e4f08135055e106436d83fa800b34441ed85e90016090414a84f719fa13fc28382c705361c3c626875f002e048468c8d05098630b438640018006277c4e6822113ba029400089cf000e0ebc4f0864b0736276c4ae83b107660ed415c832b04960dac3a284a513aa10fc29a8707004e004c25886050af602c410684e10b7e003c002817f02621c4c358400f88de05841c98146800f003c00189cd0442277c4ee846f014a001c008801b02c20dac1c780c902f61132007c00313be00040038011120a006c2f186f5001e276413b8081004e1dbc20f80f68037000c4ef89dd0c661662008c9df000605844ee846f04d6277c4ee80030022067c4e686fb055e15d2008c9df0006058400389dd08de00646c68cfd0022192c1f18df317be17a4005800f1bb6358c4ea8c4307da13e41a78d1107b6273411080a516b6090414a80e509fe141c4e7801b05aa0b4415c82d30d52391c4ec8d4d1c36166439c82c70ede0d2c29a812b04e6072c060884b16d630b461b8c4d0ebe005c6b7850f0a26016c04e85d304ea00942618060803727544ef8003000e003c5ef89dd07c600443258c4307da27342f48241052a03944e78707004e0294110816108de00640008ddb010e006c4ec8739089a117c22a801f08ca133c260811f003a1e443c68371067600bc36780ca803f277c4ee846f00060584226845508be001c0078ddb07c6004432589d518860fb44e6802717be17a4120829501ca273c383801b13b21ce404380a504420d3c00c8001003e00741f982cd023d007e3c8878d06e20cec017835b019600ec302825d070203fc07e842300f500764ea864b04b617840788433059a0b5a00dc9dd08de021c1a78d1107b62f7c2f4800b09f233f427f850716b6090405282211b1a37cc000816106560dac5b584a5070202c4302841509c215e403e86a7185a30dc626875f1c36113422f8455003613242608e470dda00743ae401b93ba05fc092813d0036011a00ec27509850066073844c8023277400189df0c6615d2007c9df000627740b086288013147c3c6400793be000c4ed89dd02c2004422d89da8007277c4e68003001227644ee8019035e0cac1cd83b5000e003c15c812f09aa11bc00e83030816276c247801e803b27644ed836b007d00664ef814b000e003c00489d9139a00744ed838f1bb6000c0ba8d1113be277426a866d16d6053400589cf1c360dac15c82d91a9e37cc2378c6f1ac60ff413582dd01ce33f43b783db00323634616848f032613dc1468507058e142c2898bf317f611440fd871b002e35bc6c286610c76007c49e8e4707ae38242ca887904ad007e4ed85e312ba276415c805508fe0cc4317401d8006277c4ee84d50cda1a4c4e6800913b20dac15c819f013e00740b2805f00a20d6a00ec9d906d60ae43b883d1079e0be4181835a8033175c0ad89db0bc625744ec86f5025e135432580750356161c11a804b066200d41944009801e257c003800313ba13544ef8009076a0e6c4ed85e3008500264ef814b000e003c37a89dd08de002406989dc8013276c2f183fd139e040c1cf80f6800f000c4ef819f1be6277426a800f0c9627346378d6317be052c2f4800b00f225746c68e1b01a6045c03f8ddb19fa34441ed800713b2353c16c82b916d605f414a84f7051a141c163850b0a2600241d783b31c8e1d1429a843f00ee30b40fd871b002e35bc6c286610c760f5c7038e0907f210ac190854106620994317802b089100264ee800713be27340018c6f17be36340698ddb13b20b646b18d4f00fe052c08b83db1a2233f42f4800b16d605f414a84f7051a141c163850b0a2611bc61681fb0e36005c6b78d850cc218ec6f98dff0a4a30dc26a80090cda0ff422f812f082211540188e1b036e2fcc38284c51a0a0e342d482c30b0a1364268876916b60542003cb6b13be273400189dd001e001c03f814b022e0f6c6888c6f19fa2f7c2f4800b02fa0a5427b828d0a0e00cc1d78e47035e0ecc03c873901a6376c23784d50012386c6c68999133606dc6f98bf300ca1c1411586f30e1e1b9c38d801d036e117c00c81b30eb900762b0876f055e30b40ce84c506ca1d747038e090cbe122c00f856707ea0a041c4836f003a0f9c01d403396d6277c4e6800313ba003c003807f0296045c1ed8d1118de33f45ef85e9001611bc2278c2d032613dc146850702fa07ec38d86d50ea230dc3b783fd08be039c26a866d00f21ce40698ddb0012386c6c68999133625740db8df31ac62fcc032870504561bcc2628d0502e60e3468c81551ade006420e8e47127a06a406a88f111ee024437c40318b9e109437640198cbe122c318801e8013090c004400781b62fcc5ef85e9032a0a544ef89cd0006277403f8d111b1a052c0db8c6f1ac60f6c2838007075e391c0188b6b13be27340a5800313ba01fc4e780070736386c08b8cfd075e391c06d8d1107b6141c5f98bdf0bd2) (ReplayFast.packedGroup 6 0x1ec40008499139e21544ae83b508fe002453686890d861b7433b84a9015e037c13740098002266c4cc82610f5a2574004839d0de60ca2004c7ab139e215412a825b0d7602fa001c4af13ba15d400180010012273c4ee814b08de006439c80050ede165c069801d0a7a14c400a8492803b007406782b6803b273c000853d0e72052c4ee846f0032165c00e812f12da007c0e5840e803b162434480158a660fea004c9dd08de00144f082670aea0abc1264003939e00044ee800313c215d43b78499004e00242ed85e10d12008a004c0050012033c15b4009802a009c00089d913ba0ad400189e10aea1dbc25786f70de6034c4ae89cf00361eb400e89dd0002000c2ba876f095e009c4e789e100361eac4ec8499000a04bc237814b10e21a2400f82b9000a277400080030aea0abc15686fb18de2dac0a689e10ede12bc24c80150dea002401389cf10e21a240b584010e36183c6228d4f1a220f6c0078cfd00160a5427b828d0a0e0b1c5ad8bdf01a6376c70d8e47025e11bc6f981b7056e135418d831300ae363461681f902b230dc0e48c4d045900762e5847f13361b0c1ce8022802b00544ee8001000615d44f0876f0932273c2ed85e10d12009c0114015800a27740018575055e0ab437d84af029611bc00c8027002a033c15b40158002273c3b789dd01a627844ae89d9056a006c3d884f1000212644e789d913ba0ad44388689003a0052011c00513ba00042ba84af0ede052c237812f003e033c15b401f939e21544ee801b0f56095412d81bf0276135407040158f561ec44ae837d03fa098400a8432803b266c385847c800727744ec80050996000c01483ac800700ac4ee846f000a099c06789d909960f241dd814b00320ad409789cf00021dbc1538581055e0ab415988550932007c00e822b0de61bdc013801b0f620094011858905fe00bc00082a713ba001409789d9056a052c23780190776132c13380cf0ede16041598499003e007401389cf07920abc156822b00361ec437b885502161bcc3d6827f004a008c2c4816b058a09c4253841103a60dac4a18435018a115412d81dd0006096409e81cb037e08c421c8263082a10ec17e81f303760474103402f88fe141447b81070e1602c2014c581005100ae4ee814b05d100964e788550b022774265812f04f2161c20a81bf038207ba011c36b028614cc09c847f048a00ac37c401f8002273c42a82ad055e00142c089d9058a2774237836b0236176c09686890a6a028c09b8189024601f4298841502d606fc001401d804e0df40008499139e215400d87b10f560e1427885c910e207cc0fb86890d29006e42a87a68023277400087c70bc625b41ee8042801f0a7423b400997be0902003c76d04de096c004400593ba00044ea800500220a9c0a5800705d2003a008c00113aa001c002800f139e2154383856912da18f44ee846f075e052c39c8283003203ac0138407003a00440a589d5139e1c1c31e80010bc2061c3148432802309bc00f85b507b211944c389790266177c06787a702160a041c4844a801f27844c28180800b27744ea89d9001e001c4ea8001139e008c4ea83ed18862dac0a6800b09f200044e788550e0e15a44ee8d1113b20dac6a78007036e052c1418cfd01d60f6c01280a70b1203446c6802718de12e4203828d0e32141c14a82c701ca1c6c00b800504561afc2bc84e10d4e006c4e789d50c7a26140448010803739246168c370e4e34141c6801a800b273c42a89d50e0e15a420383af06d618f421b8005044e04e406b85b109220f6400986970b7e09ba012c00113aa009c0b54023834214c42c4816a803737cc4ee8e1b01a60e92002c2c5139e21544ea87070c7a1d243d38385000a057c057825a800f275400089dd000e0a9c00789d912da006c4ee800702960bba00dc08108d5003e153846f0c7a000400783af02960d9a007c9e1130a25740a582dd035e0ed42398444800f27744ea863d0002273c2b48707000e27544e7800100361db4011876f06d6029c2c385b9001e1a0a011c02702d5006e4ee89d5139e1c1c000856910aa18f4013816b0552161c2c4801b130a25744cd899901121264299811f05ea1214113826f05221a6c2ed819711fa04240698456803700044ea802702d61b0c36e80a7139e21542b482a913ba0dac383863d13c20ebc16285b9055a00140088465070e02dc137825b0b7e1e9c06680cf00be177c09584a2800f27644b6853d00361b0c2c48027000e0db414e8001139e14f44b680a70b120d5c011829d04a1008e0bc89e0800f001c4c2853307aa1abc1e683af0bb601942ec843d0836103a003c9dd13c20ebc003876f0ae9001e4f089d912da275431e8001029602b400389cf10aa27542b4870713b20aa400e896d016e09ba00ec0ab0039007e4ea89cf0ad2215408f82f504de007604c859a80370004013816a8023273c4ea816b0b0e029c42a856905521c1c31e811f05ea09bc3d380990b7e1d240b180cd0272017c2d8400f859227844c285330379001e07889d4800b27541b9835080072754265812f0a8a1d840298037076e008c027400193be000c00389dd139e00044e680a50736276c2f186f5075e2784325895d07620ecc1da8021120a1ce439789d9071e0cac1b582b900aa12943a28307073e14d4074813700b2082c2b681430b9a)) (q (ReplayFast.packedGroup 5 0xcc37e8d4f0fd61f8c089801c8013277c01882a71a2233f40008c71055a0abc2b58b6b029a30b40c980e50e361b541ed83ed1886002c1468507002a0b646b1803f00121854366859d17e60122004c9dd01a6376c6c6851313be0294195837905720004305823d02c20874015836b08de37cc00f89e1097e00240198d4f0cc21ce400380211c0e382432384290856117c0a7814707fa0bb433383f907ee01aa011c9d50186008c0e78535050d00564ef8031054e344467e800118e20ab4157856b16d60534616819301ca1c6c36a83db07da310c4e7801f13c2261405281610a5a1dbc5f980490b3a1b3430a84bf0c1606fc08f85ef05ea15a44ee83d510aa034c6ed800b051a141c0158d8d08de37cc1958317062610241da8027005220746a787a700760052018c0a506d60a1a015c9db00062772013c9e1130a00da00ac04b0a261bc4018800782ae0054003400985b2358c25f80330cc20e443788d6b0bce0012003c043000e009a002c7210a3a002439480050086011c0158608802700f4356801280970b6401e404993a2053420240479c2a1d8a003ce13000d010e70987628013386c0044013866a004a020c2c7002500fe3a8850a807b0cd4286403b8a5e165200dc20f003500de4f08643092900d67038e090c1e1c52019cd6305b216f2017c46d054e0e0c017837f0afd00c60188660805700ac6ed403185b219d2001c00313bd003e0c9800e805f05a42ea402b852e2772014c9e1130a1aba013c0050e51009610f810c8047275c0e68210803f277400089d7014a277c0b082e9055e0ab40cc8221042d0076127838a803734441ed8506800300044ed80d313b9005631d851a802735bc28740119ade361a005c00b09f1003e00584f68013391c27540079c8e13ba002ce470631000e0a586288003277c0018005000227741d98082800b0e6c4ee4001804e000c0048015000227844ee81af076611bc3e383b5139e215429e896d000a1ce40a5800f0db6164c1fd83cd026a001c12380f4800b000c00480150002278432589dd07660ed44b685cb13321abc4be89750f8e273c002876f0a6a004439c80130de60192009c28100260a4447e810908a5004e39c896d04720fbc42a8239071227b414082eb08d2170c009401580060ebc4ee400993b2000c4ee83b3035e0024153829f048d002600189dd13b20ecc1d88745004e000c4ee83af076a002400089e112ba0052004c00313ba00043b783b30a6a273c42a89d906d6006c3d580090bc2096c2af84fd0025002600089d913ba0ad400183af13c21dbc4e783b50736006c4ae80090b95005640e8827059500264cd899904c2) (q (ReplayFast.packedGroup 4 0xb7c2c586db076a0fec143876d093e0ddc2dd85530aed000e6c689df001227640058cfd000230b400f89e107da353463880031bb600143e382d5001a358c0228bdf1a220b6c2f483db16d6310c0c9800f02fa0ffc2ce871b00361b3400b861500821bc42898d6b002219846f98014800b33f40008c71185a002c0048b5b0436003c1468193003e27646f980031bb636344ef8161014a00941f68d4d07b600144ef801f13c2190c00489d90016000c39c80a512be058400085e30c3e00e41588905076a095c2cc81dd055e103c095819d005a06fc1108214800b2f7c16d860b0482273c5b58c4301ca08f42ce871b0d9a08ec17882bd000a0ed40138d630082144c00389df02c20a7c01740079a2218543788018800b09042ce86cd13be11bc67e8161069e0ff4688845f08aa185419c80130de219d42898661000a001c2f381eb0386134a00ccd6b0022198400ac007006a0012005c9dd0006276a004c9df02c200041b580a50046277c018829d13be00c41538d1107b633f40008c7107da2dac0a682ad055e15ac621800b051a141c3b7801f13c200ac4ae80a502c214b46c689dd08de37cc4e78c2d0326034c305821d01ca376c0df823d0e361b5400a8d6305b20cac15c803f06f2144c00483b507fa0064016845f1266191c08f80070cc2) (ReplayFast.packedGroup 1 0x13a627444e680030002275a001c9d113be000c4ea800105b5000e4ef867113ba00244ec800b0e7202944ef801f13c2058423780030ede))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400400a000000040001000000004000000088000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400400a000000040001000000004000000088000000010200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400400a000000040001000000004000000088000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 91, 122, 156, 174, 205, 207, 218, 230, 234] 0x4400400a000000040001000000004000000088000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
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
